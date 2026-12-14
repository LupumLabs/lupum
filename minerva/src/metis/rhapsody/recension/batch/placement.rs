extern crate alloc;

use alloc::collections::BTreeSet;
use alloc::vec::Vec;

use crate::kairos::Kairos;
use crate::metis::dot::RawDot;

use super::super::super::super::DotSet;
use super::super::super::super::metathesis::Metathesis;
use super::super::super::ancestry::{AncestryQueryError, AncestryRelation, Coordinate, QueryError};
use super::super::super::children::ChildPlane;
use super::super::super::identity::IdentityPlane;
use super::super::super::placement::Dot;
use super::super::super::{Anchor, Locus, PlacementEffect, Rhapsody};
#[cfg(any(test, feature = "timing"))]
use super::super::cycle::{CycleCheck, EnteredCycleGuard};
use super::super::cycle::{CycleOutcome, WalkBudget, move_forms_cycle};
use super::super::{Play, Recension, Verdict, as_identity, synchronize_coordinate, woven_target};
use super::MovementBatchError;
use super::observer::MovementObserver;

/// The effective placement coordinates maintained inside a movement batch.
/// No positional thread exists here by construction.
pub(super) struct BatchPlacement {
    skeleton: IdentityPlane,
    children: ChildPlane,
    unplaced: BTreeSet<Dot>,
    ancestry: Option<Coordinate>,
    anchored: BTreeSet<RawDot>,
    highest_rank: Option<Kairos>,
    plays: Vec<Play>,
}

/// A movement proven admissible against the current batch topology.
pub(super) struct ValidatedMovement {
    witness: Dot,
    testimony: Metathesis,
    pub(super) superseded: DotSet,
}

impl BatchPlacement {
    pub(super) fn from_recension(recension: &Recension, ancestry: Coordinate) -> Self {
        Self {
            skeleton: recension.performed.skeleton.clone(),
            children: recension.performed.children.clone(),
            unplaced: recension.performed.unplaced.clone(),
            ancestry: Some(ancestry),
            anchored: recension.anchored.clone(),
            highest_rank: recension
                .folded
                .values()
                .map(|testimony| testimony.to.rank)
                .max(),
            plays: recension.plays.clone(),
        }
    }

    pub(super) fn locus(&self, target: Dot) -> Option<Locus> {
        self.skeleton.get(&target)
    }

    pub(super) fn children_of(&self, anchor: Anchor) -> impl Iterator<Item = Dot> + '_ {
        self.children.iter(&self.skeleton, anchor)
    }

    pub(super) fn anchor_for_visual_insert(&self, after: Option<RawDot>) -> Anchor {
        let base = after.map_or(Anchor::Origin, Anchor::After);
        let Some(head) = self
            .children
            .bucket(&self.skeleton, base)
            .map(|bucket| bucket.first())
        else {
            return base;
        };
        let mut successor = head;
        while let Some(next) = self
            .children
            .bucket(&self.skeleton, Anchor::Before(successor.into()))
            .map(|bucket| bucket.last())
        {
            successor = next;
        }
        Anchor::Before(successor.into())
    }

    pub(super) fn take_materialized(
        &mut self,
        text: &Rhapsody,
    ) -> (Rhapsody, Vec<Play>, BTreeSet<RawDot>) {
        let skeleton = core::mem::replace(&mut self.skeleton, IdentityPlane::new());
        (
            Rhapsody::from_plane(skeleton, text.visible.clone()),
            core::mem::take(&mut self.plays),
            core::mem::take(&mut self.anchored),
        )
    }

    pub(super) const fn take_ancestry(&mut self) -> Option<Coordinate> {
        self.ancestry.take()
    }

    pub(super) fn relation(
        &mut self,
        descendant: Dot,
        ancestor: Dot,
    ) -> Result<AncestryRelation, AncestryQueryError> {
        self.ancestry
            .as_mut()
            .ok_or(AncestryQueryError::InvariantViolation)?
            .relation(descendant, ancestor)
            .map_err(QueryError::into_public)
    }

    fn collect_region(&self, root: Dot) -> Vec<Dot> {
        let mut region = Vec::new();
        let mut stack = alloc::vec![root];
        while let Some(dot) = stack.pop() {
            region.push(dot);
            for anchor in [Anchor::After(dot.into()), Anchor::Before(dot.into())] {
                for child in self.children.iter(&self.skeleton, anchor) {
                    if !self.unplaced.contains(&child) {
                        stack.push(child);
                    }
                }
            }
        }
        region
    }

    fn repair_placement_from(&mut self, root: Dot) -> Vec<Dot> {
        let mut repaired = alloc::vec![root];
        let mut worklist = alloc::vec![root];
        while let Some(parent) = worklist.pop() {
            for anchor in [Anchor::After(parent.into()), Anchor::Before(parent.into())] {
                for child in self.children.iter(&self.skeleton, anchor) {
                    if self.unplaced.remove(&child) {
                        repaired.push(child);
                        worklist.push(child);
                    }
                }
            }
        }
        repaired
    }

    #[cfg(any(test, feature = "timing"))]
    fn entered_cycle_guard(&self, target: RawDot, anchor: Anchor) -> Option<EnteredCycleGuard> {
        if anchor.dot() == Some(target) {
            return Some(EnteredCycleGuard::SelfAnchor);
        }
        if !self.anchored.contains(&target) {
            return None;
        }
        let has_live_child = [Anchor::Before(target), Anchor::After(target)]
            .into_iter()
            .any(|anchor| self.children.bucket(&self.skeleton, anchor).is_some());
        if has_live_child {
            Some(EnteredCycleGuard::LiveChild)
        } else {
            Some(EnteredCycleGuard::StaleMonotone)
        }
    }

    fn cycle_outcome(&mut self, target: RawDot, anchor: Anchor) -> CycleOutcome {
        move_forms_cycle(
            self.ancestry.as_mut(),
            target,
            anchor,
            &self.anchored,
            WalkBudget::for_skeleton(self.skeleton.len()),
            |link| {
                as_identity(link)
                    .and_then(|link| self.skeleton.get(&link))
                    .map(|locus| locus.anchor.dot())
            },
        )
    }

    fn replace_locus(&mut self, raw_target: RawDot, to: Locus) -> Locus {
        let target = woven_target(raw_target);
        let old = self
            .skeleton
            .get(&target)
            .expect("a replayed target remains woven");
        if old == to {
            return old;
        }
        let was_placed = !self.unplaced.contains(&target);
        let placed_new = match to.anchor.dot().map(Dot::try_from) {
            None => true,
            Some(Ok(anchor)) => {
                anchor != target
                    && self.skeleton.contains(anchor)
                    && !self.unplaced.contains(&anchor)
            }
            // A non-dot destination coordinate names no woven element
            // (ruling R-91).
            Some(Err(_)) => false,
        };
        let parked = (was_placed && !placed_new).then(|| self.collect_region(target));
        let old = self
            .skeleton
            .remove(target)
            .expect("a replayed target remains woven");
        let _ = self.children.remove(&self.skeleton, old.anchor, target);
        let inserted = self.skeleton.insert(target, to);
        debug_assert!(inserted, "a removed target re-inserts under the same cap");
        self.children.insert(&self.skeleton, to.anchor, target);
        let effect = match (was_placed, placed_new) {
            (true, true) => PlacementEffect::Reparented {
                dot: target,
                parent: to.anchor.dot(),
            },
            (true, false) => {
                let parked = parked.expect("the placed region was collected");
                self.unplaced.extend(parked.iter().copied());
                PlacementEffect::Parked(parked)
            }
            (false, true) => {
                let _ = self.unplaced.remove(&target);
                PlacementEffect::Repaired(self.repair_placement_from(target))
            }
            (false, false) => PlacementEffect::Unchanged,
        };
        let first_unplaced = self.unplaced.first().copied();
        let mut ancestry = self
            .ancestry
            .take()
            .expect("the batch returns its coordinate only during finalization");
        let synchronized =
            synchronize_coordinate(&mut ancestry, &self.skeleton, first_unplaced, effect);
        self.ancestry = Some(ancestry);
        synchronized.expect("an admitted batch transition preserves its exact coordinate");
        old
    }

    pub(super) fn validate(
        &self,
        witness: Dot,
        testimony: Metathesis,
        superseded: DotSet,
    ) -> Result<ValidatedMovement, MovementBatchError> {
        if self
            .highest_rank
            .is_some_and(|highest| testimony.to.rank <= highest)
        {
            return Err(MovementBatchError::NonmonotonicRank);
        }
        // The target and the destination anchor are payload coordinates:
        // a non-dot one is woven nowhere, so it takes the unknown arm
        // exactly as an unwoven coordinate does (ruling R-91).
        let Some(target) = as_identity(testimony.target).filter(|&d| self.skeleton.contains(d))
        else {
            return Err(MovementBatchError::UnknownTarget {
                target: testimony.target,
            });
        };
        if self.unplaced.contains(&target) {
            return Err(MovementBatchError::UnplacedTarget {
                target: testimony.target,
            });
        }
        if let Some(raw_anchor) = testimony.to.anchor.dot() {
            let Some(anchor) = as_identity(raw_anchor).filter(|&d| self.skeleton.contains(d))
            else {
                return Err(MovementBatchError::UnknownAnchor { anchor: raw_anchor });
            };
            if self.unplaced.contains(&anchor) {
                return Err(MovementBatchError::UnplacedAnchor { anchor: raw_anchor });
            }
        }
        Ok(ValidatedMovement {
            witness,
            testimony,
            superseded,
        })
    }

    pub(super) fn apply<O: MovementObserver>(
        &mut self,
        movement: &ValidatedMovement,
        observer: &mut O,
    ) -> Result<(), MovementBatchError> {
        let ValidatedMovement {
            witness,
            testimony,
            superseded,
        } = movement;
        let old_highest_rank = self.highest_rank;
        let search_started = observer.mark();
        let mut search_visits = 0usize;
        let from = self
            .plays
            .iter()
            .position(|play| {
                search_visits += 1;
                play.target == testimony.target
            })
            .unwrap_or(self.plays.len());
        let raw_suffix_len = self.plays.len() - from;
        let search_finished = observer.mark();
        observer.play_searched(
            search_started,
            search_finished,
            search_visits,
            from,
            raw_suffix_len,
        );
        let unwind_started = observer.mark();
        let mut applied_unwound = 0usize;
        let mut refused_skipped = 0usize;
        for position in (from..self.plays.len()).rev() {
            if let Verdict::Applied { displaced } = self.plays[position].verdict {
                applied_unwound += 1;
                let _ = self.replace_locus(self.plays[position].target, displaced);
            } else {
                refused_skipped += 1;
            }
        }
        let unwind_finished = observer.mark();
        observer.suffix_unwound(
            unwind_started,
            unwind_finished,
            applied_unwound,
            refused_skipped,
        );
        let edit_started = observer.mark();
        let old_suffix = self.plays.split_off(from);
        let mut suffix: Vec<Play> = old_suffix
            .iter()
            .filter(|play| !superseded.contains(play.key.1))
            .cloned()
            .collect();
        let superseded = raw_suffix_len - suffix.len();
        suffix.push(Play {
            key: (testimony.to.rank, *witness),
            target: testimony.target,
            locus: testimony.to,
            verdict: Verdict::Refused,
        });
        let replay_len = suffix.len();
        let edit_finished = observer.mark();
        observer.suffix_edited(edit_started, edit_finished, superseded, replay_len);
        let mut inserted_anchors = Vec::new();
        self.replay_suffix(suffix, &mut inserted_anchors, observer);
        if let Some(first_unplaced) = self.unplaced.first().copied() {
            self.rollback_suffix(from, &old_suffix, inserted_anchors);
            self.highest_rank = old_highest_rank;
            debug_assert!(
                self.unplaced.is_empty(),
                "rollback restores admitted readiness"
            );
            return Err(MovementBatchError::UnplacedResult {
                target: testimony.target,
                first_unplaced: first_unplaced.into(),
            });
        }
        self.highest_rank = Some(testimony.to.rank);
        Ok(())
    }

    fn replay_suffix<O: MovementObserver>(
        &mut self,
        suffix: Vec<Play>,
        inserted_anchors: &mut Vec<RawDot>,
        observer: &mut O,
    ) {
        let replay_started = observer.mark();
        for mut play in suffix {
            #[cfg(any(test, feature = "timing"))]
            let validation_started = observer.mark();
            let outcome = self.cycle_outcome(play.target, play.locus.anchor);
            #[cfg(any(test, feature = "timing"))]
            let validation_finished = observer.mark();
            #[cfg(any(test, feature = "timing"))]
            if O::OBSERVES_CYCLE_DETAILS {
                let check = match (
                    self.entered_cycle_guard(play.target, play.locus.anchor),
                    outcome,
                ) {
                    (_, CycleOutcome::Skipped) => CycleCheck::Skipped,
                    (Some(guard), CycleOutcome::Coordinate(terminal)) => {
                        CycleCheck::Coordinate { guard, terminal }
                    }
                    (Some(guard), CycleOutcome::Walk(walk)) => CycleCheck::Walk { guard, walk },
                    _ => unreachable!("the exact guard classification agrees with the cycle walk"),
                };
                observer.cycle_checked(validation_started, validation_finished, check);
            }
            if outcome.must_refuse() {
                play.verdict = Verdict::Refused;
            } else {
                let displaced = self.replace_locus(play.target, play.locus);
                if let Some(anchor) = play.locus.anchor.dot()
                    && self.anchored.insert(anchor)
                {
                    inserted_anchors.push(anchor);
                }
                observer.locus_replaced();
                play.verdict = Verdict::Applied { displaced };
            }
            self.plays.push(play);
        }
        let replay_finished = observer.mark();
        observer.suffix_replayed(replay_started, replay_finished);
    }

    fn rollback_suffix(&mut self, from: usize, old_suffix: &[Play], inserted_anchors: Vec<RawDot>) {
        for position in (from..self.plays.len()).rev() {
            if let Verdict::Applied { displaced } = self.plays[position].verdict {
                let _ = self.replace_locus(self.plays[position].target, displaced);
            }
        }
        self.plays.truncate(from);
        for play in old_suffix {
            if matches!(play.verdict, Verdict::Applied { .. }) {
                let _ = self.replace_locus(play.target, play.locus);
            }
            self.plays.push(play.clone());
        }
        for anchor in inserted_anchors {
            let removed = self.anchored.remove(&anchor);
            debug_assert!(removed, "only newly inserted anchors roll back");
        }
    }
}
