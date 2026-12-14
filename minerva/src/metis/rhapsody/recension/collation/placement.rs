use crate::metis::dot::RawDot;

use super::super::super::ancestry::CoordinateError;
use super::super::super::placement::Dot;
use super::super::super::{Locus, Rhapsody};
use super::super::{Recension, as_identity, synchronize_coordinate, woven_target};

impl Recension {
    /// Folds fresh births into the performed store through its own
    /// incremental insertion, exactly as the in-place merge folds novel
    /// loci, recording the walk-guard anchors and the unborn-anchor
    /// references as each locus lands. Births are canonical (never
    /// refused), so the fold is unconditional; the caller decides WHEN it
    /// runs (after any unwind, so historical restores never meet a birth
    /// the plays were not earned against).
    pub(super) fn fold_births(&mut self, births: &[Dot], text: &Rhapsody) {
        for &dot in births {
            let locus = text
                .skeleton
                .get(&dot)
                .expect("a birth enumerated from the skeleton diff is woven");
            let repaired = self
                .performed
                .record_locus_transition(dot, locus)
                .expect("a birth is novel to the performed store");
            self.synchronize_birth(dot, locus, &repaired);
            if text.visible.contains(dot) {
                self.performed.note_visibility(dot, true);
                let _ = self.performed.thread.set_visible(dot, true);
            }
            if let Some(anchor_dot) = locus.anchor.dot() {
                let _ = self.anchored.insert(anchor_dot);
                // A birth anchored to a dot unborn even now (checked
                // against the pair, so a same-batch anchor never
                // records): the whole log is sensitive to that arrival.
                if !as_identity(anchor_dot).is_some_and(|dot| text.skeleton.contains(dot)) {
                    let _ = self.dangling.insert(anchor_dot, None);
                }
            }
        }
    }

    pub(super) fn synchronize_birth(&mut self, dot: Dot, locus: Locus, repaired: &[Dot]) {
        let first_unplaced = self.performed.unplaced.first().copied();
        let synchronized = match &mut self.ancestry {
            Ok(coordinate) => (|| {
                let prior_first = coordinate.first_unplaced();
                let placed = !repaired.is_empty();
                coordinate.add(
                    dot,
                    locus.anchor.dot(),
                    placed,
                    if placed { prior_first } else { first_unplaced },
                )?;
                if placed {
                    for &member in &repaired[1..] {
                        let parent = self
                            .performed
                            .skeleton
                            .get(&member)
                            .ok_or(CoordinateError::InvariantViolation)?
                            .anchor
                            .dot();
                        coordinate.repair(member, parent)?;
                    }
                    coordinate.publish_state(first_unplaced);
                }
                Ok(())
            })(),
            Err(_) => return,
        };
        if let Err(error) = synchronized {
            self.ancestry = Err(error);
        }
    }

    /// Whether restoring `locus` to `target` would anchor the target inside
    /// its own placed region, against the precondition of `Rhapsody::re_place`
    /// that only debug builds assert. A forward play has passed the cycle
    /// verdict; an unwound restore has not, and its displaced locus can close
    /// an unplaced birth cycle. Two endpoint and three slot reads, no walk.
    pub(super) fn unwind_reenters_region(&mut self, target: RawDot, locus: Locus) -> bool {
        let Some(anchor) = locus.anchor.dot().and_then(as_identity) else {
            return false;
        };
        let target = woven_target(target);
        // An unplaced target has no region; an unborn or unplaced anchor
        // lies outside every placed one.
        if self.performed.unplaced.contains(&target)
            || !self.performed.skeleton.contains(anchor)
            || self.performed.unplaced.contains(&anchor)
        {
            return false;
        }
        let start = self
            .performed
            .thread
            .region_start(target)
            .expect("a placed target has a region start");
        let end = self
            .performed
            .thread
            .region_end(target)
            .expect("a placed target has a region end");
        let region = self.performed.slot_of_placed(start)..=self.performed.slot_of_placed(end);
        region.contains(&self.performed.slot_of_placed(anchor))
    }

    pub(super) fn re_place_performed(&mut self, target: RawDot, locus: Locus) -> usize {
        let transition = self.performed.re_place(woven_target(target), locus);
        let first_unplaced = self.performed.unplaced.first().copied();
        if let Ok(coordinate) = &mut self.ancestry
            && let Err(error) = synchronize_coordinate(
                coordinate,
                &self.performed.skeleton,
                first_unplaced,
                transition.effect,
            )
        {
            self.ancestry = Err(error);
        }
        transition.work
    }
}
