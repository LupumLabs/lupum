extern crate alloc;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

use crate::kairos::Kairos;
use crate::metis::dot::RawDot;

use super::super::ancestry::Coordinate;
use super::super::placement::Dot;
use super::super::{Locus, Rhapsody};
use super::cycle::{WalkBudget, move_forms_cycle};
use super::{Metatheses, Metathesis, Recension};

/// The replay's total order key for one move: the locus rank, then the
/// metathesis dot as the tie-breaker (the fixed public rule). The witness
/// is a testimony identity, so it is a [`Dot`]; the target it names is a
/// payload coordinate and stays raw.
pub(super) type PlayKey = (Kairos, Dot);

/// A movement target, read back as the identity the replay proved it names.
///
/// A target is a payload coordinate (zero-capable, possibly naming nothing),
/// so every replay path first gates it on skeleton membership; the non-dot
/// counter is never woven, so a gated target is always a dot (ruling R-91).
pub(super) fn woven_target(target: RawDot) -> Dot {
    Dot::try_from(target).expect("a participating target is woven, so its counter is nonzero")
}

/// A payload coordinate read against identity-keyed state: the non-dot
/// counter names no woven element, so the read is total and answers
/// "absent" exactly as it did before the type carried the law (R-91).
pub(super) fn as_identity(raw: RawDot) -> Option<Dot> {
    Dot::try_from(raw).ok()
}

/// One move's replay verdict, retained so a later collation can unwind
/// exactly to a changed position and replay the suffix.
#[derive(Clone, Copy, Debug)]
pub(super) enum Verdict {
    /// The move applied, overwriting the target's effective locus.
    Applied { displaced: Locus },
    /// The move was refused as a cycle-former.
    Refused,
}

/// One participating move, lifted for the replay's total order and retained
/// with its verdict.
#[derive(Clone, Debug)]
pub(super) struct Play {
    /// `(rank, witness)`: the replay's ordering key.
    pub(super) key: PlayKey,
    pub(super) target: RawDot,
    pub(super) locus: Locus,
    pub(super) verdict: Verdict,
}

impl Recension {
    /// The whole replay: births first, then participating moves in the fixed
    /// public order with each verdict and displacement retained.
    pub(super) fn replay_full(text: &Rhapsody, moves: &Metatheses) -> Self {
        let mut effective: BTreeMap<Dot, Locus> = BTreeMap::new();
        let mut anchored: BTreeSet<RawDot> = BTreeSet::new();
        let mut dangling: BTreeMap<RawDot, Option<PlayKey>> = BTreeMap::new();
        for (dot, locus) in text.skeleton.iter() {
            if let Some(anchor_dot) = locus.anchor.dot() {
                let _ = anchored.insert(anchor_dot);
                if !as_identity(anchor_dot).is_some_and(|dot| text.skeleton.contains(dot)) {
                    let _ = dangling.insert(anchor_dot, None);
                }
            }
            let _ = effective.insert(dot, locus);
        }

        let mut plays: Vec<Play> = Vec::with_capacity(moves.len());
        let mut pending: Vec<Dot> = Vec::new();
        let mut folded: BTreeMap<Dot, Metathesis> = BTreeMap::new();
        for (dot, metathesis) in moves {
            let _ = folded.insert(dot, *metathesis);
            if as_identity(metathesis.target).is_some_and(|target| text.skeleton.contains(target)) {
                plays.push(Play {
                    key: (metathesis.to.rank, dot),
                    target: metathesis.target,
                    locus: metathesis.to,
                    verdict: Verdict::Refused,
                });
            } else {
                pending.push(dot);
            }
        }
        plays.sort_unstable_by_key(|play| play.key);

        let mut ancestry = if text.unplaced.is_empty() {
            Coordinate::build(&text.skeleton, &text.unplaced).ok()
        } else {
            None
        };
        let mut refused: Vec<Dot> = Vec::new();
        for play in &mut plays {
            let cycles = move_forms_cycle(
                ancestry.as_mut(),
                play.target,
                play.locus.anchor,
                &anchored,
                WalkBudget::for_skeleton(effective.len()),
                |link| {
                    as_identity(link)
                        .and_then(|link| effective.get(&link))
                        .map(|locus| locus.anchor.dot())
                },
            )
            .must_refuse();
            if cycles {
                play.verdict = Verdict::Refused;
                refused.push(play.key.1);
            } else {
                let displaced = *effective
                    .get(&woven_target(play.target))
                    .expect("a participating target is born");
                play.verdict = Verdict::Applied { displaced };
                if let Some(anchor_dot) = play.locus.anchor.dot() {
                    let _ = anchored.insert(anchor_dot);
                    if !as_identity(anchor_dot).is_some_and(|dot| text.skeleton.contains(dot)) {
                        let earliest = dangling.entry(anchor_dot).or_insert(Some(play.key));
                        *earliest = (*earliest).min(Some(play.key));
                    }
                }
                if let Some(coordinate) = &mut ancestry
                    && coordinate
                        .replace_parent(woven_target(play.target), play.locus.anchor.dot())
                        .is_err()
                {
                    ancestry = None;
                }
                let _ = effective.insert(woven_target(play.target), play.locus);
            }
        }

        let performed = Rhapsody::from_parts(effective, text.visible.clone());
        let ancestry = ancestry.map_or_else(
            || Coordinate::build(&performed.skeleton, &performed.unplaced),
            Ok,
        );
        Self {
            performed,
            ancestry,
            refused,
            pending,
            plays,
            anchored,
            dangling,
            folded,
            woven_mark: text.woven.clone(),
            visible_mark: text.visible_pages.clone(),
            #[cfg(test)]
            replays: 0,
            #[cfg(test)]
            rebuilds: 0,
            #[cfg(test)]
            compacted: 0,
        }
    }
}
