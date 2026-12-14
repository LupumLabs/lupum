//! Placement classification and whole-set derivation.

extern crate alloc;

use alloc::collections::BTreeSet;
use alloc::vec::Vec;

use super::super::children::ChildPlane;
use super::super::identity::IdentityPlane;
use super::super::placement::{Dot, RawDot};
use super::super::{Anchor, Rhapsody};

/// Converts an anchor coordinate already proven to name a woven identity.
pub(in crate::metis::rhapsody) fn placed_anchor(raw: RawDot) -> Dot {
    Dot::try_from(raw).expect("a placed element's anchor is a woven dot")
}

impl Rhapsody {
    /// Whether `anchor` places `dot` in the effective reading.
    pub(in crate::metis::rhapsody) fn anchor_places(&self, dot: Dot, anchor: Anchor) -> bool {
        anchor.dot().is_none_or(|raw| {
            Dot::try_from(raw).is_ok_and(|anchor| {
                anchor != dot && self.skeleton.contains(anchor) && !self.unplaced.contains(&anchor)
            })
        })
    }

    /// Derives the dangling set by walking both child sides from the origin.
    ///
    /// The iterative worklist bounds stack use for attacker-controlled depth.
    pub(in crate::metis::rhapsody) fn build_unplaced(
        skeleton: &IdentityPlane,
        children: &ChildPlane,
    ) -> BTreeSet<Dot> {
        let mut reached = BTreeSet::new();
        let mut worklist: Vec<Dot> = children.iter(skeleton, Anchor::Origin).collect();
        while let Some(dot) = worklist.pop() {
            if !reached.insert(dot) {
                continue;
            }
            for anchor in [Anchor::After(dot.into()), Anchor::Before(dot.into())] {
                worklist.extend(children.iter(skeleton, anchor));
            }
        }
        skeleton
            .iter()
            .map(|(dot, _)| dot)
            .filter(|dot| !reached.contains(dot))
            .collect()
    }
}
