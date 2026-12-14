//! Single-dot weave admission and coordinate transitions.

extern crate alloc;

use alloc::vec::Vec;

use super::super::placement::Dot;
use super::super::{Locus, Rhapsody};

impl Rhapsody {
    /// Records a woven element: its locus enters the skeleton and the dot
    /// becomes visible. Returns whether it was recorded.
    ///
    /// Refuses (returns `false`, no change) a dot already woven (a dot
    /// names one write; trait law 3, content is never reassigned). The
    /// non-dot `0` needs no arm: [`Dot`](crate::metis::Dot) carries that
    /// law (ruling R-91). A dangling anchor (a coordinate not yet woven
    /// here) is *accepted*: the element stays unreachable in
    /// [`order()`](Self::order) until the anchor's locus arrives (an
    /// out-of-order delta; the merge that carries the anchor makes it
    /// reachable, the holdback discipline living one layer down in the
    /// caller).
    #[must_use = "the write is refused (returns false) for an already-carried dot or a full plane"]
    pub fn weave(&mut self, dot: Dot, locus: Locus) -> bool {
        if !self.record_locus(dot, locus) {
            return false;
        }
        self.note_visibility(dot, true);
        let _ = self.thread.set_visible(dot, true);
        true
    }

    /// Records a fresh locus without changing survivor visibility.
    pub(in crate::metis::rhapsody) fn record_locus(&mut self, dot: Dot, locus: Locus) -> bool {
        self.record_locus_transition(dot, locus).is_some()
    }

    /// Returns the newly placed region, or an empty region for a parked dot.
    pub(in crate::metis::rhapsody) fn record_locus_transition(
        &mut self,
        dot: Dot,
        locus: Locus,
    ) -> Option<Vec<Dot>> {
        // Refusal must precede every derived-coordinate mutation.
        if !self.skeleton.insert(dot, locus) {
            return None;
        }
        let _ = self.woven.insert(dot);
        self.children.insert(&self.skeleton, locus.anchor, dot);

        if self.anchor_places(dot, locus.anchor) {
            let region = self.repair_placement_from(dot);
            let region_begin = self.walk_slot_position(dot, locus.anchor);
            self.thread_region(dot, region_begin);
            self.register_region_edges(dot, locus.anchor, &region);
            Some(region)
        } else {
            let _ = self.unplaced.insert(dot);
            Some(Vec::new())
        }
    }
}
