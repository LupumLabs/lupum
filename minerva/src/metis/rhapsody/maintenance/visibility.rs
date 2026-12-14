//! Visibility reconciliation and full order-thread rebuild.

extern crate alloc;

use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::num::NonZeroU64;

use super::super::thread::OrderThread;
use super::super::{Anchor, Dot, Rhapsody};

/// Groups an ascending dot list into maximal contiguous per-station runs.
fn contiguous_runs(dots: &[Dot]) -> impl Iterator<Item = (u32, NonZeroU64, u32)> + '_ {
    let mut at = 0usize;
    core::iter::from_fn(move || {
        let first = *dots.get(at)?;
        let (station, base) = (first.station(), first.counter_nonzero());
        let mut len = 1u32;
        at += 1;
        while len < u32::MAX
            && dots.get(at)
                == base
                    .checked_add(u64::from(len))
                    .map(|next| Dot::new(station, next))
                    .as_ref()
        {
            len += 1;
            at += 1;
        }
        Some((station, base, len))
    })
}

impl Rhapsody {
    /// Applies the in-place merge's visibility residuals to both derived
    /// coordinates in maximal contiguous runs.
    pub(in crate::metis::rhapsody) fn settle_thread_after_merge(
        &mut self,
        expelled: &[Dot],
        admitted: &[Dot],
    ) {
        for (station, first, len) in contiguous_runs(expelled) {
            self.thread.set_visible_run(station, first, len, false);
        }
        for (station, first, len) in contiguous_runs(admitted) {
            self.thread.set_visible_run(station, first, len, true);
        }
        self.visible_pages
            .apply_flips(expelled.iter().map(|&dot| (dot, false)));
        self.visible_pages
            .apply_flips(admitted.iter().map(|&dot| (dot, true)));
    }

    /// Mutates the carried visible set and occupancy realization together.
    pub(in crate::metis::rhapsody) fn note_visibility(&mut self, dot: Dot, present: bool) {
        let (station, index) = (dot.station(), dot.counter());
        if present {
            let fresh = self.visible.insert(dot);
            debug_assert!(
                !fresh || !self.visible_pages.contains(station, index),
                "the occupancy plane never leads its carried set"
            );
        } else {
            let _ = self.visible.remove(dot);
        }
        self.visible_pages.set(station, index, present);
    }

    /// Rebuilds the order thread from the contract-form walk.
    pub(in crate::metis::rhapsody) fn rebuild_thread(&mut self) {
        let slots: Vec<(Dot, bool)> = {
            let mut walk = self.order_walk();
            let mut slots = Vec::with_capacity(self.skeleton.len());
            while let Some(entry) = walk.next_slot() {
                slots.push(entry);
            }
            slots
        };
        let mut thread = OrderThread::from_slots(slots.iter().copied());
        let mut ends_edges: BTreeMap<Dot, Dot> = BTreeMap::new();
        let mut starts_edges: BTreeMap<Dot, Dot> = BTreeMap::new();
        for (anchor, last) in self.children.last_children(&self.skeleton) {
            if self.unplaced.contains(&last) {
                continue;
            }
            match anchor {
                Anchor::Origin => {}
                Anchor::Before(parent) => {
                    if let Ok(parent) = Dot::try_from(parent) {
                        let _ = starts_edges.insert(parent, last);
                    }
                }
                Anchor::After(parent) => {
                    if let Ok(parent) = Dot::try_from(parent) {
                        let _ = ends_edges.insert(parent, last);
                    }
                }
            }
        }
        thread.rebuild_regions(
            slots.iter().map(|&(dot, _)| dot),
            &ends_edges,
            &starts_edges,
        );
        self.thread = thread;
    }
}
