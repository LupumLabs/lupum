//! Run-coalesced region endpoint coordinate for the order thread.

extern crate alloc;

mod forest;
mod segment;
mod sparse;

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use super::super::placement::Dot;
use segment::SegmentPlane;
use sparse::SparseForest;

#[cfg(test)]
use forest::EndpointForest;

/// Maintained region starts and ends.
#[derive(Clone, Debug)]
pub(super) struct RegionEnds {
    starts: SparseForest,
    ends: SegmentPlane,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum RegionBoundary {
    Start,
    End,
}

impl RegionEnds {
    pub(super) const fn new() -> Self {
        Self {
            starts: SparseForest::new(),
            ends: SegmentPlane::new(),
        }
    }

    pub(super) fn insert(&mut self, dot: Dot) -> bool {
        self.ends.insert(dot)
    }

    pub(super) fn insert_run(&mut self, head: Dot, tail: Dot) -> bool {
        self.ends.insert_run(head, tail)
    }

    pub(super) fn remove(&mut self, dot: Dot) -> bool {
        let removed = self.ends.remove(dot);
        if removed {
            self.starts.remove(dot);
        }
        removed
    }

    pub(super) fn rebuild(
        &mut self,
        placed: impl Iterator<Item = Dot>,
        ends_edges: &BTreeMap<Dot, Dot>,
        starts_edges: &BTreeMap<Dot, Dot>,
    ) {
        let mut sorted: Vec<Dot> = placed.collect();
        sorted.sort_unstable();
        debug_assert!(
            sorted.windows(2).all(|pair| pair[0] < pair[1]),
            "the walk yields each placed dot once"
        );
        let is_placed = |dot: Dot| sorted.binary_search(&dot).is_ok();
        self.ends = SegmentPlane::rebuild(&sorted, ends_edges);
        self.starts = SparseForest::new();
        for (&dot, &child) in starts_edges {
            if is_placed(dot) && is_placed(child) {
                self.starts.replace(dot, Some(child));
            }
        }
    }

    pub(super) fn endpoint(&mut self, dot: Dot, boundary: RegionBoundary) -> Option<Dot> {
        match boundary {
            RegionBoundary::Start => {
                let _ = self.ends.head_of(dot)?;
                Some(self.starts.endpoint(dot))
            }
            RegionBoundary::End => self.ends.endpoint(dot),
        }
    }

    pub(super) fn replace(
        &mut self,
        dot: Dot,
        child: Option<Dot>,
        boundary: RegionBoundary,
    ) -> bool {
        match boundary {
            RegionBoundary::Start => {
                if self.ends.head_of(dot).is_none() {
                    return false;
                }
                if let Some(child) = child
                    && self.ends.head_of(child).is_none()
                {
                    return false;
                }
                self.starts.replace(dot, child);
                true
            }
            RegionBoundary::End => self.ends.replace(dot, child),
        }
    }

    #[cfg(test)]
    pub(super) fn covered(&self) -> usize {
        self.ends.covered()
    }

    #[cfg(test)]
    pub(super) fn segments(&self) -> usize {
        self.ends.segments()
    }

    #[cfg(test)]
    pub(super) fn forest_nodes(&self) -> usize {
        self.ends.live_nodes() + self.starts.live_nodes()
    }

    #[cfg(test)]
    pub(super) fn is_empty(&self) -> bool {
        self.ends.is_empty()
    }

    #[cfg(test)]
    pub(super) fn check_invariants(&self) {
        self.ends.check_invariants();
        let mut copy = self.clone();
        let heads: Vec<Dot> = self.ends.heads().collect();
        for head in heads {
            assert!(copy.endpoint(head, RegionBoundary::Start).is_some());
            assert!(copy.endpoint(head, RegionBoundary::End).is_some());
        }
    }
}

#[cfg(test)]
mod tests;
