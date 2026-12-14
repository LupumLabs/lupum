extern crate alloc;

use alloc::collections::BTreeMap;

use super::super::super::placement::Dot;
use super::super::region::RegionBoundary;
use super::OrderThread;

impl OrderThread {
    /// Registers one placed dot in both endpoint planes.
    pub(in crate::metis::rhapsody) fn insert_region_dot(&mut self, dot: Dot) -> bool {
        self.regions.insert(dot)
    }

    /// Registers a placed chain run as one region segment.
    pub(in crate::metis::rhapsody) fn insert_region_run(&mut self, head: Dot, tail: Dot) -> bool {
        self.regions.insert_run(head, tail)
    }

    /// Rebuilds both region planes from placed dots and stored edges.
    pub(in crate::metis::rhapsody) fn rebuild_regions(
        &mut self,
        placed: impl Iterator<Item = Dot>,
        ends_edges: &BTreeMap<Dot, Dot>,
        starts_edges: &BTreeMap<Dot, Dot>,
    ) {
        self.regions.rebuild(placed, ends_edges, starts_edges);
    }

    /// Retires one sterile placed dot from both endpoint planes.
    pub(in crate::metis::rhapsody) fn remove_region_dot(&mut self, dot: Dot) -> bool {
        self.regions.remove(dot)
    }

    /// First dot in `dot`'s region.
    pub(in crate::metis::rhapsody) fn region_start(&mut self, dot: Dot) -> Option<Dot> {
        self.regions.endpoint(dot, RegionBoundary::Start)
    }

    /// Last dot in `dot`'s region.
    pub(in crate::metis::rhapsody) fn region_end(&mut self, dot: Dot) -> Option<Dot> {
        self.regions.endpoint(dot, RegionBoundary::End)
    }

    /// Replaces the last `Before` child edge of `dot`.
    pub(in crate::metis::rhapsody) fn replace_region_start(
        &mut self,
        dot: Dot,
        child: Option<Dot>,
    ) -> bool {
        self.regions.replace(dot, child, RegionBoundary::Start)
    }

    /// Replaces the last `After` child edge of `dot`.
    pub(in crate::metis::rhapsody) fn replace_region_end(
        &mut self,
        dot: Dot,
        child: Option<Dot>,
    ) -> bool {
        self.regions.replace(dot, child, RegionBoundary::End)
    }

    #[cfg(test)]
    pub(in crate::metis::rhapsody) fn region_nodes(&self) -> usize {
        self.regions.covered()
    }

    #[cfg(test)]
    pub(in crate::metis::rhapsody) fn region_segments(&self) -> usize {
        self.regions.segments()
    }

    #[cfg(test)]
    pub(in crate::metis::rhapsody) fn region_forest_nodes(&self) -> usize {
        self.regions.forest_nodes()
    }
}
