//! Region threading, positioning, and placement repair.

extern crate alloc;

use alloc::vec::Vec;

use super::super::placement::Dot;
use super::super::{Anchor, Rhapsody};
use super::placed_anchor;

/// A frame in the region's iterative reading-order walk.
#[derive(Clone, Copy, Debug)]
enum RegionFrame {
    Visit(Dot),
    Emit(Dot),
}

impl Rhapsody {
    /// Threads a newly placed region at consecutive slots.
    pub(in crate::metis::rhapsody) fn thread_region(&mut self, root: Dot, region_begin: usize) {
        let mut position = region_begin;
        let mut stack = alloc::vec![RegionFrame::Visit(root)];
        while let Some(frame) = stack.pop() {
            match frame {
                RegionFrame::Visit(dot) => {
                    // Push in reverse reading order for the LIFO walk.
                    for kid in self
                        .children
                        .iter(&self.skeleton, Anchor::After(dot.into()))
                        .rev()
                    {
                        stack.push(RegionFrame::Visit(kid));
                    }
                    stack.push(RegionFrame::Emit(dot));
                    for kid in self
                        .children
                        .iter(&self.skeleton, Anchor::Before(dot.into()))
                    {
                        stack.push(RegionFrame::Visit(kid));
                    }
                }
                RegionFrame::Emit(dot) => {
                    let visible = self.visible.contains(dot);
                    self.thread.insert_slot(position, dot, visible);
                    position += 1;
                }
            }
        }
    }

    /// Registers a repaired region and reconnects its parent endpoint.
    pub(in crate::metis::rhapsody) fn register_region_edges(
        &mut self,
        root: Dot,
        anchor: Anchor,
        region: &[Dot],
    ) {
        for &dot in region {
            let inserted = self.thread.insert_region_dot(dot);
            debug_assert!(inserted, "a repaired region was previously unplaced");
        }
        for &dot in region {
            if let Some(child) = self
                .children
                .bucket(&self.skeleton, Anchor::Before(dot.into()))
                .map(|bucket| bucket.last())
            {
                let linked = self.thread.replace_region_start(dot, Some(child));
                debug_assert!(linked);
            }
            if let Some(child) = self
                .children
                .bucket(&self.skeleton, Anchor::After(dot.into()))
                .map(|bucket| bucket.last())
            {
                let linked = self.thread.replace_region_end(dot, Some(child));
                debug_assert!(linked);
            }
        }
        let bucket = self
            .children
            .bucket(&self.skeleton, anchor)
            .expect("the fresh region root was bucketed");
        if bucket.last() != root {
            return;
        }
        let linked = match anchor {
            Anchor::Origin => return,
            Anchor::Before(parent) => self
                .thread
                .replace_region_start(placed_anchor(parent), Some(root)),
            Anchor::After(parent) => self
                .thread
                .replace_region_end(placed_anchor(parent), Some(root)),
        };
        debug_assert!(linked, "a placed anchor has a region node");
    }

    /// Finds the insertion slot for a just-bucketed placed element.
    pub(in crate::metis::rhapsody) fn walk_slot_position(
        &mut self,
        dot: Dot,
        anchor: Anchor,
    ) -> usize {
        let bucket = self
            .children
            .bucket(&self.skeleton, anchor)
            .expect("the dot was just bucketed under its anchor");
        let at = self
            .sibling_position(&bucket, dot)
            .expect("the dot is in its own bucket");
        let predecessor = (at > 0).then(|| {
            bucket
                .get(at - 1)
                .expect("a bucket position has an occupant")
        });
        match anchor {
            Anchor::Origin => match predecessor {
                None => 0,
                Some(prev) => {
                    let end = self
                        .thread
                        .region_end(prev)
                        .expect("a placed sibling has a region endpoint");
                    self.slot_of_placed(end) + 1
                }
            },
            Anchor::After(parent) => match predecessor {
                None => self.slot_of_placed(placed_anchor(parent)) + 1,
                Some(prev) => {
                    let end = self
                        .thread
                        .region_end(prev)
                        .expect("a placed sibling has a region endpoint");
                    self.slot_of_placed(end) + 1
                }
            },
            Anchor::Before(parent) => match predecessor {
                None => self.slot_of_placed(placed_anchor(parent)),
                Some(prev) => {
                    let start = self
                        .thread
                        .region_start(prev)
                        .expect("a placed sibling has a region endpoint");
                    self.slot_of_placed(start)
                }
            },
        }
    }

    /// Returns the slot of a placed element carried by the thread.
    pub(in crate::metis::rhapsody) fn slot_of_placed(&self, target: Dot) -> usize {
        self.thread
            .position_of(target)
            .expect("a placed element holds a thread slot")
            .0
    }

    /// Collects a placed region in reading order without recursion.
    pub(in crate::metis::rhapsody) fn collect_region(&self, root: Dot) -> Vec<Dot> {
        let mut region = Vec::new();
        let mut stack = alloc::vec![RegionFrame::Visit(root)];
        while let Some(frame) = stack.pop() {
            match frame {
                RegionFrame::Visit(dot) => {
                    for kid in self
                        .children
                        .iter(&self.skeleton, Anchor::After(dot.into()))
                        .rev()
                    {
                        stack.push(RegionFrame::Visit(kid));
                    }
                    stack.push(RegionFrame::Emit(dot));
                    for kid in self
                        .children
                        .iter(&self.skeleton, Anchor::Before(dot.into()))
                    {
                        stack.push(RegionFrame::Visit(kid));
                    }
                }
                RegionFrame::Emit(dot) => region.push(dot),
            }
        }
        region
    }

    /// Re-places descendants waiting below a newly placed dot.
    pub(in crate::metis::rhapsody) fn repair_placement_from(&mut self, dot: Dot) -> Vec<Dot> {
        let mut region = alloc::vec![dot];
        let mut worklist = alloc::vec![dot];
        while let Some(parent) = worklist.pop() {
            for anchor in [Anchor::After(parent.into()), Anchor::Before(parent.into())] {
                for kid in self.children.iter(&self.skeleton, anchor) {
                    if self.unplaced.remove(&kid) {
                        region.push(kid);
                        worklist.push(kid);
                    }
                }
            }
        }
        region
    }
}
