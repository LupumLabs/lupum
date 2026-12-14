//! Arena-backed positional coordinates over the placed walk order.
//!
//! Leaves hold station-local runs of at most 64 slots with visibility masks.
//! Internal nodes cache slot and visibility counts; region boundaries support
//! insertion-position lookup. All mutation requires the owning thread's `&mut`.
//!
//! The authoritative order remains the Rhapsody walk. This derived coordinate
//! is excluded from equality, hashing, and serialization; independent properties
//! check agreement with that walk. Removal does not rebalance. Bulk construction
//! restores packed leaves and eight-way internal levels.

extern crate alloc;

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use super::super::placement::Dot;
use super::NIL;
use super::region::RegionEnds;

use model::{BRANCH, FRAG_CAP, Fragment, LEAF_FRAGS, Node, NodeKind};

/// A contiguous slot range lifted out of the thread by
/// [`OrderThread::extract_range`], carried as whole fragments and
/// re-entered whole by [`OrderThread::insert_fragments`]: the region
/// splice's carrier (PRD 0022 R7's fragment-grade re-placement, S204).
/// Opaque past the fragment count on purpose: the slots inside are in
/// flight between two thread positions and answer no read.
#[derive(Debug)]
pub(in crate::metis::rhapsody) struct Extraction {
    frags: Vec<Fragment>,
}

impl Extraction {
    /// Fragments carried: the splice's honest work unit.
    pub(in crate::metis::rhapsody) const fn fragments(&self) -> usize {
        self.frags.len()
    }
}

/// The maintained order thread. Reads are `&self`; every mutation is
/// `&mut self` and leaves the aggregates exact.
#[derive(Clone, Debug)]
pub(in crate::metis::rhapsody) struct OrderThread {
    /// The node arena; freed ids are reused.
    nodes: Vec<Node>,
    /// Retired node ids.
    free: Vec<u32>,
    /// The root id, `NIL` when empty.
    root: u32,
    /// Fragment-base dots map to their containing leaves.
    index: BTreeMap<Dot, u32>,
    /// The placed anchor tree's dynamic region boundaries. These keep
    /// insertion-position lookup logarithmic across independent deep seams.
    regions: RegionEnds,
}

// Derived `Default` would zero `root`, which is a live id, not the empty
// sentinel; the empty thread is `new()`.
impl Default for OrderThread {
    fn default() -> Self {
        Self::new()
    }
}

impl OrderThread {
    /// The empty thread.
    pub(in crate::metis::rhapsody) const fn new() -> Self {
        Self {
            nodes: Vec::new(),
            free: Vec::new(),
            root: NIL,
            index: BTreeMap::new(),
            regions: RegionEnds::new(),
        }
    }

    /// Reuses retired IDs before extending the arena.
    ///
    /// Callers keep the node count below NIL through the plane's live-entry
    /// ceiling and the constructor's shrinking internal levels.
    fn alloc(&mut self, node: Node) -> u32 {
        if let Some(id) = self.free.pop() {
            self.nodes[id as usize] = node;
            id
        } else {
            let id = u32::try_from(self.nodes.len())
                .ok()
                .filter(|&id| id != NIL)
                .expect("the plane's live-entry ceiling bounds the thread's node count");
            self.nodes.push(node);
            id
        }
    }

    /// Recomputes one node's aggregates from its children or fragments.
    fn refresh(&mut self, id: u32) {
        let mut slots = 0;
        let mut visible = 0;
        match &self.nodes[id as usize].kind {
            NodeKind::Internal(children) => {
                let mut index = 0;
                while index < children.len() {
                    let node = &self.nodes[children[index] as usize];
                    slots += node.slots;
                    visible += node.visible;
                    index += 1;
                }
            }
            NodeKind::Leaf(frags) => {
                let mut index = 0;
                while index < frags.len() {
                    slots += frags[index].slots();
                    visible += frags[index].visible_count();
                    index += 1;
                }
            }
        }
        self.nodes[id as usize].slots = slots;
        self.nodes[id as usize].visible = visible;
    }

    /// Refreshes aggregates from `id` up to the root.
    fn refresh_to_root(&mut self, mut id: u32) {
        while id != NIL {
            self.refresh(id);
            id = self.nodes[id as usize].parent;
        }
    }

    /// The leaf holding slot-space `position`, and the offset within it. A
    /// position on a boundary between two subtrees lands at the END of the
    /// left one (so `position == slot_len` lands past the last leaf's last
    /// fragment): landing left is what lets the tail-extend fast path fire
    /// across leaf boundaries, keeping a typed run one fragment however
    /// the leaves split around it.
    fn leaf_at_slot(&self, position: usize) -> (u32, usize) {
        let mut id = self.root;
        let mut remaining = position;
        loop {
            match &self.nodes[id as usize].kind {
                NodeKind::Internal(children) => {
                    let mut next = None;
                    for &child in children {
                        let slots = self.nodes[child as usize].slots;
                        if remaining <= slots {
                            next = Some(child);
                            break;
                        }
                        remaining -= slots;
                    }
                    id = next.expect("an in-range position always lands");
                }
                NodeKind::Leaf(_) => return (id, remaining),
            }
        }
    }

    /// Splits `leaf` if it exceeds its fragment cap, re-homing the moved
    /// fragments' index entries, and splits ancestors that overflow in
    /// turn (the root split grows the tree by one level).
    fn split_leaf_if_over(&mut self, leaf: u32) {
        let NodeKind::Leaf(frags) = &mut self.nodes[leaf as usize].kind else {
            unreachable!("only leaves split here");
        };
        if frags.len() <= LEAF_FRAGS {
            return;
        }
        let tail = frags.split_off(frags.len() / 2);
        let parent = self.nodes[leaf as usize].parent;
        let moved: Vec<Dot> = tail.iter().map(Fragment::base_dot).collect();
        let sibling = self.alloc(Node {
            parent,
            slots: 0,
            visible: 0,
            kind: NodeKind::Leaf(tail),
        });
        for dot in moved {
            let _ = self.index.insert(dot, sibling);
        }
        self.refresh(leaf);
        self.refresh(sibling);
        self.attach_after(leaf, sibling);
    }

    /// Attaches `sibling` immediately after `child` under its parent,
    /// growing a new root when `child` was the root, and splitting
    /// overflowing internals up the path.
    fn attach_after(&mut self, child: u32, sibling: u32) {
        let parent = self.nodes[child as usize].parent;
        if parent == NIL {
            let root = self.alloc(Node {
                parent: NIL,
                slots: 0,
                visible: 0,
                kind: NodeKind::Internal(alloc::vec![child, sibling]),
            });
            self.nodes[child as usize].parent = root;
            self.nodes[sibling as usize].parent = root;
            self.root = root;
            self.refresh(root);
            return;
        }
        self.nodes[sibling as usize].parent = parent;
        let NodeKind::Internal(children) = &mut self.nodes[parent as usize].kind else {
            unreachable!("a parent is internal");
        };
        let at = children
            .iter()
            .position(|&c| c == child)
            .expect("the child is under its parent");
        children.insert(at + 1, sibling);
        if children.len() > BRANCH {
            let tail = children.split_off(children.len() / 2);
            let split = self.alloc(Node {
                parent: NIL,
                slots: 0,
                visible: 0,
                kind: NodeKind::Internal(tail),
            });
            let NodeKind::Internal(tail_children) = &self.nodes[split as usize].kind else {
                unreachable!("just built internal");
            };
            let reparent: Vec<u32> = tail_children.clone();
            for moved in reparent {
                self.nodes[moved as usize].parent = split;
            }
            self.refresh(parent);
            self.refresh(split);
            self.attach_after(parent, split);
        } else {
            self.refresh(parent);
        }
    }

    /// Detaches an emptied node from its parent, recursing while parents
    /// empty; an emptied root leaves the thread empty.
    fn detach_empty(&mut self, id: u32) {
        let parent = self.nodes[id as usize].parent;
        self.free.push(id);
        if parent == NIL {
            self.root = NIL;
            return;
        }
        let NodeKind::Internal(children) = &mut self.nodes[parent as usize].kind else {
            unreachable!("a parent is internal");
        };
        let at = children
            .iter()
            .position(|&c| c == id)
            .expect("the child is under its parent");
        let _ = children.remove(at);
        if children.is_empty() {
            self.detach_empty(parent);
        } else {
            self.refresh_to_root(parent);
        }
    }

    /// Packs coalesced fragments into leaves and builds the internal
    /// levels bottom-up over an empty thread: the bulk-construction tail
    /// shared by [`from_slots`](Self::from_slots) and the emptied-thread
    /// arm of [`insert_fragments`](Self::insert_fragments). `O(fragments)`.
    fn build_from_fragments(&mut self, frags: &[Fragment]) {
        debug_assert_eq!(self.root, NIL, "the bulk build starts empty");
        if frags.is_empty() {
            return;
        }
        let mut level: Vec<u32> = Vec::new();
        for chunk in frags.chunks(LEAF_FRAGS) {
            let taken = chunk.to_vec();
            let mut bases = Vec::with_capacity(taken.len());
            let mut index = 0;
            while index < taken.len() {
                bases.push(taken[index].base_dot());
                index += 1;
            }
            let leaf = self.alloc(Node {
                parent: NIL,
                slots: 0,
                visible: 0,
                kind: NodeKind::Leaf(taken),
            });
            for dot in bases {
                let _ = self.index.insert(dot, leaf);
            }
            self.refresh(leaf);
            level.push(leaf);
        }
        while level.len() > 1 {
            let mut above: Vec<u32> = Vec::new();
            for group in level.chunks(BRANCH) {
                let node = self.alloc(Node {
                    parent: NIL,
                    slots: 0,
                    visible: 0,
                    kind: NodeKind::Internal(group.to_vec()),
                });
                for &child in group {
                    self.nodes[child as usize].parent = node;
                }
                self.refresh(node);
                above.push(node);
            }
            level = above;
        }
        self.root = level[0];
    }

    /// Builds a thread from the walk's slot sequence (dots with their
    /// visibility, in walk order): greedy fragment coalescing, leaves
    /// packed, levels built bottom-up. `O(n)`.
    pub(in crate::metis::rhapsody) fn from_slots(
        slots: impl IntoIterator<Item = (Dot, bool)>,
    ) -> Self {
        let frags = fragments_from_slots(slots.into_iter());
        let mut thread = Self::new();
        thread.build_from_fragments(&frags);
        thread
    }

    /// Checks parent links, aggregates, fragment indexing, and masks in tests.
    #[cfg(test)]
    pub(in crate::metis::rhapsody) fn check_invariants(&self) {
        self.regions.check_invariants();
        if self.root == NIL {
            assert!(self.index.is_empty(), "an empty thread indexes nothing");
            assert!(
                self.regions.is_empty(),
                "an empty thread has no region segments"
            );
            return;
        }
        assert_eq!(self.nodes[self.root as usize].parent, NIL);
        let mut seen_frags = 0usize;
        let mut stack = alloc::vec![self.root];
        while let Some(id) = stack.pop() {
            let node = &self.nodes[id as usize];
            match &node.kind {
                NodeKind::Internal(children) => {
                    assert!(!children.is_empty(), "internals hold children");
                    let (mut slots, mut visible) = (0, 0);
                    for &child in children {
                        assert_eq!(self.nodes[child as usize].parent, id, "parent links agree");
                        slots += self.nodes[child as usize].slots;
                        visible += self.nodes[child as usize].visible;
                        stack.push(child);
                    }
                    assert_eq!((node.slots, node.visible), (slots, visible));
                }
                NodeKind::Leaf(frags) => {
                    assert!(!frags.is_empty(), "leaves hold fragments");
                    assert!(
                        frags.len() <= LEAF_FRAGS,
                        "a bulk splice split every overfull leaf"
                    );
                    let (mut slots, mut visible) = (0, 0);
                    for frag in frags {
                        assert!(frag.len >= 1 && frag.slots() <= FRAG_CAP);
                        if frag.len < 64 {
                            assert_eq!(
                                frag.visible >> frag.len,
                                0,
                                "mask bits above len stay zero"
                            );
                        }
                        assert_eq!(self.index.get(&frag.base_dot()), Some(&id));
                        slots += frag.slots();
                        visible += frag.visible_count();
                        seen_frags += 1;
                    }
                    assert_eq!((node.slots, node.visible), (slots, visible));
                }
            }
        }
        assert_eq!(
            seen_frags,
            self.index.len(),
            "the index covers every fragment"
        );
    }
}

mod model;
mod mutate;
mod reads;
mod regions;
mod splice;

#[cfg(test)]
use reads::nth_set_bit;

// Greedy coalescing preserves slot order and caps each visibility mask at 64 bits.
fn fragments_from_slots(slots: impl Iterator<Item = (Dot, bool)>) -> Vec<Fragment> {
    let mut frags: Vec<Fragment> = Vec::new();
    for (dot, visible) in slots {
        if let Some(last) = frags.last_mut()
            && last.station == dot.station()
            && last.base.checked_add(u64::from(last.len)) == Some(dot.counter_nonzero())
            && last.slots() < FRAG_CAP
        {
            if visible {
                last.visible |= 1u64 << last.len;
            }
            last.len += 1;
        } else {
            frags.push(Fragment::single(dot, visible));
        }
    }
    frags
}

#[allow(dead_code)]
fn fragment_construction_extraction_root(slots: Vec<(Dot, bool)>) -> Vec<Fragment> {
    fragments_from_slots(slots.into_iter())
}

#[allow(dead_code)]
fn thread_from_slots_extraction_root(slots: Vec<(Dot, bool)>) -> OrderThread {
    OrderThread::from_slots(slots)
}

#[cfg(test)]
mod tests;

#[allow(dead_code)]
#[expect(
    clippy::needless_pass_by_value,
    reason = "owned input exposes the actual borrowed builder call in the extracted graph"
)]
fn thread_construction_extraction_root(frags: Vec<Fragment>) -> OrderThread {
    let mut thread = OrderThread::new();
    thread.build_from_fragments(&frags);
    thread
}
