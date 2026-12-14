//! Run-coalesced end-edge segments.

extern crate alloc;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

use super::super::super::placement::Dot;
use super::super::NIL;
use super::forest::EndpointForest;

/// The dot one counter past `dot` on its own station: the successor-shaped
/// edge the ends plane contracts. `None` at the `u64::MAX` ceiling, where
/// no successor exists.
fn successor_of(dot: Dot) -> Option<Dot> {
    dot.counter_nonzero()
        .checked_add(1)
        .map(|next| Dot::new(dot.station(), next))
}

/// The ends side, run-coalesced (arc 11 phase five): an ends edge that
/// points at its own dot successor is arithmetic (honest typing is
/// nothing else), so the forest's nodes are *segments*, maximal
/// successor-edged spans, and only the edges at their tails are stored.
/// Segment extents are derived per query from the break set, so a typing
/// append is pure set arithmetic: no allocation and no forest operation.
///
/// The head invariant that makes contraction sound: an explicit edge's
/// target is always a segment head, because an edge targets the parent's
/// last `After` child, a dot anchored `After` the parent; its own
/// predecessor's successor edge would need the same dot anchored `After`
/// that predecessor, and a dot has one anchor. Successor-shaped edges are
/// therefore never stored, and every stored edge lands on a head.
#[derive(Clone, Debug)]
pub(super) struct SegmentPlane {
    forest: EndpointForest,
    /// Node id to segment head dot.
    seg_heads: Vec<Dot>,
    /// Retired node ids, reused first.
    free: Vec<u32>,
    /// Every segment: head dot to forest node id (`NIL` until an edge
    /// touches the segment).
    heads: BTreeMap<Dot, u32>,
    /// Every segment tail: the placed dots whose ends edge is not their
    /// dot successor (an explicit edge, or none).
    breaks: BTreeSet<Dot>,
}

impl SegmentPlane {
    pub(super) const fn new() -> Self {
        Self {
            forest: EndpointForest::new(),
            seg_heads: Vec::new(),
            free: Vec::new(),
            heads: BTreeMap::new(),
            breaks: BTreeSet::new(),
        }
    }

    pub(super) fn rebuild(sorted: &[Dot], edges: &BTreeMap<Dot, Dot>) -> Self {
        let is_placed = |dot: Dot| sorted.binary_search(&dot).is_ok();
        let mut heads = Vec::new();
        let mut breaks = Vec::new();
        let mut stored = Vec::new();
        let mut current_head = None;
        let mut previous = None;

        for &dot in sorted {
            let extends = previous.is_some_and(|(previous, successor_edged)| {
                successor_edged && successor_of(previous) == Some(dot)
            });
            if !extends {
                heads.push((dot, NIL));
                current_head = Some(dot);
            }
            let successor = successor_of(dot);
            let edge = edges.get(&dot).copied().filter(|&child| is_placed(child));
            let successor_edged = edge.is_some() && edge == successor;
            if !successor_edged {
                breaks.push(dot);
                if let Some(child) = edge {
                    let head = current_head.expect("a scanned dot has a segment head");
                    stored.push((head, child));
                }
            }
            previous = Some((dot, successor_edged));
        }

        let mut plane = Self::new();
        plane.heads = heads.into_iter().collect();
        plane.breaks = breaks.into_iter().collect();
        for (head, child) in stored {
            debug_assert_eq!(
                plane.head_of(child),
                Some(child),
                "a stored edge targets a segment head"
            );
            let child_id = plane.ensure_node(child);
            let id = plane.ensure_node(head);
            plane.forest.replace_parent(id, Some(child_id));
        }
        plane
    }

    #[cfg(test)]
    pub(super) fn heads(&self) -> impl Iterator<Item = Dot> + '_ {
        self.heads.keys().copied()
    }

    #[cfg(test)]
    pub(super) fn is_empty(&self) -> bool {
        self.heads.is_empty()
    }

    /// The head of the segment covering `dot`, `None` for a dot no
    /// segment covers (unplaced or never inserted). Two range probes on
    /// the `O(segments)` sets.
    pub(super) fn head_of(&self, dot: Dot) -> Option<Dot> {
        let (&head, _) = self.heads.range(..=dot).next_back()?;
        if head.station() != dot.station() {
            return None;
        }
        (dot.counter() <= self.tail_of(head).counter()).then_some(head)
    }

    /// The tail of the segment headed at `head`: the first break at or
    /// past it (every segment's last dot is a break, so the probe is
    /// total for a live head).
    fn tail_of(&self, head: Dot) -> Dot {
        let tail = *self
            .breaks
            .range(head..)
            .next()
            .expect("every segment ends at a break");
        debug_assert_eq!(
            tail.station(),
            head.station(),
            "a segment stays inside its station"
        );
        tail
    }

    /// Allocates a forest node for the segment headed at `head`.
    fn alloc_node(&mut self, head: Dot) -> u32 {
        if let Some(id) = self.free.pop() {
            self.forest.reset(id);
            self.seg_heads[id as usize] = head;
            id
        } else {
            let id = u32::try_from(self.seg_heads.len())
                .ok()
                .filter(|&id| id != NIL)
                .expect("the plane's live-entry ceiling bounds segment nodes");
            self.forest.push_node();
            self.seg_heads.push(head);
            id
        }
    }

    /// The forest node of the segment headed at `head`, allocated on
    /// first edge contact.
    fn ensure_node(&mut self, head: Dot) -> u32 {
        let existing = *self.heads.get(&head).expect("a live segment head");
        if existing != NIL {
            return existing;
        }
        let id = self.alloc_node(head);
        let _ = self.heads.insert(head, id);
        id
    }

    /// Registers a newly placed dot as its own single-dot segment; the
    /// caller's edge replacements merge it into its neighbors.
    pub(super) fn insert(&mut self, dot: Dot) -> bool {
        if self.head_of(dot).is_some() {
            return false;
        }
        let _ = self.heads.insert(dot, NIL);
        let _ = self.breaks.insert(dot);
        true
    }

    /// Registers a whole freshly placed chain run `head ..= tail` (one
    /// station, consecutive dots, each the sole `After` child of its
    /// predecessor) as ONE segment: the bulk-ingest form of per-dot
    /// [`insert`](Self::insert) followed by the successor-edge merges the
    /// per-dot protocol would run, whose net effect is exactly this one
    /// head and one break. Refuses a run any existing segment covers
    /// (either end probed; fresh dots are never covered).
    pub(super) fn insert_run(&mut self, head: Dot, tail: Dot) -> bool {
        debug_assert_eq!(
            head.station(),
            tail.station(),
            "a run stays inside its station"
        );
        debug_assert!(
            head.counter() <= tail.counter(),
            "a run's head precedes its tail"
        );
        if self.head_of(head).is_some() || self.head_of(tail).is_some() {
            return false;
        }
        let _ = self.heads.insert(head, NIL);
        let _ = self.breaks.insert(tail);
        true
    }

    /// Retires a sterile placed dot. The excision protocol has already
    /// replaced every touching edge, so the dot is a single-dot,
    /// edge-free segment by the time it leaves.
    pub(super) fn remove(&mut self, dot: Dot) -> bool {
        let Some(head) = self.head_of(dot) else {
            return false;
        };
        debug_assert_eq!(head, dot, "a retiring dot is its own segment head");
        debug_assert_eq!(self.tail_of(dot), dot, "a retiring dot is its own tail");
        if let Some(id) = self.heads.remove(&dot)
            && id != NIL
        {
            debug_assert_eq!(self.forest.root(id), id, "a sterile dot has no end child");
            self.forest.reset(id);
            self.free.push(id);
        }
        let _ = self.breaks.remove(&dot);
        true
    }

    /// The region end of `dot`: the terminal segment's tail, one
    /// amortized-logarithmic forest access past the coverage probes.
    pub(super) fn endpoint(&mut self, dot: Dot) -> Option<Dot> {
        let head = self.head_of(dot)?;
        let id = *self.heads.get(&head).expect("coverage implies a head");
        let terminal_head = if id == NIL {
            head
        } else {
            let root = self.forest.root(id);
            self.seg_heads[root as usize]
        };
        Some(self.tail_of(terminal_head))
    }

    /// Cuts the segment's stored tail edge and links the new one, if any.
    fn set_tail_edge(&mut self, head: Dot, child: Option<Dot>) {
        if let Some(&id) = self.heads.get(&head)
            && id != NIL
        {
            self.forest.replace_parent(id, None);
        }
        let Some(child) = child else {
            return;
        };
        debug_assert_eq!(
            self.head_of(child),
            Some(child),
            "an explicit edge targets a segment head (the one-anchor argument)"
        );
        let child_id = self.ensure_node(child);
        let id = self.ensure_node(head);
        self.forest.replace_parent(id, Some(child_id));
    }

    /// Replaces the ends edge of `dot`. Successor-shaped edges merge
    /// segments; a mid-segment replacement splits at `dot`; everything
    /// else is a stored-edge swap. `false` when `dot` or the named child
    /// is uncovered (the unplaced-component contract the rebuild path
    /// asserts against).
    pub(super) fn replace(&mut self, dot: Dot, child: Option<Dot>) -> bool {
        let Some(head) = self.head_of(dot) else {
            return false;
        };
        if let Some(child) = child
            && self.head_of(child).is_none()
        {
            return false;
        }
        let tail = self.tail_of(head);
        let successor = successor_of(dot);
        if dot.counter() < tail.counter() {
            // `dot` is successor-edged (a segment interior).
            if child == successor {
                return true;
            }
            // Split: [head..dot] keeps the node identity (stored edges
            // land on heads at or below `dot`); [dot+1..tail] is a fresh
            // segment inheriting the stored tail edge, if any.
            let succ = successor.expect("a segment interior has a successor");
            let old_id = *self.heads.get(&head).expect("coverage implies a head");
            let mut new_id = NIL;
            if old_id != NIL {
                let inherited = self.forest.represented_parent(old_id);
                if inherited != NIL {
                    self.forest.replace_parent(old_id, None);
                    new_id = self.alloc_node(succ);
                    self.forest.replace_parent(new_id, Some(inherited));
                }
            }
            let _ = self.heads.insert(succ, new_id);
            let _ = self.breaks.insert(dot);
            self.set_tail_edge(head, child);
            return true;
        }
        // `dot` is the tail: this segment's own edge moves.
        if child.is_some() && child == successor {
            // The successor segment joins: its extent and stored edge
            // transfer to this head, and its node retires (nothing
            // targets a successor-shaped head, the one-anchor argument).
            let succ = successor.expect("a successor-shaped child exists");
            let succ_id = self
                .heads
                .remove(&succ)
                .expect("the covered successor child is a segment head");
            let my_id = *self.heads.get(&head).expect("coverage implies a head");
            if my_id != NIL {
                self.forest.replace_parent(my_id, None);
            }
            let _ = self.breaks.remove(&dot);
            if succ_id != NIL {
                let inherited = self.forest.represented_parent(succ_id);
                if inherited != NIL {
                    self.forest.replace_parent(succ_id, None);
                    let id = self.ensure_node(head);
                    self.forest.replace_parent(id, Some(inherited));
                }
                debug_assert_eq!(
                    self.forest.root(succ_id),
                    succ_id,
                    "a merged head keeps no children"
                );
                self.forest.reset(succ_id);
                self.free.push(succ_id);
            }
            return true;
        }
        self.set_tail_edge(head, child);
        true
    }

    /// Segments held (the coalescing accounting read: on honest chained
    /// traffic this is the run count, not the placed-dot count).
    #[cfg(test)]
    pub(super) fn segments(&self) -> usize {
        self.heads.len()
    }

    /// Placed dots covered, summed over segment extents: `O(segments)`.
    #[cfg(test)]
    pub(super) fn covered(&self) -> usize {
        self.heads
            .keys()
            .map(|&head| {
                usize::try_from(self.tail_of(head).counter() - head.counter() + 1)
                    .expect("span fits")
            })
            .sum()
    }

    #[cfg(test)]
    pub(super) fn live_nodes(&self) -> usize {
        self.heads.values().filter(|&&id| id != NIL).count()
    }

    #[cfg(test)]
    pub(super) fn check_invariants(&self) {
        assert_eq!(self.heads.len(), self.breaks.len(), "one tail per segment");
        let mut prev: Option<Dot> = None;
        for (&head, &id) in &self.heads {
            let tail = self.tail_of(head);
            assert!(
                head.counter() <= tail.counter(),
                "a segment's head precedes its tail"
            );
            if let Some(prev_tail) = prev
                && prev_tail.station() == head.station()
            {
                assert!(
                    prev_tail.counter() < head.counter(),
                    "segments never overlap"
                );
            }
            prev = Some(tail);
            if id != NIL {
                assert_eq!(self.seg_heads[id as usize], head, "node names its head");
            }
        }
        let live = self.live_nodes();
        assert_eq!(
            live + self.free.len(),
            self.seg_heads.len(),
            "every node is live or retired"
        );
    }
}
