extern crate alloc;

use alloc::vec::Vec;

use super::children::{Bucket, sibling_cmp};
use super::placement::{Dot, RawDot};
use super::{Anchor, Rhapsody};

mod reverse;
mod walk;

pub use reverse::OrderWalkRev;
pub use walk::OrderWalk;

impl Rhapsody {
    /// Visible dots in document order.
    #[must_use]
    pub fn order(&self) -> Vec<Dot> {
        self.order_walk().collect()
    }

    /// Lazily walks visible dots from the document start.
    #[must_use]
    pub fn order_walk(&self) -> OrderWalk<'_> {
        OrderWalk::from_start(self)
    }

    /// Locates `dot` in a stored sibling bucket.
    pub(super) fn sibling_position(&self, bucket: &Bucket<'_>, dot: Dot) -> Option<usize> {
        match bucket {
            Bucket::Explicit(bucket) => {
                if bucket.last() == Some(&dot) {
                    return Some(bucket.len() - 1);
                }
                let pos = bucket
                    .partition_point(|&other| sibling_cmp(&self.skeleton, other, dot).is_lt());
                (bucket.get(pos) == Some(&dot)).then_some(pos)
            }
            Bucket::Implicit(child) => (*child == dot).then_some(0),
        }
    }

    /// Lazily walks the suffix immediately after a placed element's slot.
    ///
    /// Returns `None` when the element is not in the reachable order.
    #[must_use]
    pub fn order_walk_after(&self, dot: Dot) -> Option<OrderWalk<'_>> {
        OrderWalk::after(self, dot)
    }

    /// Chooses the anchor for a fresh top-rank insertion at a visual caret.
    ///
    /// The caret follows `after`, or precedes the document when it is `None`.
    /// A nonempty successor region is descended through its traversal-first
    /// before-chain so concurrent backward runs remain subtree-contiguous.
    ///
    /// `O(log n)` at the document start and after a placed element. After an
    /// element outside the reachable order, linear in the chain descended.
    #[must_use]
    pub fn anchor_for_visual_insert(&self, after: Option<RawDot>) -> Anchor {
        let base = after.map_or(Anchor::Origin, Anchor::After);
        let Some(head) = self
            .children
            .bucket(&self.skeleton, base)
            .map(|bucket| bucket.first())
        else {
            return base;
        };
        // The caret's slot is followed by the region of `head`, whose first
        // slot is the end of the before-chain, tombstones included.
        let slot = after.map_or(Some(0), |caret| {
            let (slot, _) = self.thread.position_of(Dot::try_from(caret).ok()?)?;
            Some(slot + 1)
        });
        if let Some(successor) = slot.and_then(|slot| self.thread.slot_at(slot)) {
            return Anchor::Before(successor.into());
        }
        // An unplaced caret holds no slot, and neither does its region.
        let mut successor = head;
        while let Some(next) = self
            .children
            .bucket(&self.skeleton, Anchor::Before(successor.into()))
            .map(|bucket| bucket.last())
        {
            successor = next;
        }
        Anchor::Before(successor.into())
    }

    /// Skeleton children in stored rank-descending, dot-ascending order.
    ///
    /// Tombstones remain because they still occupy sibling slots.
    pub fn children_of(&self, anchor: Anchor) -> impl Iterator<Item = Dot> + '_ {
        self.children.iter(&self.skeleton, anchor)
    }

    /// Lazily walks visible dots backward from the document end.
    #[must_use]
    pub fn order_walk_rev(&self) -> OrderWalkRev<'_> {
        OrderWalkRev::from_end(self)
    }

    /// Lazily walks the visible prefix before a placed slot in reverse order.
    ///
    /// Returns `None` when the element is not in the reachable order.
    #[must_use]
    pub fn order_walk_rev_before(&self, dot: Dot) -> Option<OrderWalkRev<'_>> {
        OrderWalkRev::before(self, dot)
    }

    /// Whether a woven dot's anchor chain reaches the origin.
    #[must_use]
    pub fn is_reachable(&self, dot: Dot) -> bool {
        self.skeleton.contains(dot) && !self.unplaced.contains(&dot)
    }
}
