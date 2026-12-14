extern crate alloc;

use alloc::vec::Vec;
use core::num::NonZeroU64;

use super::Dot;

pub(super) const BRANCH: usize = 8;
pub(super) const LEAF_FRAGS: usize = 8;
pub(super) const FRAG_CAP: usize = 64;

/// A maximal walk-contiguous run from one station.
///
/// `base` is an identity, `len` is in `1..=FRAG_CAP`, and bits at or above
/// `len` are clear in `visible`.
#[derive(Clone, Copy, Debug)]
pub(super) struct Fragment {
    pub(super) station: u32,
    pub(super) base: NonZeroU64,
    pub(super) len: u8,
    pub(super) visible: u64,
}

impl Fragment {
    pub(super) const fn single(dot: Dot, visible: bool) -> Self {
        Self {
            station: dot.station(),
            base: dot.counter_nonzero(),
            len: 1,
            visible: if visible { 1 } else { 0 },
        }
    }

    pub(super) const fn slots(&self) -> usize {
        self.len as usize
    }

    pub(super) const fn visible_count(&self) -> usize {
        self.visible.count_ones() as usize
    }

    pub(super) const fn base_dot(&self) -> Dot {
        Dot::new(self.station, self.base)
    }
}

/// A tree node with exact subtree slot and visibility aggregates.
#[derive(Clone, Debug)]
pub(super) struct Node {
    pub(super) parent: u32,
    pub(super) slots: usize,
    pub(super) visible: usize,
    pub(super) kind: NodeKind,
}

#[derive(Clone, Debug)]
pub(super) enum NodeKind {
    Internal(Vec<u32>),
    Leaf(Vec<Fragment>),
}
