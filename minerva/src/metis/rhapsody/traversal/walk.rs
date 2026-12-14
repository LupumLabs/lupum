extern crate alloc;

use alloc::vec::Vec;

use super::super::{Anchor, Rhapsody};
use super::Dot;

#[derive(Clone, Copy, Debug)]
enum Frame {
    Visit(Dot),
    Emit(Dot),
}

/// A lazy in-order walk over visible document dots.
///
/// The iterator borrows the store and holds only its pending stack. A resumed
/// walk schedules ancestor levels lazily, so a window ending in the current
/// subtree never pays for the remaining climb. Invisible skeleton is traversed
/// because tombstones still anchor descendants.
#[derive(Clone, Debug)]
pub struct OrderWalk<'a> {
    rhapsody: &'a Rhapsody,
    stack: Vec<Frame>,
    climb: Option<Dot>,
}

impl OrderWalk<'_> {
    pub(super) fn from_start(rhapsody: &Rhapsody) -> OrderWalk<'_> {
        let mut stack = Vec::new();
        for root in rhapsody
            .children
            .iter(&rhapsody.skeleton, Anchor::Origin)
            .rev()
        {
            stack.push(Frame::Visit(root));
        }
        OrderWalk {
            rhapsody,
            stack,
            climb: None,
        }
    }

    pub(super) fn after(rhapsody: &Rhapsody, dot: Dot) -> Option<OrderWalk<'_>> {
        if !rhapsody.skeleton.contains(dot) || rhapsody.unplaced.contains(&dot) {
            return None;
        }
        let mut stack = Vec::new();
        for child in rhapsody
            .children
            .iter(&rhapsody.skeleton, Anchor::After(dot.into()))
            .rev()
        {
            stack.push(Frame::Visit(child));
        }
        Some(OrderWalk {
            rhapsody,
            stack,
            climb: Some(dot),
        })
    }

    fn climb_one_level(&mut self) -> Option<()> {
        let cursor = self.climb?;
        let locus = self.rhapsody.skeleton.get(&cursor)?;
        match locus.anchor {
            Anchor::Origin => {
                self.climb = None;
                let bucket = self
                    .rhapsody
                    .children
                    .bucket(&self.rhapsody.skeleton, Anchor::Origin)?;
                let pos = self.rhapsody.sibling_position(&bucket, cursor)?;
                for child in bucket.suffix(pos).rev() {
                    self.stack.push(Frame::Visit(child));
                }
            }
            Anchor::After(parent) => {
                self.climb = Some(Dot::try_from(parent).ok()?);
                let bucket = self
                    .rhapsody
                    .children
                    .bucket(&self.rhapsody.skeleton, Anchor::After(parent))?;
                let pos = self.rhapsody.sibling_position(&bucket, cursor)?;
                for child in bucket.suffix(pos).rev() {
                    self.stack.push(Frame::Visit(child));
                }
            }
            Anchor::Before(parent) => {
                let parent_dot = Dot::try_from(parent).ok()?;
                self.climb = Some(parent_dot);
                for child in self
                    .rhapsody
                    .children
                    .iter(&self.rhapsody.skeleton, Anchor::After(parent))
                    .rev()
                {
                    self.stack.push(Frame::Visit(child));
                }
                self.stack.push(Frame::Emit(parent_dot));
                let bucket = self
                    .rhapsody
                    .children
                    .bucket(&self.rhapsody.skeleton, Anchor::Before(parent))?;
                let pos = self.rhapsody.sibling_position(&bucket, cursor)?;
                for child in bucket.prefix(pos) {
                    self.stack.push(Frame::Visit(child));
                }
            }
        }
        Some(())
    }

    /// Advances to the next skeleton slot and reports its visibility.
    pub(in super::super) fn next_slot(&mut self) -> Option<(Dot, bool)> {
        loop {
            while let Some(frame) = self.stack.pop() {
                match frame {
                    Frame::Emit(dot) => {
                        return Some((dot, self.rhapsody.visible.contains(dot)));
                    }
                    Frame::Visit(dot) => {
                        for child in self
                            .rhapsody
                            .children
                            .iter(&self.rhapsody.skeleton, Anchor::After(dot.into()))
                            .rev()
                        {
                            self.stack.push(Frame::Visit(child));
                        }
                        self.stack.push(Frame::Emit(dot));
                        for child in self
                            .rhapsody
                            .children
                            .iter(&self.rhapsody.skeleton, Anchor::Before(dot.into()))
                        {
                            self.stack.push(Frame::Visit(child));
                        }
                    }
                }
            }
            self.climb_one_level()?;
        }
    }
}

impl Iterator for OrderWalk<'_> {
    type Item = Dot;

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            let (dot, visible) = self.next_slot()?;
            if visible {
                return Some(dot);
            }
        }
    }
}

impl core::iter::FusedIterator for OrderWalk<'_> {}
