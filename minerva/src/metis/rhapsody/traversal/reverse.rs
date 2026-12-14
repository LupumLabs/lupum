use super::super::Rhapsody;
use super::Dot;

/// A lazy exact-size walk over visible dots in reverse document order.
///
/// Each step descends the order thread's aggregates, so a `k`-element window
/// costs `O(k log n)` without materializing the document order.
#[derive(Clone, Debug)]
pub struct OrderWalkRev<'a> {
    rhapsody: &'a Rhapsody,
    remaining: usize,
}

impl OrderWalkRev<'_> {
    pub(super) fn from_end(rhapsody: &Rhapsody) -> OrderWalkRev<'_> {
        OrderWalkRev {
            rhapsody,
            remaining: rhapsody.thread.visible_len(),
        }
    }

    pub(super) fn before(rhapsody: &Rhapsody, dot: Dot) -> Option<OrderWalkRev<'_>> {
        rhapsody
            .thread
            .position_of(dot)
            .map(|(_, visible_before)| OrderWalkRev {
                rhapsody,
                remaining: visible_before,
            })
    }
}

impl Iterator for OrderWalkRev<'_> {
    type Item = Dot;

    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        self.remaining -= 1;
        self.rhapsody.order_at(self.remaining)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}

impl ExactSizeIterator for OrderWalkRev<'_> {}
impl core::iter::FusedIterator for OrderWalkRev<'_> {}
