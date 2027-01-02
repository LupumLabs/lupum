//! Bounded growth for partially buffered records.

use alloc::vec::Vec;

/// A line assembled across chunks must still fit a single slice.
pub(crate) const fn ceiling(requested: usize) -> usize {
    if requested > isize::MAX as usize {
        isize::MAX as usize
    } else {
        requested
    }
}

/// The caller has already bounded the combined length by `limit`.
fn additional(held: usize, incoming: usize, capacity: usize, limit: usize) -> usize {
    let needed = held + incoming;
    if needed <= capacity {
        return 0;
    }
    // Here capacity < needed <= isize::MAX, so doubling fits usize.
    let doubled = capacity * 2;
    let target = if doubled > limit {
        limit
    } else if doubled < needed {
        needed
    } else {
        doubled
    };
    target - held
}

/// Cap each growth request even when doubling would exceed the slice limit.
fn reserve_bounded(buf: &mut Vec<u8>, incoming: usize, limit: usize) {
    let extra = additional(buf.len(), incoming, buf.capacity(), limit);
    if extra != 0 {
        buf.reserve_exact(extra);
    }
}

pub(crate) fn append_bounded(buf: &mut Vec<u8>, chunk: &[u8], limit: usize) {
    reserve_bounded(buf, chunk.len(), limit);
    append_reserved(buf, chunk);
}

/// The reservation covers this entire piece, including an empty final piece.
fn append_reserved(buf: &mut Vec<u8>, chunk: &[u8]) {
    buf.extend_from_slice(chunk);
}

/// The transfer fits both the offered slice and the space up to the target.
pub(crate) fn append_prefix(buf: &mut Vec<u8>, input: &mut &[u8], count: usize, target: usize) {
    reserve_bounded(buf, count, target);
    append_reserved_prefix(buf, input, count);
}

fn append_reserved_prefix(buf: &mut Vec<u8>, input: &mut &[u8], count: usize) {
    let bytes = *input;
    let (chunk, rest) = bytes.split_at(count);
    append_reserved(buf, chunk);
    *input = rest;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lines::Lines;
    use proptest::prelude::*;

    #[test]
    fn small_line_ceilings_bound_incremental_buffer_growth() {
        // An allocator can return extra capacity. Bound the request.
        assert_eq!(additional(8, 1, 8, 13), 5);
        assert_eq!(additional(12, 1, 12, 13), 1);
        assert_eq!(additional(12, 1, 16, 13), 0);
    }

    #[test]
    fn growth_at_the_slice_limit_requests_only_the_missing_bytes() {
        let max = isize::MAX as usize;
        assert_eq!(ceiling(usize::MAX), max);
        assert_eq!(additional(max - 3, 3, max - 3, max), 3);
        assert_eq!(additional(4, 4, 1024, 8), 0);
        let mut lines = Lines::new(usize::MAX);
        for _ in 0..500 {
            assert_eq!(lines.next_line(&mut &b"a"[..]), Ok(None));
        }
        assert_eq!(lines.next_line(&mut &b"\n"[..]), Ok(Some(&[b'a'; 500][..])));
        assert!(lines.rest().is_empty());
    }

    proptest! {
        #[test]
        fn reservation_matches_wide_arithmetic(
            requested in any::<usize>(), len in any::<usize>(), chunk in any::<usize>(),
            capacity in any::<usize>(),
        ) {
            let limit = ceiling(requested);
            let held = len % (limit + 1);
            let incoming = chunk % (limit - held + 1);
            let capacity = capacity.max(held);
            let needed = held as u128 + incoming as u128;
            let expected = if needed <= capacity as u128 {
                0
            } else {
                (2 * capacity as u128).max(needed).min(limit as u128) - held as u128
            };
            prop_assert_eq!(additional(held, incoming, capacity, limit) as u128, expected);
        }
    }
}
