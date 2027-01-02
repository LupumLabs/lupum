//! Positive rational tick lengths and half-open intervals in absolute ticks.

pub(crate) fn same_period(a: (u64, u64), b: (u64, u64)) -> bool {
    a.0 != 0
        && a.1 != 0
        && b.0 != 0
        && b.1 != 0
        && a.0 as u128 * b.1 as u128 == b.0 as u128 * a.1 as u128
}

pub(crate) fn finalized(start: i64, end: i64, held: u32) -> Option<(i64, i64)> {
    if end < i64::MIN + held as i64 {
        return None;
    }
    let stop = end - held as i64;
    if start < stop {
        Some((start, stop))
    } else {
        None
    }
}

pub(crate) fn common(a: (i64, i64), b: (i64, i64)) -> Option<(i64, i64)> {
    let start = if a.0 > b.0 { a.0 } else { b.0 };
    let end = if a.1 < b.1 { a.1 } else { b.1 };
    finalized(start, end, 0)
}
