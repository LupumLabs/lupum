//! A reservation is a debit up front. Only settlement can issue a refund.

/// Return the next balance and sticky poison bit.
pub(crate) fn charge(left: u64, poisoned: bool, units: u64) -> (u64, bool) {
    if poisoned || units > left {
        (left, true)
    } else {
        (left - units, false)
    }
}

pub(crate) fn settle(left: u64, poisoned: bool, reserved: u64, actual: u64) -> (u64, bool) {
    if poisoned || actual > reserved || reserved > u64::MAX - left {
        (left, true)
    } else {
        (left + (reserved - actual), false)
    }
}

pub(crate) fn intersect(a: (u64, u64, usize), b: (u64, u64, usize)) -> (u64, u64, usize) {
    (
        if a.0 < b.0 { a.0 } else { b.0 },
        if a.1 < b.1 { a.1 } else { b.1 },
        if a.2 < b.2 { a.2 } else { b.2 },
    )
}
