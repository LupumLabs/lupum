//! Builder consumption enforces seal immutability. An unwound plugin leaves
//! a nonzero depth, even if its caller catches the panic.

pub(crate) fn can_seal(poisoned: bool, depth: u16) -> bool {
    !poisoned && depth == 0
}

/// Branch preflight uses the same action guard without installing the debit.
pub(crate) fn begin(terminal: bool, steps: u64, work: u64) -> Option<(u64, u64)> {
    if terminal || steps == 0 || work == 0 {
        None
    } else {
        Some((steps - 1, work - 1))
    }
}

/// Only the accepted, authorized path may publish a delta or change terminality.
pub(crate) fn publish(accepted: bool, authorized: bool, terminal: bool) -> (bool, bool) {
    if accepted && authorized {
        (true, terminal)
    } else {
        (false, false)
    }
}

#[cfg_attr(not(feature = "host"), allow(dead_code))]
pub(crate) fn evidence_ready(required: bool, presented: bool, verified: bool) -> bool {
    verified && (!required || presented)
}

#[cfg_attr(not(feature = "rlvr"), allow(dead_code))]
pub(crate) fn valid_verdict(
    passed: bool,
    failed_hard: u64,
    spent: u64,
    verification: u64,
    cost: u64,
) -> bool {
    (!passed || failed_hard == 0)
        && verification <= u64::MAX - spent
        && cost == spent + verification
}

/// Update the two counters that determine the all-steps gate.
#[cfg_attr(not(feature = "rlvr"), allow(dead_code))]
pub(crate) fn record(steps: u64, failed: u64, passed: bool) -> Option<(u64, u64)> {
    if steps == u64::MAX || failed > steps {
        None
    } else {
        Some((steps + 1, if passed { failed } else { failed + 1 }))
    }
}

#[cfg_attr(not(feature = "rlvr"), allow(dead_code))]
pub(crate) fn all_passed(steps: u64, failed: u64) -> bool {
    steps != 0 && failed == 0
}
