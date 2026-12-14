extern crate alloc;

use alloc::collections::BTreeSet;
use alloc::vec::Vec;

/// Compresses an ascending exception set into maximal runs of consecutive dots,
/// each `(start, len)` with `len >= 1`. Consecutive dots fold into one run, so
/// the output is strictly separated (each run's `start` exceeds the previous
/// run's end plus one), which is exactly the canonical form the decoder demands.
// Explicit branching keeps the pinned translator on modeled Option paths.
#[allow(clippy::option_if_let_else)]
pub(super) fn maximal_runs(above: &BTreeSet<u64>) -> Vec<(u64, u64)> {
    let mut runs: Vec<(u64, u64)> = Vec::new();
    let mut current: Option<(u64, u64)> = None;

    for &dot in above {
        match current {
            Some((start, len)) => {
                // `start + len` is the first dot beyond the run. It cannot
                // overflow when a larger exception remains.
                let continues = match start.checked_add(len) {
                    Some(next) => next == dot,
                    None => false,
                };
                if continues {
                    current = Some((start, len + 1));
                } else {
                    runs.push((start, len));
                    current = Some((dot, 1));
                }
            }
            None => current = Some((dot, 1)),
        }
    }

    if let Some(run) = current {
        runs.push(run);
    }
    runs
}

/// Counts the canonical runs without allocating their representation.
// Explicit branching keeps the pinned translator on modeled Option paths.
#[allow(clippy::option_if_let_else)]
pub(super) fn maximal_run_count(above: &BTreeSet<u64>) -> usize {
    let mut previous: Option<u64> = None;
    let mut count = 0usize;
    for &dot in above {
        let starts_run = match previous {
            Some(last) => match last.checked_add(1) {
                Some(next) => next != dot,
                None => true,
            },
            None => true,
        };
        if starts_run {
            count = count.saturating_add(1);
        }
        previous = Some(dot);
    }
    count
}
