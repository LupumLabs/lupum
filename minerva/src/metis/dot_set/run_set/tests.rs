extern crate alloc;

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::vec::Vec;

use proptest::prelude::*;

use super::RunSet;

/// Counters a window spans above its base.
const WINDOW: u64 = 48;

/// Panics unless `set` holds exactly `model`, in canonical form.
#[track_caller]
fn check(set: &RunSet, model: &BTreeSet<u64>) {
    let mut expected: Vec<(u64, u64)> = Vec::new();
    for &counter in model {
        match expected.last_mut() {
            Some((_, last)) if *last == counter - 1 => *last = counter,
            _ => expected.push((counter, counter)),
        }
    }
    assert_eq!(set.runs().collect::<Vec<_>>(), expected);
    assert_eq!(set.run_count(), expected.len());
    assert_eq!(set.dots(), model.len() as u64);
    assert_eq!(set.is_empty(), model.is_empty());
    assert_eq!(set.last(), model.last().copied());
    assert_eq!(format!("{set:?}"), format!("{model:?}"));

    let mut counters = set.counters();
    for (taken, &counter) in model.iter().enumerate() {
        let left = model.len() - taken;
        assert_eq!(counters.size_hint(), (left, Some(left)));
        assert_eq!(counters.next(), Some(counter));
    }
    assert_eq!(counters.size_hint(), (0, Some(0)));
    assert_eq!(counters.next(), None);
}

/// A window at the bottom of the counter range or against its ceiling.
fn arb_base() -> impl Strategy<Value = u64> {
    prop_oneof![Just(0), Just(u64::MAX - WINDOW)]
}

/// Ranges by offset into the window: first, length less one, and whether to add.
fn arb_edits() -> impl Strategy<Value = Vec<(u64, u64, bool)>> {
    prop::collection::vec((1..=WINDOW, 0u64..10, prop::bool::weighted(0.6)), 0..24)
}

fn replay(base: u64, edits: &[(u64, u64, bool)]) -> (RunSet, BTreeSet<u64>) {
    let (mut set, mut model) = (RunSet::new(), BTreeSet::new());
    for &(at, more, add) in edits {
        let first = base + at;
        let last = first.saturating_add(more);
        if add {
            let grows = (first..=last).any(|counter| !model.contains(&counter));
            assert_eq!(set.insert(first, last), grows);
            model.extend(first..=last);
        } else {
            set.remove(first, last);
            model.retain(|counter| !(first..=last).contains(counter));
        }
        check(&set, &model);
    }
    (set, model)
}

proptest! {
    #[test]
    fn edits_and_range_reads_match_the_counters(
        base in arb_base(),
        edits in arb_edits(),
        (at, more) in (1..=WINDOW, 0u64..20),
    ) {
        let (set, model) = replay(base, &edits);
        let first = base + at;
        let last = first.saturating_add(more);
        let inside: BTreeSet<u64> = model.range(first..=last).copied().collect();
        prop_assert_eq!(set.contains(first), model.contains(&first));
        prop_assert_eq!(set.holds(first, last), inside.len() as u64 == last - first + 1);
    }

    #[test]
    fn a_cursor_finds_the_first_run_that_reaches_each_counter(
        gaps in prop::collection::vec((2u64..6, 0u64..3), 0..60),
        lowest in prop::option::of(1u64..40),
        jumps in prop::collection::vec(prop_oneof![0u64..6, 0u64..120], 0..30),
    ) {
        let mut runs: Vec<_> = lowest.map(|end| (1, end)).into_iter().collect();
        let mut set = RunSet::new();
        let mut end = lowest.unwrap_or(0);
        for (gap, more) in gaps {
            let start = end + gap;
            end = start + more;
            runs.push((start, end));
            prop_assert!(set.insert(start, end));
        }
        let (mut cursor, mut counter) = (set.cursor(lowest.map(|end| (1, end))), 1);
        for jump in jumps {
            counter += jump;
            let found = runs.iter().copied().find(|&(_, end)| counter <= end);
            prop_assert_eq!(cursor.seek(counter), found);
        }
    }

    #[test]
    fn absorption_stops_at_the_first_missing_counter(
        base in arb_base(), edits in arb_edits(), at in 0..=WINDOW,
    ) {
        let (mut set, mut model) = replay(base, &edits);
        let mut end = base + at;
        while let Some(next) = end.checked_add(1) && model.contains(&next) {
            end = next;
        }
        model.retain(|&counter| counter > end);
        prop_assert_eq!(set.absorb_into(base + at), end);
        check(&set, &model);
    }
}

#[test]
fn a_run_joins_the_neighbours_it_touches() {
    for (first, last, expected) in [
        (5, 5, &[(2, 7), (10, 11)][..]),
        (5, 8, &[(2, 8), (10, 11)]),
        (5, 9, &[(2, 11)]),
        (8, 9, &[(2, 4), (6, 11)]),
        (9, 9, &[(2, 4), (6, 7), (9, 11)]),
        (12, 14, &[(2, 4), (6, 7), (10, 14)]),
        (1, 20, &[(1, 20)]),
        (3, 4, &[(2, 4), (6, 7), (10, 11)]),
    ] {
        let mut set = RunSet::from([2, 3, 4, 6, 7, 10, 11]);
        let _ = set.insert(first, last);
        assert!(set.runs().eq(expected.iter().copied()), "{first}..={last}");
    }
}

#[test]
fn removal_splits_and_trims_runs() {
    for (first, last, expected) in [
        (5, 5, &[(2, 4), (6, 9), (12, 13)][..]),
        (2, 2, &[(3, 9), (12, 13)]),
        (9, 9, &[(2, 8), (12, 13)]),
        (4, 12, &[(2, 3), (13, 13)]),
        (10, 11, &[(2, 9), (12, 13)]),
        (1, 20, &[]),
    ] {
        let mut set = RunSet::new();
        assert!(set.insert(2, 9) && set.insert(12, 13));
        set.remove(first, last);
        assert!(set.runs().eq(expected.iter().copied()), "{first}..={last}");
    }
}

/// The largest sets a station can park, which no per-counter model can hold.
#[test]
fn counts_reach_the_counter_ceiling() {
    let mut set = RunSet::new();
    assert!(set.insert(1, u64::MAX));
    assert_eq!(set.dots(), u64::MAX);
    assert!(!set.insert(1, u64::MAX));
    assert_eq!((set.run_count(), set.dots()), (1, u64::MAX));

    set.remove(7, 7);
    assert_eq!((set.run_count(), set.dots()), (2, u64::MAX - 1));
    assert_eq!(set.last(), Some(u64::MAX));
    assert_eq!(set.absorb_into(6), 6);
    assert_eq!(set.absorb_into(7), u64::MAX);
    assert!(set.is_empty());
    assert_eq!(set.dots(), 0);
}
