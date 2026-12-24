extern crate alloc;

use alloc::collections::BTreeSet;
use proptest::prelude::*;

use super::super::RunSet;
use super::{Dot, DotSet, StationDots, StationIter};

proptest! {
    #[test]
    fn enumeration_and_hints_match_the_prior_lazy_walk(
        input in prop::collection::vec((0u32..5, 1u64..100), 0..100),
    ) {
        let mut set = DotSet::new();
        let mut expected = BTreeSet::new();
        for (station, counter) in input {
            let dot = Dot::from_parts(station, counter).unwrap();
            let _ = set.insert(dot);
            let _ = expected.insert(dot);
        }
        let mut actual = set.dots();
        let mut prior = set.stations.iter().flat_map(|(&station, slot)| {
            (1..=slot.floor)
                .chain(slot.above.counters())
                .filter_map(move |counter| Dot::from_parts(station, counter).ok())
        });
        for dot in expected {
            prop_assert_eq!(actual.size_hint(), prior.size_hint());
            prop_assert_eq!(actual.next(), Some(dot));
            prop_assert_eq!(prior.next(), Some(dot));
        }
        for _ in 0..3 {
            prop_assert_eq!(actual.size_hint(), prior.size_hint());
            prop_assert_eq!(actual.next(), None);
            prop_assert_eq!(prior.next(), None);
        }
    }
}

#[test]
fn a_ceiling_prefix_is_lazy() {
    let mut set = DotSet::new();
    let _ = set.stations.insert(
        0,
        StationDots {
            floor: u64::MAX,
            above: RunSet::new(),
        },
    );
    let mut iter = set.dots();
    for counter in 1..=3 {
        assert_eq!(iter.next(), Some(Dot::from_parts(0, counter).unwrap()));
    }
}

#[test]
fn a_prefix_finishes_at_the_counter_ceiling() {
    let above = RunSet::new();
    let mut iter = StationIter {
        station: u32::MAX,
        prefix: (u64::MAX - 1)..=u64::MAX,
        above: above.counters(),
    };
    for counter in [u64::MAX - 1, u64::MAX] {
        assert_eq!(
            iter.next(),
            Some(Dot::from_parts(u32::MAX, counter).unwrap())
        );
    }
    assert_eq!(iter.next(), None);
    assert_eq!(iter.next(), None);
    assert_eq!(iter.size_hint(), (0, Some(0)));
}

#[test]
fn sparse_ceiling_exceptions_finish_before_the_next_station() {
    let mut set = DotSet::new();
    let first = Dot::from_parts(0, u64::MAX).unwrap();
    let last = Dot::from_parts(1, 1).unwrap();
    let _ = set.insert(last);
    let _ = set.insert(first);
    let mut iter = set.dots();
    assert_eq!(iter.next(), Some(first));
    assert_eq!(iter.next(), Some(last));
    assert_eq!(iter.next(), None);
}
