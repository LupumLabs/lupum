extern crate alloc;

use alloc::{collections::BTreeSet, vec, vec::Vec};

use super::have;
use crate::metis::{Cut, Dot, DotSet};
use proptest::prelude::*;

#[derive(Clone, Debug)]
enum Operation {
    New,
    Default,
    Drop(usize),
    Clone(usize),
    Insert(usize, u32, u64),
    Restrict(usize, Vec<u32>),
    Merge(usize, usize),
    Intersect(usize, usize),
    FromWitnessed(Vec<(u32, u64)>),
    DecodeBytes(Vec<(u32, u64)>),
    DecodeBytesWithBudget(Vec<(u32, u64)>),
    DecodePrefix(Vec<(u32, u64)>, Vec<u8>),
    DecodePrefixWithBudget(Vec<(u32, u64)>, Vec<u8>),
}

fn operation() -> impl Strategy<Value = Operation> {
    let entries = || prop::collection::vec((0u32..4, 1u64..16), 0..24);
    let tail = || prop::collection::vec(any::<u8>(), 0..24);
    prop_oneof![
        Just(Operation::New),
        Just(Operation::Default),
        any::<usize>().prop_map(Operation::Drop),
        any::<usize>().prop_map(Operation::Clone),
        (any::<usize>(), 0u32..4, 1u64..16)
            .prop_map(|(index, station, counter)| Operation::Insert(index, station, counter)),
        (any::<usize>(), prop::collection::vec(0u32..6, 0..12))
            .prop_map(|(index, roster)| Operation::Restrict(index, roster)),
        (any::<usize>(), any::<usize>()).prop_map(|(left, right)| Operation::Merge(left, right)),
        (any::<usize>(), any::<usize>())
            .prop_map(|(left, right)| Operation::Intersect(left, right)),
        entries().prop_map(Operation::FromWitnessed),
        entries().prop_map(Operation::DecodeBytes),
        entries().prop_map(Operation::DecodeBytesWithBudget),
        (entries(), tail()).prop_map(|(entries, tail)| Operation::DecodePrefix(entries, tail)),
        (entries(), tail())
            .prop_map(|(entries, tail)| Operation::DecodePrefixWithBudget(entries, tail)),
    ]
}

#[derive(Clone, Debug)]
struct HeldValue {
    handle: usize,
    dots: DotSet,
}

fn hold(held: &mut Vec<HeldValue>, next_handle: &mut usize, dots: DotSet) {
    let handle = *next_handle;
    *next_handle = next_handle
        .checked_add(1)
        .expect("the bounded operation trace cannot exhaust handles");
    held.push(HeldValue { handle, dots });
}

fn frame(dots: &DotSet) -> crate::metis::HaveSetFrameV1 {
    dots.encode_v1()
        .expect("the bounded session value is v1-encodable")
}

fn check_observations(held: &[HeldValue]) -> Result<(), TestCaseError> {
    let before = held.to_vec();

    for entry in held {
        let oracle: BTreeSet<Dot> = entry.dots.dots().collect();
        let floor = entry.dots.floor();
        let high_water = entry.dots.high_water();
        let mut expected_exceptions = 0usize;

        for station in 0u32..6 {
            prop_assert!(Dot::try_from((station, 0)).is_err());

            for counter in 1u64..=17 {
                let dot = Dot::try_from((station, counter))
                    .expect("the observation domain excludes zero");
                prop_assert_eq!(entry.dots.contains(dot), oracle.contains(&dot));
            }

            let expected_high_water = oracle
                .iter()
                .filter(|dot| dot.station() == station)
                .map(|dot| dot.counter())
                .max()
                .unwrap_or(0);
            let expected_floor = (1u64..=expected_high_water)
                .take_while(|counter| {
                    let dot = Dot::try_from((station, *counter)).expect("the prefix starts at one");
                    oracle.contains(&dot)
                })
                .last()
                .unwrap_or(0);

            prop_assert_eq!(floor.get(station), expected_floor);
            prop_assert_eq!(high_water.get(station), expected_high_water);
            prop_assert!(floor.get(station) <= high_water.get(station));
            expected_exceptions += oracle
                .iter()
                .filter(|dot| dot.station() == station && dot.counter() > expected_floor)
                .count();
        }

        let encoded = frame(&entry.dots);
        let bytes = encoded.as_bytes();
        prop_assert_eq!(
            encoded.required_budget(),
            crate::metis::HaveSetDecodeBudget::new(expected_exceptions)
        );

        let default = DotSet::from_bytes(bytes);
        if expected_exceptions <= bytes.len() {
            prop_assert_eq!(default, Ok(entry.dots.clone()));
        } else {
            prop_assert!(
                matches!(
                    default,
                    Err(crate::metis::HaveSetDecodeError::RunTooLong { .. })
                ),
                "the byte-derived default must refuse an over-budget expansion"
            );
        }

        let tail = [0xa5, 0x5a, 0xff];
        let mut framed = bytes.to_vec();
        framed.extend_from_slice(&tail);
        let budget = encoded.required_budget();
        prop_assert_eq!(
            DotSet::from_bytes_with_budget(bytes, budget),
            Ok(entry.dots.clone())
        );
        let (decoded, suffix) = DotSet::from_prefix_with_budget(&framed, budget)
            .expect("the exact exception budget admits the canonical prefix");
        prop_assert_eq!(&decoded, &entry.dots);
        prop_assert_eq!(suffix, tail);
    }

    prop_assert_eq!(held.len(), before.len());
    for (after, before) in held.iter().zip(&before) {
        prop_assert_eq!(after.handle, before.handle);
        prop_assert_eq!(&after.dots, &before.dots);
    }

    Ok(())
}

proptest! {
    /// Every finite admitted execution retains uniquely owned canonical values.
    #[test]
    fn prop_admitted_client_session_preserves_exact_observations(
        operations in prop::collection::vec(operation(), 0..48),
    ) {
        let mut held = Vec::<HeldValue>::new();
        let mut next_handle = 0usize;

        for operation in operations {
            match operation {
                Operation::New => hold(&mut held, &mut next_handle, DotSet::new()),
                Operation::Default => hold(&mut held, &mut next_handle, DotSet::default()),
                Operation::Drop(index) if !held.is_empty() => {
                    let index = index % held.len();
                    let _ = held.swap_remove(index);
                }
                Operation::Clone(index) if !held.is_empty() => {
                    let dots = held[index % held.len()].dots.clone();
                    hold(&mut held, &mut next_handle, dots);
                }
                Operation::Insert(index, station, counter) if !held.is_empty() => {
                    let index = index % held.len();
                    let dot = Dot::try_from((station, counter))
                        .expect("the strategy generates nonzero counters");
                    let _ = held[index].dots.insert(dot);
                }
                Operation::Restrict(index, roster) if !held.is_empty() => {
                    let source = &held[index % held.len()].dots;
                    let selected: BTreeSet<u32> = roster.iter().copied().collect();
                    let expected: Vec<(u32, u64)> = source
                        .dots()
                        .filter(|dot| selected.contains(&dot.station()))
                        .map(|dot| (dot.station(), dot.counter()))
                        .collect();
                    let result = source.restrict(roster);
                    prop_assert_eq!(&result, &have(&expected));
                    hold(&mut held, &mut next_handle, result);
                }
                Operation::Merge(left, right) if !held.is_empty() => {
                    let result = held[left % held.len()]
                        .dots
                        .merge(&held[right % held.len()].dots);
                    hold(&mut held, &mut next_handle, result);
                }
                Operation::Intersect(left, right) if !held.is_empty() => {
                    let result = held[left % held.len()]
                        .dots
                        .intersect(&held[right % held.len()].dots);
                    hold(&mut held, &mut next_handle, result);
                }
                Operation::FromWitnessed(entries) => {
                    let cut = Cut::floor_of(&have(&entries));
                    let result = DotSet::from_witnessed(&cut);
                    prop_assert_eq!(&result.floor(), cut.as_vector());
                    prop_assert_eq!(&result.high_water(), cut.as_vector());
                    prop_assert_eq!(result.exceptions_len(), 0);
                    hold(&mut held, &mut next_handle, result);
                }
                Operation::DecodeBytes(entries) => {
                    let source = have(&entries);
                    let encoded = frame(&source);
                    let decoded = DotSet::from_bytes_with_budget(
                        encoded.as_bytes(),
                        encoded.required_budget(),
                    )
                    .expect("the frame's exact budget admits it");
                    hold(&mut held, &mut next_handle, decoded);
                }
                Operation::DecodeBytesWithBudget(entries) => {
                    let source = have(&entries);
                    let budget = crate::metis::HaveSetDecodeBudget::new(source.dots().count());
                    let encoded = frame(&source);
                    let decoded = DotSet::from_bytes_with_budget(encoded.as_bytes(), budget)
                        .expect("the exact dot budget admits an encoded DotSet");
                    hold(&mut held, &mut next_handle, decoded);
                }
                Operation::DecodePrefix(entries, tail) => {
                    let source = have(&entries);
                    let mut bytes = frame(&source).into_bytes();
                    bytes.extend_from_slice(&tail);
                    let (decoded, remaining) = DotSet::from_prefix(&bytes)
                        .expect("an encoded DotSet is a valid prefix");
                    prop_assert_eq!(remaining, tail.as_slice());
                    hold(&mut held, &mut next_handle, decoded);
                }
                Operation::DecodePrefixWithBudget(entries, tail) => {
                    let source = have(&entries);
                    let budget = crate::metis::HaveSetDecodeBudget::new(source.dots().count());
                    let mut bytes = frame(&source).into_bytes();
                    bytes.extend_from_slice(&tail);
                    let (decoded, remaining) = DotSet::from_prefix_with_budget(&bytes, budget)
                        .expect("the exact dot budget admits an encoded DotSet prefix");
                    prop_assert_eq!(remaining, tail.as_slice());
                    hold(&mut held, &mut next_handle, decoded);
                }
                _ => {}
            }

            let handles: BTreeSet<usize> = held.iter().map(|entry| entry.handle).collect();
            prop_assert_eq!(handles.len(), held.len());
            prop_assert!(handles.iter().all(|handle| *handle < next_handle));

            for entry in &held {
                let entries: Vec<(u32, u64)> = entry
                    .dots
                    .dots()
                    .map(|dot| (dot.station(), dot.counter()))
                    .collect();
                prop_assert_eq!(have(&entries), entry.dots.clone());
            }

            check_observations(&held)?;
        }
    }
}
