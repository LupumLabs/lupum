use alloc::rc::Rc;
use core::cell::Cell;
use core::cmp::Ordering;

use proptest::prelude::*;

use super::*;
use crate::metis::{DotFun, Dotted};

extern crate std;

fn within_merge_deadline(name: &str, run: impl FnOnce()) {
    use std::process::{Command, Stdio};
    use std::time::{Duration, Instant};

    const CASE: &str = "MINERVA_COMPACT_MERGE_CASE";
    if std::env::var(CASE).is_ok_and(|child| child == name) {
        run();
        std::println!("MINERVA_COMPACT_MERGE_CASE_DONE:{name}");
        return;
    }
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            &alloc::format!("metis::causal_store::dot_map::store::tests::{name}"),
            "--nocapture",
        ])
        .env(CASE, name)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let started = Instant::now();
    loop {
        if child.try_wait().unwrap().is_some() {
            let output = child.wait_with_output().unwrap();
            assert!(
                output.status.success(),
                "{name}: {}{}",
                alloc::string::String::from_utf8_lossy(&output.stdout),
                alloc::string::String::from_utf8_lossy(&output.stderr),
            );
            assert!(
                alloc::string::String::from_utf8_lossy(&output.stdout)
                    .contains(&alloc::format!("MINERVA_COMPACT_MERGE_CASE_DONE:{name}")),
                "{name}: the selected child case did not complete",
            );
            return;
        }
        if started.elapsed() >= Duration::from_secs(5) {
            let _ = child.kill();
            let _ = child.wait().unwrap();
            panic!("{name} exceeded the compact merge deadline");
        }
        std::thread::sleep(Duration::from_millis(10));
    }
}

fn dense_prefix(station: u32, floor: u64) -> DotSet {
    let mut bytes = alloc::vec![1];
    bytes.extend_from_slice(&1u32.to_be_bytes());
    bytes.extend_from_slice(&station.to_be_bytes());
    bytes.extend_from_slice(&floor.to_be_bytes());
    bytes.extend_from_slice(&0u32.to_be_bytes());
    DotSet::from_bytes(&bytes).unwrap()
}

#[test]
fn compact_unrelated_context_only_removal_preserves_held_key() {
    within_merge_deadline(
        "compact_unrelated_context_only_removal_preserves_held_key",
        || {
            let mine = DotMap::singleton(1u8, dense_prefix(1, 1));
            let context = dense_prefix(1, 1);
            let removal = dense_prefix(2, u64::MAX);
            let pure = mine.causal_merge(&context, &DotMap::new(), &removal);
            let mut folded = mine.clone();
            folded.causal_merge_from(&context, &DotMap::new(), &removal);
            assert_eq!(folded, pure);
            assert_eq!(folded, mine);
        },
    );
}

#[test]
fn compact_unrelated_full_state_context_merges_existing_and_new_keys() {
    within_merge_deadline(
        "compact_unrelated_full_state_context_merges_existing_and_new_keys",
        || {
            let mut mine =
                DotMap::from_disjoint([(1u8, dense_prefix(1, 1)), (2u8, dense_prefix(3, 1))])
                    .unwrap();
            let context = mine.support();
            let theirs =
                DotMap::from_disjoint([(2u8, dense_prefix(3, 1)), (3u8, dense_prefix(4, 1))])
                    .unwrap();
            let other_context = dense_prefix(2, u64::MAX).merge(&theirs.support());
            let pure = mine.causal_merge(&context, &theirs, &other_context);
            mine.causal_merge_from(&context, &theirs, &other_context);
            assert_eq!(mine, pure);
            assert_eq!(mine.len(), 3);
        },
    );
}

#[test]
fn compact_unrelated_context_does_not_scan_an_empty_child() {
    within_merge_deadline(
        "compact_unrelated_context_does_not_scan_an_empty_child",
        || {
            let mut mine = DotMap::new();
            let theirs = DotMap::singleton(1u8, dense_prefix(1, 1));
            let other_context = dense_prefix(2, u64::MAX).merge(&theirs.support());
            let pure = mine.causal_merge(&DotSet::new(), &theirs, &other_context);
            mine.causal_merge_from(&DotSet::new(), &theirs, &other_context);
            assert_eq!(mine, pure);
            assert_eq!(mine, theirs);
        },
    );
}

#[test]
fn compact_held_max_prefix_context_only_removal_drops_the_key() {
    within_merge_deadline(
        "compact_held_max_prefix_context_only_removal_drops_the_key",
        || {
            let context = dense_prefix(1, u64::MAX);
            // singleton preserves the compact child without enumerating dots.
            let mut mine = DotMap::singleton(1u8, context.clone());
            let pure = mine.causal_merge(&context, &DotMap::new(), &context);
            mine.causal_merge_from(&context, &DotMap::new(), &context);
            assert_eq!(mine, pure);
            assert!(mine.is_bottom());
        },
    );
}

#[test]
fn compact_multi_station_max_clear_uses_wide_estimate() {
    within_merge_deadline("compact_multi_station_max_clear_uses_wide_estimate", || {
        let context = dense_prefix(1, u64::MAX).merge(&dense_prefix(2, u64::MAX));
        let mut mine = DotMap::singleton(1u8, context.clone());
        let pure = mine.causal_merge(&context, &DotMap::new(), &context);
        mine.causal_merge_from(&context, &DotMap::new(), &context);
        assert_eq!(mine, pure);
        assert!(mine.is_bottom());
    });
}

#[test]
fn compact_held_max_prefix_full_state_shrinks_to_shared_prefix() {
    within_merge_deadline(
        "compact_held_max_prefix_full_state_shrinks_to_shared_prefix",
        || {
            let context = dense_prefix(1, u64::MAX);
            let mut mine = DotMap::singleton(1u8, context.clone());
            let theirs = DotMap::singleton(1u8, dense_prefix(1, u64::MAX / 2));
            let pure = mine.causal_merge(&context, &theirs, &context);
            mine.causal_merge_from(&context, &theirs, &context);
            assert_eq!(mine, pure);
            assert_eq!(mine, theirs);
        },
    );
}

#[test]
fn compact_held_max_prefix_point_removal_retains_fast_tail_path() {
    within_merge_deadline(
        "compact_held_max_prefix_point_removal_retains_fast_tail_path",
        || {
            let context = dense_prefix(1, u64::MAX);
            let mut mine = DotMap::singleton(1u8, context.clone());
            let mut removal = DotSet::new();
            let _ = removal.insert(dot(1, u64::MAX));
            // The pure reference would enumerate MAX-1 surviving dots here;
            // compare the exact compact survivor value instead.
            mine.causal_merge_from(&context, &DotMap::new(), &removal);
            assert_eq!(mine.get(&1), Some(&dense_prefix(1, u64::MAX - 1)));
        },
    );
}

#[test]
fn compact_middle_removal_preserves_shared_prefix_and_unseen_tail() {
    within_merge_deadline(
        "compact_middle_removal_preserves_shared_prefix_and_unseen_tail",
        || {
            let context = dense_prefix(1, u64::MAX);
            let mut mine = DotMap::singleton(1u8, context.clone());
            let theirs = DotMap::singleton(1u8, dense_prefix(1, u64::MAX / 2));
            let other_context = dense_prefix(1, u64::MAX - 1);
            let pure = mine.causal_merge(&context, &theirs, &other_context);
            mine.causal_merge_from(&context, &theirs, &other_context);
            assert_eq!(mine, pure);
            let survivor = mine.get(&1).unwrap();
            assert_eq!(survivor.station(1).unwrap().floor(), u64::MAX / 2);
            assert_eq!(survivor.exceptions_len(), 1);
            assert!(survivor.contains(dot(1, u64::MAX)));
        },
    );
}

#[test]
fn sparse_context_removal_at_and_above_row_budget_matches_pure() {
    let mut held = DotSet::new();
    for station in [1, 2, 3, 4, 7] {
        held = held.merge(&dense_prefix(station, 4));
    }
    let mine = DotMap::singleton(1u8, held.clone());
    let mut self_context = held;
    let _ = self_context.insert(dot(5, 1));
    let mut other = dense_prefix(1, 1);
    let _ = other.insert(dot(5, 1));
    let _ = other.insert(dot(6, 1));
    let theirs = DotMap::singleton(1u8, other);

    // Context cardinalities 4, 5 and 6 straddle the five held rows.
    for seen_floor in [2, 3, 4] {
        let mut other_context = dense_prefix(1, seen_floor);
        let _ = other_context.insert(dot(5, 1));
        let _ = other_context.insert(dot(6, 1));
        let pure = mine.causal_merge(&self_context, &theirs, &other_context);
        let mut folded = mine.clone();
        folded.causal_merge_from(&self_context, &theirs, &other_context);
        assert_eq!(folded, pure);
        let survivor = folded.get(&1).unwrap();
        assert!(survivor.contains(dot(1, 1)));
        for counter in 2..=4 {
            assert_eq!(survivor.contains(dot(1, counter)), counter > seen_floor);
        }
        assert!(!survivor.contains(dot(5, 1)));
        assert!(survivor.contains(dot(6, 1)));
        assert_eq!(survivor.station_count(), 6);
        assert_eq!(
            survivor.exceptions_len(),
            usize::try_from(4 - seen_floor).unwrap()
        );
    }
}

fn dot(station: u32, counter: u64) -> Dot {
    Dot::from_parts(station, counter).unwrap()
}

type Map = DotMap<u8, DotFun<u8>>;
type NestedMap = DotMap<u8, Map>;

fn covered() -> impl Strategy<Value = (DotSet, Map)> {
    prop::collection::vec(
        ((0u32..4, 1u64..16), 0u8..16, prop::option::of(any::<u8>())),
        0..48,
    )
    .prop_map(|seed| {
        let mut context = DotSet::new();
        let mut live = BTreeMap::new();
        for ((station, counter), key, value) in seed {
            let dot = dot(station, counter);
            let _ = context.insert(dot);
            if let Some(value) = value {
                let _ = live.entry(dot).or_insert((key, value));
            }
        }
        let mut by_key: BTreeMap<u8, DotFun<u8>> = BTreeMap::new();
        for (dot, (key, value)) in live {
            let _ = by_key.entry(key).or_default().insert(dot, value);
        }
        (context, DotMap::from_disjoint(by_key).unwrap())
    })
}

fn nest(map: Map) -> NestedMap {
    let mut by_outer: BTreeMap<u8, BTreeMap<u8, DotFun<u8>>> = BTreeMap::new();
    for (key, store) in map.entries {
        let _ = by_outer.entry(key / 4).or_default().insert(key % 4, store);
    }
    DotMap::from_disjoint(
        by_outer
            .into_iter()
            .map(|(key, children)| (key, DotMap::from_disjoint(children).unwrap())),
    )
    .unwrap()
}

proptest! {
    #[test]
    fn in_place_matches_pure_on_covered_flat_and_nested_maps(
        (self_context, mine) in covered(),
        (other_context, theirs) in covered(),
    ) {
        let pure = mine.causal_merge(&self_context, &theirs, &other_context);
        let mut folded = mine.clone();
        folded.causal_merge_from(&self_context, &theirs, &other_context);
        prop_assert_eq!(&folded, &pure);
        prop_assert!(folded.entries.values().all(|child| !child.is_bottom()));

        let (mut mine, theirs) = (nest(mine), nest(theirs));
        let pure = mine.causal_merge(&self_context, &theirs, &other_context);
        mine.causal_merge_from(&self_context, &theirs, &other_context);
        prop_assert_eq!(&mine, &pure);
        prop_assert!(mine.entries.values().all(|child| !child.is_bottom()));
    }
}

#[test]
fn nested_context_removals_are_canonical_under_reordered_duplicate_delivery() {
    let old = Dotted::from_store(DotMap::singleton(
        1u8,
        DotMap::singleton(2u8, DotFun::singleton(dot(1, 1), 10u8)),
    ));
    let fresh = Dotted::from_store(DotMap::singleton(
        3u8,
        DotMap::singleton(4u8, DotFun::singleton(dot(2, 1), 20u8)),
    ));
    let removal = Dotted::from_context(old.context().clone());
    for schedule in [[0, 1, 2, 0, 2, 1], [2, 1, 0, 1, 0, 2], [1, 2, 2, 0, 1, 0]] {
        let changes = [&old, &fresh, &removal];
        let mut folded = Dotted::new();
        let mut pure = Dotted::new();
        for index in schedule {
            pure = pure.merge(changes[index]);
            folded.merge_from(changes[index]);
            assert_eq!(folded, pure);
            assert!(folded.store().iter().all(|(_, child)| !child.is_bottom()));
        }
        assert_eq!(folded.store(), fresh.store());
        assert!(folded.store().get(&1).is_none());
    }
}

#[derive(Debug)]
struct Counted {
    value: u64,
    clones: Rc<Cell<usize>>,
}

impl Counted {
    fn new(value: u64, clones: &Rc<Cell<usize>>) -> Self {
        Self {
            value,
            clones: Rc::clone(clones),
        }
    }
}

impl Clone for Counted {
    fn clone(&self) -> Self {
        self.clones.set(self.clones.get() + 1);
        Self::new(self.value, &self.clones)
    }
}

impl PartialEq for Counted {
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value
    }
}

impl Eq for Counted {}

impl PartialOrd for Counted {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Counted {
    fn cmp(&self, other: &Self) -> Ordering {
        self.value.cmp(&other.value)
    }
}

#[test]
fn nested_fold_clones_only_new_surviving_keys_and_payloads() {
    for held in [1u64, 64, 1_024] {
        let retained_keys = Rc::new(Cell::new(0));
        let retained_payloads = Rc::new(Cell::new(0));
        let incoming_outer = Rc::new(Cell::new(0));
        let incoming_inner = Rc::new(Cell::new(0));
        let incoming_payloads = Rc::new(Cell::new(0));
        let mut mine = DotMap::from_disjoint((1..=held).map(|counter| {
            (
                Counted::new(counter, &retained_keys),
                DotMap::singleton(
                    Counted::new(0, &retained_keys),
                    DotFun::singleton(dot(1, counter), Counted::new(counter, &retained_payloads)),
                ),
            )
        }))
        .unwrap();
        let mut self_context = mine.support();
        let _ = self_context.insert(dot(3, 1));
        let theirs = DotMap::from_disjoint(
            [(1, dot(2, 1)), (held + 1, dot(2, 2)), (held + 2, dot(3, 1))]
                .into_iter()
                .map(|(key, dot)| {
                    (
                        Counted::new(key, &incoming_outer),
                        DotMap::singleton(
                            Counted::new(0, &incoming_inner),
                            DotFun::singleton(dot, Counted::new(42, &incoming_payloads)),
                        ),
                    )
                }),
        )
        .unwrap();
        let mut other_context = theirs.support();
        if held > 1 {
            let _ = other_context.insert(dot(1, held));
        }
        // Batch validation clones keys while building the fixtures.
        // Count only the merge below.
        retained_keys.set(0);
        incoming_outer.set(0);
        incoming_inner.set(0);

        mine.causal_merge_from(&self_context, &theirs, &other_context);
        assert_eq!(retained_keys.get(), 0);
        assert_eq!(retained_payloads.get(), 0);
        assert_eq!(incoming_outer.get(), 1);
        assert_eq!(incoming_inner.get(), 1);
        assert_eq!(incoming_payloads.get(), 2);
        assert!(mine.get(&Counted::new(held + 1, &incoming_outer)).is_some());
        assert!(mine.get(&Counted::new(held + 2, &incoming_outer)).is_none());
        if held > 1 {
            assert!(mine.get(&Counted::new(held, &retained_keys)).is_none());
        }

        let context = self_context.merge(&other_context);
        mine.causal_merge_from(&context, &theirs, &other_context);
        assert_eq!(incoming_outer.get(), 1);
        assert_eq!(incoming_inner.get(), 1);
        assert_eq!(incoming_payloads.get(), 2);
        mine.causal_merge_from(&context, &DotMap::new(), &context);
        mine.causal_merge_from(&context, &theirs, &other_context);
        assert!(mine.is_bottom());
        assert_eq!(retained_keys.get(), 0);
        assert_eq!(retained_payloads.get(), 0);
        assert_eq!(incoming_outer.get(), 1);
        assert_eq!(incoming_inner.get(), 1);
        assert_eq!(incoming_payloads.get(), 2);
    }
}
