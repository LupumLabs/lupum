use minerva::metis::{Dot, DotFun, DotSet, DotStore};

fn dot(station: u32, counter: u64) -> Dot {
    Dot::from_parts(station, counter).expect("positive test counter")
}

fn store(bindings: &[(u32, u64, u8)]) -> DotFun<u8> {
    let mut store = DotFun::new();
    for &(station, counter, value) in bindings {
        assert!(store.insert(dot(station, counter), value));
    }
    store
}

// The exact prior public body, used only as a bounded equivalence control.
fn prior_observed(store: &DotFun<u8>) -> DotSet {
    let mut set = DotSet::new();
    for dot in store.dots() {
        let _ = set.insert(dot);
    }
    set
}

fn check(bindings: &[(u32, u64, u8)]) -> (DotFun<u8>, DotSet) {
    let held = store(bindings);
    let before = held.clone();
    let observed = held.observed();
    assert_eq!(observed, prior_observed(&held));
    assert_eq!(held, before);
    for &(station, counter, value) in bindings {
        assert!(observed.contains(dot(station, counter)));
        assert_eq!(held.get(dot(station, counter)), Some(&value));
    }
    assert_eq!(observed.dots().count(), bindings.len());
    (held, observed)
}

#[test]
fn empty_support_retains_empty_payload_store() {
    let (held, observed) = check(&[]);
    assert!(held.is_empty());
    assert_eq!(observed.station_count(), 0);
}

#[test]
fn concurrent_keys_survive_equal_payloads() {
    let (_, observed) = check(&[(3, 1, 7), (1, 2, 7), (1, 1, 7), (3, 2, 7)]);
    assert_eq!(observed.station_count(), 2);
    assert_eq!(observed.exceptions_len(), 0);
}

#[test]
fn sparse_and_max_counter_support_is_exact() {
    let held = store(&[(2, 7, 9), (2, u64::MAX, 8), (4, 40, 6)]);
    let before = held.clone();
    let observed = held.observed();
    assert_eq!(observed, prior_observed(&held));
    assert_eq!(held, before);
    assert_eq!(observed.exceptions_len(), 3);
    assert!(observed.contains(dot(2, u64::MAX)));
    assert!(!observed.contains(dot(2, 6)));
    assert!(!observed.contains(dot(4, 39)));
}

#[test]
fn inserted_gap_closes_to_the_same_canonical_prefix() {
    let (_, observed) = check(&[(2, 3, 4), (2, 1, 5), (2, 2, 6)]);
    assert_eq!(observed.exceptions_len(), 0);
    assert!(!observed.contains(dot(2, 4)));
}

#[test]
fn observed_support_is_payload_independent() {
    let left = store(&[(1, 1, 5), (1, 3, 7), (2, 8, 9)]);
    let right = store(&[(1, 1, 55), (1, 3, 77), (2, 8, 99)]);
    assert_ne!(left, right);
    assert_eq!(left.observed(), right.observed());
    assert_eq!(left.get(dot(1, 3)), Some(&7));
    assert_eq!(right.get(dot(1, 3)), Some(&77));
}

#[test]
fn tombstones_are_excluded_and_whole_context_fault_is_distinguished() {
    let held = store(&[(1, 2, 1), (3, 7, 2)]);
    let mut context = prior_observed(&held);
    let _ = context.insert(dot(1, 1));
    let _ = context.insert(dot(2, 9));
    let observed = held.observed();
    assert_ne!(observed, context);
    assert!(!observed.contains(dot(1, 1)));
    assert!(!observed.contains(dot(2, 9)));
}

#[test]
fn omitted_key_fault_is_distinguished() {
    let held = store(&[(1, 1, 10), (1, 3, 30)]);
    let mut omitted = DotSet::new();
    let _ = omitted.insert(dot(1, 1));
    assert_ne!(held.observed(), omitted);
    assert!(!omitted.contains(dot(1, 3)));
}
