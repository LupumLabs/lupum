//! Tests for `ObservedSet::receive_delta` and `ObservedMap::receive_delta`.

use std::collections::{BTreeMap, BTreeSet};

use proptest::prelude::*;
use rhapsody::collections::{
    Change, CollectionError, CollectionLimits, Entry, MapDelta, MapEdit, MapKeyChange, MapKeyDelta,
    ObservedMap, ObservedSet, Read, Resource, SetDelta, SetEdit,
};
use rhapsody::domain::{self, Dot, DotRuns, Told};
use rhapsody::{Scope, Writer};

const SCOPE: Scope = Scope {
    object: 901,
    domain: 7,
    generation: 0,
};

fn set_state(set: &ObservedSet<Vec<u8>>) -> BTreeSet<Vec<u8>> {
    set.iter().cloned().collect()
}

fn map_versions_state(
    map: &ObservedMap<Vec<u8>, Vec<u8>>,
) -> BTreeMap<Vec<u8>, Vec<(Dot, Vec<u8>)>> {
    map.keys()
        .map(|k| {
            let versions: Vec<(Dot, Vec<u8>)> = map
                .versions(k.as_slice())
                .map(|(dot, v)| (dot, v.clone()))
                .collect();
            (k.clone(), versions)
        })
        .collect()
}

#[test]
fn set_receive_delta_membership_transitions_and_concurrent_additions() {
    let limits = CollectionLimits::default();
    let mut a = ObservedSet::<Vec<u8>>::new(SCOPE, Writer::assume_exclusive(1), limits);
    let mut b = ObservedSet::<Vec<u8>>::new(SCOPE, Writer::assume_exclusive(2), limits);

    // Concurrent insert of "k": B already holds "k", so receiving A's addition does not flip membership.
    let a_ins = a.insert(b"k".to_vec()).unwrap();
    let _b_ins = b.insert(b"k".to_vec()).unwrap();
    let delta = b.receive_delta(a_ins.change()).unwrap();
    assert!(delta.is_empty());
    assert!(b.contains(b"k".as_slice()));

    // A removes only A's addition; B's addition survives, so membership still does not flip.
    let a_rem = a.remove(b"k".as_slice()).unwrap();
    let delta = b.receive_delta(a_rem.change()).unwrap();
    assert!(delta.is_empty());
    assert!(b.contains(b"k".as_slice()));

    // A catches up with B, then removes B's surviving addition -> B observes removal.
    let b_for_a = b.changes_since(&a.claim()).unwrap();
    a.receive(&b_for_a).unwrap();
    let a_rem_all = a.remove(b"k".as_slice()).unwrap();
    let delta = b.receive_delta(a_rem_all.change()).unwrap();
    assert_eq!(
        delta,
        SetDelta {
            added: vec![],
            removed: vec![b"k".to_vec()],
        }
    );
    assert!(!b.contains(b"k".as_slice()));

    // Duplicate delivery produces an empty delta.
    assert!(b.receive_delta(a_rem_all.change()).unwrap().is_empty());

    // Batch adding unsorted keys emits strictly ascending keys.
    let batch = a
        .apply_batch(vec![
            SetEdit::Insert(b"zeta".to_vec()),
            SetEdit::Insert(b"alpha".to_vec()),
            SetEdit::Insert(b"mid".to_vec()),
        ])
        .unwrap();
    let delta = b.receive_delta(batch.change()).unwrap();
    assert_eq!(
        delta,
        SetDelta {
            added: vec![b"alpha".to_vec(), b"mid".to_vec(), b"zeta".to_vec()],
            removed: vec![],
        }
    );
}

#[test]
fn map_receive_delta_one_concurrent_resolve_and_remove() {
    let limits = CollectionLimits::default();
    let mut a = ObservedMap::<Vec<u8>, Vec<u8>>::new(SCOPE, Writer::assume_exclusive(1), limits);
    let mut b = ObservedMap::<Vec<u8>, Vec<u8>>::new(SCOPE, Writer::assume_exclusive(2), limits);

    // Concurrent puts on "k" -> B transitions from One to Concurrent(2).
    let a_put = a.put(b"k".to_vec(), b"a1".to_vec()).unwrap();
    let _b_put = b.put(b"k".to_vec(), b"b1".to_vec()).unwrap();
    let delta = b.receive_delta(a_put.change()).unwrap();
    assert_eq!(
        delta,
        MapDelta {
            changes: vec![MapKeyDelta {
                key: b"k".to_vec(),
                change: MapKeyChange::Concurrent { versions: 2 },
            }],
        }
    );

    // A catches up and resolves concurrency with a single winning put -> B transitions to One.
    let b_for_a = b.changes_since(&a.claim()).unwrap();
    a.receive(&b_for_a).unwrap();
    let resolve = a.put(b"k".to_vec(), b"winner".to_vec()).unwrap();
    let expected_dot = resolve.events()[0].unwrap().last();
    let delta = b.receive_delta(resolve.change()).unwrap();
    assert_eq!(
        delta,
        MapDelta {
            changes: vec![MapKeyDelta {
                key: b"k".to_vec(),
                change: MapKeyChange::One {
                    dot: expected_dot,
                    value: b"winner".to_vec(),
                },
            }],
        }
    );

    // Remove -> B transitions to Removed.
    let rem = a.remove(b"k".as_slice()).unwrap();
    let delta = b.receive_delta(rem.change()).unwrap();
    assert_eq!(
        delta,
        MapDelta {
            changes: vec![MapKeyDelta {
                key: b"k".to_vec(),
                change: MapKeyChange::Removed,
            }],
        }
    );

    // Duplicate delivery -> empty delta.
    assert!(b.receive_delta(rem.change()).unwrap().is_empty());
}

#[test]
fn receive_delta_refusals_leave_collections_unchanged() {
    let other_scope = Scope {
        object: 999,
        domain: 7,
        generation: 0,
    };
    let mut tight = CollectionLimits::default();
    tight.max_keys = 1;

    let mut set_a = ObservedSet::<Vec<u8>>::new(
        SCOPE,
        Writer::assume_exclusive(1),
        CollectionLimits::default(),
    );
    let mut set_b = ObservedSet::<Vec<u8>>::new(SCOPE, Writer::assume_exclusive(2), tight);
    let mut set_other =
        ObservedSet::<Vec<u8>>::new(other_scope, Writer::assume_exclusive(3), tight);

    let wrong = set_other.insert(b"x".to_vec()).unwrap();
    assert!(matches!(
        set_b.receive_delta(wrong.change()),
        Err(CollectionError::ScopeMismatch { .. })
    ));

    let two_keys = set_a
        .apply_batch(vec![
            SetEdit::Insert(b"a".to_vec()),
            SetEdit::Insert(b"b".to_vec()),
        ])
        .unwrap();
    assert!(matches!(
        set_b.receive_delta(two_keys.change()),
        Err(CollectionError::LimitExceeded { .. })
    ));
    assert!(set_b.is_empty());

    let mut map_a = ObservedMap::<Vec<u8>, Vec<u8>>::new(
        SCOPE,
        Writer::assume_exclusive(1),
        CollectionLimits::default(),
    );
    let mut map_b = ObservedMap::<Vec<u8>, Vec<u8>>::new(SCOPE, Writer::assume_exclusive(2), tight);
    let two_entries = map_a
        .apply_batch(vec![
            MapEdit::Put(b"a".to_vec(), b"1".to_vec()),
            MapEdit::Put(b"b".to_vec(), b"2".to_vec()),
        ])
        .unwrap();
    assert!(matches!(
        map_b.receive_delta(two_entries.change()),
        Err(CollectionError::LimitExceeded { .. })
    ));
    assert!(map_b.is_empty());
}

#[test]
fn receive_delta_conflict_and_writer_behind_leave_collections_unchanged() {
    let limits = CollectionLimits::default();

    // ObservedSet: Conflict and WriterBehind refusals leave state and claim unchanged.
    let mut set = ObservedSet::<Vec<u8>>::new(SCOPE, Writer::assume_exclusive(1), limits);
    let first = set.insert(b"alpha".to_vec()).unwrap();
    let dot1 = first.events()[0].unwrap().first();
    let set_state_before = set_state(&set);
    let set_claim_before = set.claim();

    let conflict_records = domain::Change::from_parts(
        DotRuns::from_iter([dot1]),
        BTreeMap::from([(dot1, Told::Live(b"beta".to_vec()))]),
    )
    .unwrap();
    let conflict_change = Change::new(SCOPE, conflict_records);
    assert_eq!(
        set.receive_delta(&conflict_change),
        Err(CollectionError::Conflict { dot: dot1 })
    );
    assert_eq!(set_state(&set), set_state_before);
    assert_eq!(set.claim(), set_claim_before);

    let future_dot = Dot::from_parts(1, 5).unwrap();
    let behind_records = domain::Change::from_parts(
        DotRuns::from_iter([future_dot]),
        BTreeMap::from([(future_dot, Told::Live(b"gamma".to_vec()))]),
    )
    .unwrap();
    let behind_change = Change::new(SCOPE, behind_records);
    assert_eq!(
        set.receive_delta(&behind_change),
        Err(CollectionError::WriterBehind {
            station: 1,
            held: 1,
            incoming: 5,
        })
    );
    assert_eq!(set_state(&set), set_state_before);
    assert_eq!(set.claim(), set_claim_before);

    // ObservedMap: Conflict and WriterBehind refusals leave state and claim unchanged.
    let mut map = ObservedMap::<Vec<u8>, Vec<u8>>::new(SCOPE, Writer::assume_exclusive(1), limits);
    let put = map.put(b"k".to_vec(), b"v1".to_vec()).unwrap();
    let map_dot = put.events()[0].unwrap().first();
    let map_state_before = map_versions_state(&map);
    let map_claim_before = map.claim();

    let map_conflict_records = domain::Change::from_parts(
        DotRuns::from_iter([map_dot]),
        BTreeMap::from([(
            map_dot,
            Told::Live(Entry {
                key: b"k".to_vec(),
                value: b"evil".to_vec(),
            }),
        )]),
    )
    .unwrap();
    let map_conflict = Change::new(SCOPE, map_conflict_records);
    assert_eq!(
        map.receive_delta(&map_conflict),
        Err(CollectionError::Conflict { dot: map_dot })
    );
    assert_eq!(map_versions_state(&map), map_state_before);
    assert_eq!(map.claim(), map_claim_before);

    let map_behind_records = domain::Change::from_parts(
        DotRuns::from_iter([future_dot]),
        BTreeMap::from([(
            future_dot,
            Told::Live(Entry {
                key: b"k2".to_vec(),
                value: b"v2".to_vec(),
            }),
        )]),
    )
    .unwrap();
    let map_behind = Change::new(SCOPE, map_behind_records);
    assert_eq!(
        map.receive_delta(&map_behind),
        Err(CollectionError::WriterBehind {
            station: 1,
            held: 1,
            incoming: 5,
        })
    );
    assert_eq!(map_versions_state(&map), map_state_before);
    assert_eq!(map.claim(), map_claim_before);
}

#[test]
fn map_receive_delta_multi_version_transitions_two_to_three_and_back() {
    let limits = CollectionLimits::default();
    let mut m1 = ObservedMap::<Vec<u8>, Vec<u8>>::new(SCOPE, Writer::assume_exclusive(1), limits);
    let mut m2 = ObservedMap::<Vec<u8>, Vec<u8>>::new(SCOPE, Writer::assume_exclusive(2), limits);
    let mut m3 = ObservedMap::<Vec<u8>, Vec<u8>>::new(SCOPE, Writer::assume_exclusive(3), limits);

    let p1 = m1.put(b"k".to_vec(), b"v1".to_vec()).unwrap();
    let dot1 = p1.events()[0].unwrap().first();
    let p2 = m2.put(b"k".to_vec(), b"v2".to_vec()).unwrap();
    let p3 = m3.put(b"k".to_vec(), b"v3".to_vec()).unwrap();

    // 1 -> 2 concurrent versions.
    assert_eq!(
        m1.receive_delta(p2.change()).unwrap(),
        MapDelta {
            changes: vec![MapKeyDelta {
                key: b"k".to_vec(),
                change: MapKeyChange::Concurrent { versions: 2 },
            }],
        }
    );

    // 2 -> 3 concurrent versions.
    assert_eq!(
        m1.receive_delta(p3.change()).unwrap(),
        MapDelta {
            changes: vec![MapKeyDelta {
                key: b"k".to_vec(),
                change: MapKeyChange::Concurrent { versions: 3 },
            }],
        }
    );

    // 3 -> 2 concurrent versions when peer 2 removes only its own version.
    let r2 = m2.remove(b"k".as_slice()).unwrap();
    assert_eq!(
        m1.receive_delta(r2.change()).unwrap(),
        MapDelta {
            changes: vec![MapKeyDelta {
                key: b"k".to_vec(),
                change: MapKeyChange::Concurrent { versions: 2 },
            }],
        }
    );

    // 2 -> 1 version when peer 3 removes only its own version.
    let r3 = m3.remove(b"k".as_slice()).unwrap();
    assert_eq!(
        m1.receive_delta(r3.change()).unwrap(),
        MapDelta {
            changes: vec![MapKeyDelta {
                key: b"k".to_vec(),
                change: MapKeyChange::One {
                    dot: dot1,
                    value: b"v1".to_vec(),
                },
            }],
        }
    );

    // 1 -> Removed once peer 2 catches up and removes peer 1's surviving version.
    m2.receive(&m1.changes_since(&m2.claim()).unwrap()).unwrap();
    let r_all = m2.remove(b"k".as_slice()).unwrap();
    assert_eq!(
        m1.receive_delta(r_all.change()).unwrap(),
        MapDelta {
            changes: vec![MapKeyDelta {
                key: b"k".to_vec(),
                change: MapKeyChange::Removed,
            }],
        }
    );
    assert!(m1.is_empty());
}

#[test]
fn receive_delta_duplicate_and_non_flipping_set_delta_avoid_extra_allocations() {
    let limits = CollectionLimits::default();

    // Duplicate delivery on ObservedSet and ObservedMap allocates zero bytes.
    let mut set_a = ObservedSet::<Vec<u8>>::new(SCOPE, Writer::assume_exclusive(1), limits);
    let mut set_b = ObservedSet::<Vec<u8>>::new(SCOPE, Writer::assume_exclusive(2), limits);
    let ins = set_a.insert(b"alpha".to_vec()).unwrap();
    assert_eq!(
        set_b.receive_delta(ins.change()).unwrap().added,
        vec![b"alpha".to_vec()]
    );
    let dup_set = allocation_counter::measure(|| {
        let delta = set_b.receive_delta(ins.change()).unwrap();
        assert!(delta.is_empty());
    });
    assert_eq!(
        dup_set.count_total, 0,
        "duplicate set delta should not allocate"
    );

    let mut map_a =
        ObservedMap::<Vec<u8>, Vec<u8>>::new(SCOPE, Writer::assume_exclusive(1), limits);
    let mut map_b =
        ObservedMap::<Vec<u8>, Vec<u8>>::new(SCOPE, Writer::assume_exclusive(2), limits);
    let put = map_a.put(b"alpha".to_vec(), b"one".to_vec()).unwrap();
    assert_eq!(map_b.receive_delta(put.change()).unwrap().changes.len(), 1);
    let dup_map = allocation_counter::measure(|| {
        let delta = map_b.receive_delta(put.change()).unwrap();
        assert!(delta.is_empty());
    });
    assert_eq!(
        dup_map.count_total, 0,
        "duplicate map delta should not allocate"
    );

    // Non-flipping set receive_delta (concurrent add + partial removal) has zero delta overhead
    // relative to plain receive: keys that stay present are never cloned into delta buffers.
    let mut peer = ObservedSet::<Vec<u8>>::new(SCOPE, Writer::assume_exclusive(1), limits);
    let mut plain = ObservedSet::<Vec<u8>>::new(SCOPE, Writer::assume_exclusive(2), limits);
    let mut delta_recv = ObservedSet::<Vec<u8>>::new(SCOPE, Writer::assume_exclusive(2), limits);
    let local_key = vec![b'k'; 256];
    plain.insert(local_key.clone()).unwrap();
    delta_recv.insert(local_key.clone()).unwrap();

    let concurrent_add = peer.insert(local_key.clone()).unwrap();
    let plain_add = allocation_counter::measure(|| {
        assert!(plain.receive(concurrent_add.change()).unwrap());
    });
    let delta_add = allocation_counter::measure(|| {
        assert!(
            delta_recv
                .receive_delta(concurrent_add.change())
                .unwrap()
                .is_empty()
        );
    });
    assert_eq!(
        delta_add.count_total, plain_add.count_total,
        "non-flipping concurrent add should add zero allocations over receive"
    );

    let partial_rem = peer.remove(local_key.as_slice()).unwrap();
    let plain_rem = allocation_counter::measure(|| {
        assert!(plain.receive(partial_rem.change()).unwrap());
    });
    let delta_rem = allocation_counter::measure(|| {
        assert!(
            delta_recv
                .receive_delta(partial_rem.change())
                .unwrap()
                .is_empty()
        );
    });
    assert_eq!(
        delta_rem.count_total, plain_rem.count_total,
        "non-flipping partial remove should add zero allocations over receive"
    );
}

#[test]
fn admit_past_max_versions_single_key_uses_zero_alloc_counts_after_and_exact_limits() {
    // Default max_versions is 1_024 while max_keys and max_live are 16_384.
    // Populate 1_025 distinct single-version keys so live > max_versions on every edit/receive.
    let limits = CollectionLimits::default();
    assert_eq!(limits.max_versions, 1_024);

    let make_key = |i: u32| i.to_be_bytes().to_vec();
    let measure_single_key_ops = |count: u32| {
        let mut a =
            ObservedMap::<Vec<u8>, Vec<u8>>::new(SCOPE, Writer::assume_exclusive(1), limits);
        let mut b =
            ObservedMap::<Vec<u8>, Vec<u8>>::new(SCOPE, Writer::assume_exclusive(2), limits);
        let batch: Vec<_> = (0..count)
            .map(|i| MapEdit::Put(make_key(i), b"v".to_vec()))
            .collect();
        let init = a.apply_batch(batch).unwrap();
        b.receive(init.change()).unwrap();
        assert_eq!(b.len(), count as usize);

        // Single-key replacement on key 0 and duplicate receive_delta at `count` live keys.
        let update = a.put(make_key(0), b"v2".to_vec()).unwrap();
        let recv_usage = allocation_counter::measure(|| {
            let delta = b.receive_delta(update.change()).unwrap();
            assert_eq!(delta.changes.len(), 1);
        });
        let dup_usage = allocation_counter::measure(|| {
            assert!(b.receive_delta(update.change()).unwrap().is_empty());
        });
        assert_eq!(dup_usage.count_total, 0);
        recv_usage.count_total
    };

    let allocs_small = measure_single_key_ops(64);
    let allocs_over_max_versions = measure_single_key_ops(1_025);
    assert_eq!(
        allocs_over_max_versions, allocs_small,
        "1-key receive past max_versions (1025 keys) must not add counts_after/counts_with allocations"
    );

    // Exact boundary enforcement on max_keys and max_versions via receive_delta.
    let tight = CollectionLimits::default()
        .with_max_keys(2)
        .with_max_versions(2)
        .with_max_live(4);
    let mut writer1 =
        ObservedMap::<Vec<u8>, Vec<u8>>::new(SCOPE, Writer::assume_exclusive(1), limits);
    let mut writer2 =
        ObservedMap::<Vec<u8>, Vec<u8>>::new(SCOPE, Writer::assume_exclusive(2), limits);
    let mut writer3 =
        ObservedMap::<Vec<u8>, Vec<u8>>::new(SCOPE, Writer::assume_exclusive(3), limits);
    let mut bounded =
        ObservedMap::<Vec<u8>, Vec<u8>>::new(SCOPE, Writer::assume_exclusive(4), tight);

    // Key count: 2 succeeds (at limit), 3 refuses with Keys limit=2 required=3.
    let k1 = writer1.put(b"k1".to_vec(), b"a".to_vec()).unwrap();
    let k2 = writer1.put(b"k2".to_vec(), b"b".to_vec()).unwrap();
    let k3 = writer1.put(b"k3".to_vec(), b"c".to_vec()).unwrap();
    assert_eq!(bounded.receive_delta(k1.change()).unwrap().changes.len(), 1);
    assert_eq!(bounded.receive_delta(k2.change()).unwrap().changes.len(), 1);
    let state_at_key_limit = map_versions_state(&bounded);
    assert_eq!(
        bounded.receive_delta(k3.change()),
        Err(CollectionError::LimitExceeded {
            resource: Resource::Keys,
            limit: 2,
            required: 3,
        })
    );
    assert_eq!(map_versions_state(&bounded), state_at_key_limit);

    // Version count on k1: 2 succeeds (at limit), 3 refuses with Versions limit=2 required=3.
    let v2 = writer2.put(b"k1".to_vec(), b"a2".to_vec()).unwrap();
    let v3 = writer3.put(b"k1".to_vec(), b"a3".to_vec()).unwrap();
    assert_eq!(
        bounded.receive_delta(v2.change()).unwrap().changes[0].change,
        MapKeyChange::Concurrent { versions: 2 }
    );
    let state_at_ver_limit = map_versions_state(&bounded);
    assert_eq!(
        bounded.receive_delta(v3.change()),
        Err(CollectionError::LimitExceeded {
            resource: Resource::Versions,
            limit: 2,
            required: 3,
        })
    );
    assert_eq!(map_versions_state(&bounded), state_at_ver_limit);
}

#[derive(Clone, Debug)]
enum Step {
    SetInsert {
        peer: usize,
        key: u8,
    },
    SetRemove {
        peer: usize,
        key: u8,
    },
    MapPut {
        peer: usize,
        key: u8,
        val: u8,
    },
    MapRemove {
        peer: usize,
        key: u8,
    },
    Sync {
        from: usize,
        to: usize,
        via_claim: bool,
    },
}

fn arb_step() -> impl Strategy<Value = Step> {
    prop_oneof![
        2 => (0usize..3, 0u8..8).prop_map(|(peer, key)| Step::SetInsert { peer, key }),
        2 => (0usize..3, 0u8..8).prop_map(|(peer, key)| Step::SetRemove { peer, key }),
        2 => (0usize..3, 0u8..8, 0u8..6).prop_map(|(peer, key, val)| Step::MapPut { peer, key, val }),
        2 => (0usize..3, 0u8..8).prop_map(|(peer, key)| Step::MapRemove { peer, key }),
        3 => (0usize..3, 0usize..3, any::<bool>())
            .prop_filter("distinct peers", |(from, to, _)| from != to)
            .prop_map(|(from, to, via_claim)| Step::Sync { from, to, via_claim }),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    #[test]
    fn receive_delta_matches_exact_before_after_diff(steps in prop::collection::vec(arb_step(), 1..48)) {
        let limits = CollectionLimits::default();
        let mut sets = [
            ObservedSet::<Vec<u8>>::new(SCOPE, Writer::assume_exclusive(1), limits),
            ObservedSet::<Vec<u8>>::new(SCOPE, Writer::assume_exclusive(2), limits),
            ObservedSet::<Vec<u8>>::new(SCOPE, Writer::assume_exclusive(3), limits),
        ];
        let mut maps = [
            ObservedMap::<Vec<u8>, Vec<u8>>::new(SCOPE, Writer::assume_exclusive(1), limits),
            ObservedMap::<Vec<u8>, Vec<u8>>::new(SCOPE, Writer::assume_exclusive(2), limits),
            ObservedMap::<Vec<u8>, Vec<u8>>::new(SCOPE, Writer::assume_exclusive(3), limits),
        ];
        let mut last_set_changes = [None, None, None];
        let mut last_map_changes = [None, None, None];

        for step in steps {
            match step {
                Step::SetInsert { peer, key } => {
                    let applied = sets[peer].insert(vec![key]).unwrap();
                    last_set_changes[peer] = Some(applied.change().clone());
                }
                Step::SetRemove { peer, key } => {
                    let applied = sets[peer].remove([key].as_slice()).unwrap();
                    last_set_changes[peer] = Some(applied.change().clone());
                }
                Step::MapPut { peer, key, val } => {
                    let applied = maps[peer].put(vec![key], vec![val]).unwrap();
                    last_map_changes[peer] = Some(applied.change().clone());
                }
                Step::MapRemove { peer, key } => {
                    let applied = maps[peer].remove([key].as_slice()).unwrap();
                    last_map_changes[peer] = Some(applied.change().clone());
                }
                Step::Sync { from, to, via_claim } => {
                    let set_change = if via_claim || last_set_changes[from].is_none() {
                        sets[from].changes_since(&sets[to].claim()).unwrap()
                    } else {
                        last_set_changes[from].clone().unwrap()
                    };
                    let before_set = set_state(&sets[to]);
                    let set_delta = sets[to].receive_delta(&set_change).unwrap();
                    let after_set = set_state(&sets[to]);

                    let expected_added: Vec<Vec<u8>> =
                        after_set.difference(&before_set).cloned().collect();
                    let expected_removed: Vec<Vec<u8>> =
                        before_set.difference(&after_set).cloned().collect();
                    prop_assert_eq!(set_delta.added, expected_added);
                    prop_assert_eq!(set_delta.removed, expected_removed);

                    let map_change = if via_claim || last_map_changes[from].is_none() {
                        maps[from].changes_since(&maps[to].claim()).unwrap()
                    } else {
                        last_map_changes[from].clone().unwrap()
                    };
                    let before_map = map_versions_state(&maps[to]);
                    let map_delta = maps[to].receive_delta(&map_change).unwrap();
                    let after_map = map_versions_state(&maps[to]);

                    let all_keys: BTreeSet<Vec<u8>> = before_map
                        .keys()
                        .chain(after_map.keys())
                        .cloned()
                        .collect();
                    let mut expected_changes = Vec::new();
                    for key in all_keys {
                        if before_map.get(&key) != after_map.get(&key) {
                            let change = match maps[to].get(key.as_slice()) {
                                Read::Empty => MapKeyChange::Removed,
                                Read::One { dot, value } => MapKeyChange::One {
                                    dot,
                                    value: value.clone(),
                                },
                                Read::Concurrent { versions } => {
                                    MapKeyChange::Concurrent { versions }
                                }
                            };
                            expected_changes.push(MapKeyDelta { key, change });
                        }
                    }
                    prop_assert_eq!(map_delta.changes, expected_changes);
                }
            }
        }
    }
}
