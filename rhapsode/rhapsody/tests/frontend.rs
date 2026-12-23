//! Public frontend behavior, refusal boundaries, and independent finite-reference schedules.

use std::collections::{BTreeMap, BTreeSet};

use minerva::metis::{Dot, DotFun, DotMap, DotSet, DotStore};
use proptest::prelude::*;
use rhapsody::{
    Error, Identity, Limits, MultiValueRegister, ObservedSet, RegisterChange, RegisterClaim,
    RegisterEdit, RegisterRead, RegisterSnapshot, Resource, SetChange, SetClaim, SetEdit,
    SetSnapshot, SyncLimits, SyncMode, Writer,
};

const ID: Identity = Identity::new(17, 23, 4);

fn register(station: u32) -> MultiValueRegister<u8> {
    MultiValueRegister::new(ID, Writer::assume_exclusive(station), Limits::default())
}

fn set(station: u32) -> ObservedSet<u8> {
    ObservedSet::new(ID, Writer::assume_exclusive(station), Limits::default())
}

// Canonical have-set v1 fixture: one station prefix and no exception runs.
// The public decoder materializes this in constant space even near u64::MAX.
fn dense_prefix(station: u32, floor: u64) -> DotSet {
    let mut bytes = vec![1];
    bytes.extend_from_slice(&1u32.to_be_bytes());
    bytes.extend_from_slice(&station.to_be_bytes());
    bytes.extend_from_slice(&floor.to_be_bytes());
    bytes.extend_from_slice(&0u32.to_be_bytes());
    DotSet::from_bytes(&bytes).unwrap()
}

fn within_frontend_deadline(name: &str, run: impl FnOnce()) {
    use std::process::{Command, Stdio};
    use std::time::{Duration, Instant};

    const CASE: &str = "RHAPSODY_COMPACT_MERGE_CASE";
    if std::env::var(CASE).is_ok_and(|child| child == name) {
        run();
        println!("RHAPSODY_COMPACT_MERGE_CASE_DONE:{name}");
        return;
    }
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", name, "--nocapture"])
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
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr),
            );
            assert!(
                String::from_utf8_lossy(&output.stdout)
                    .contains(&format!("RHAPSODY_COMPACT_MERGE_CASE_DONE:{name}")),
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

#[test]
fn compact_huge_unrelated_history_preserves_public_set_sync_and_removal() {
    within_frontend_deadline(
        "compact_huge_unrelated_history_preserves_public_set_sync_and_removal",
        || {
            let store = DotMap::singleton(7u8, dense_prefix(1, 1));
            let context = dense_prefix(2, u64::MAX).merge(&dense_prefix(1, 1));
            let snapshot =
                SetSnapshot::try_from_parts(ID, store, context, Limits::default()).unwrap();
            let mut sender =
                ObservedSet::resume(snapshot, Writer::assume_exclusive(1), Limits::default())
                    .unwrap();
            let mut receiver = set(3);
            let full = sender
                .changes_since(&receiver.claim(), SyncLimits::new(0, Limits::default()))
                .unwrap();
            assert_eq!(full.mode(), SyncMode::FullState);
            receiver.receive(full.change()).unwrap();
            assert!(receiver.contains(&7));

            let removed = sender.remove(&7).unwrap();
            assert_eq!(removed.events()[0].dot(), Dot::from_parts(1, 2).unwrap());
            receiver.receive(removed.change()).unwrap();
            receiver.receive(full.change()).unwrap();
            assert!(!receiver.contains(&7));

            let inserted = sender.insert(8).unwrap();
            assert_eq!(inserted.events()[0].dot(), Dot::from_parts(1, 3).unwrap());
            let current = sender
                .changes_since(&receiver.claim(), SyncLimits::new(0, Limits::default()))
                .unwrap();
            assert_eq!(current.mode(), SyncMode::FullState);
            receiver.receive(current.change()).unwrap();
            assert!(receiver.contains(&8));
            assert!(!receiver.contains(&7));
            assert_eq!(receiver.kernel(), sender.kernel());
        },
    );
}

fn sparse_register_snapshot(gap: u64, high: u64) -> RegisterSnapshot<u8> {
    let removed = Dot::from_parts(2, gap).unwrap();
    let held = Dot::from_parts(2, high).unwrap();
    let concurrent = Dot::from_parts(3, 7).unwrap();
    let mut context = DotSet::new();
    for dot in [removed, held, concurrent] {
        let _ = context.insert(dot);
    }
    let mut store = DotFun::new();
    let _ = store.insert(held, 21);
    let _ = store.insert(concurrent, 31);
    RegisterSnapshot::try_from_parts(ID, store, context, Limits::default()).unwrap()
}

fn sparse_set_snapshot(gap: u64, high: u64) -> SetSnapshot<u8> {
    let removed = Dot::from_parts(2, gap).unwrap();
    let held = Dot::from_parts(2, high).unwrap();
    let concurrent = Dot::from_parts(3, 7).unwrap();
    let other_key = Dot::from_parts(4, 11).unwrap();
    let mut context = DotSet::new();
    for dot in [removed, held, concurrent, other_key] {
        let _ = context.insert(dot);
    }
    let mut key_seven = DotSet::new();
    let _ = key_seven.insert(held);
    let _ = key_seven.insert(concurrent);
    let mut key_eight = DotSet::new();
    let _ = key_eight.insert(other_key);
    let mut store = DotMap::new();
    let _ = store.insert(7, key_seven);
    let _ = store.insert(8, key_eight);
    SetSnapshot::try_from_parts(ID, store, context, Limits::default()).unwrap()
}

#[test]
fn concurrent_register_versions_are_visible_and_observed_resolution_is_exact() {
    let mut alice = register(1);
    let mut bob = register(2);
    let a = alice.assign(10).unwrap();
    let b = bob.assign(20).unwrap();
    alice.receive(b.change()).unwrap();
    bob.receive(a.change()).unwrap();
    assert_eq!(alice.read(), RegisterRead::Concurrent { versions: 2 });
    assert_eq!(
        alice
            .versions()
            .map(|(_, value)| *value)
            .collect::<BTreeSet<_>>(),
        BTreeSet::from([10, 20])
    );

    let resolved = alice.assign(30).unwrap();
    assert_eq!(resolved.events()[0].dot().counter(), 2);
    bob.receive(resolved.change()).unwrap();
    assert_eq!(alice.kernel(), bob.kernel());
    assert!(matches!(bob.read(), RegisterRead::One { value: &30, .. }));

    // An old state cannot resurrect the observed versions after resolution.
    bob.receive(a.change()).unwrap();
    bob.receive(b.change()).unwrap();
    assert_eq!(alice.kernel(), bob.kernel());
}

#[test]
fn equal_valued_concurrent_bindings_still_surface_concurrency() {
    let mut alice = register(1);
    let mut bob = register(2);
    let a = alice.assign(10).unwrap();
    let b = bob.assign(10).unwrap();
    alice.receive(b.change()).unwrap();
    bob.receive(a.change()).unwrap();
    assert_eq!(alice.read(), RegisterRead::Concurrent { versions: 2 });
    assert_eq!(alice.versions().count(), 2);
}

#[test]
fn observed_removal_preserves_unseen_concurrent_addition_and_cannot_resurrect() {
    let mut alice = set(1);
    let mut bob = set(2);
    let first = alice.insert(7).unwrap();
    bob.receive(first.change()).unwrap();
    let stale = bob.snapshot();

    let removal = alice.remove(&7).unwrap();
    let concurrent = bob.insert(7).unwrap();
    assert_eq!(removal.events()[0].dot().counter(), 2);
    assert!(removal.change().kernel().store().is_empty());
    assert!(
        removal
            .change()
            .kernel()
            .context()
            .contains(removal.events()[0].dot())
    );
    alice.receive(concurrent.change()).unwrap();
    bob.receive(removal.change()).unwrap();
    assert!(alice.contains(&7));
    assert_eq!(alice.additions(&7).count(), 1);
    assert_eq!(alice.kernel(), bob.kernel());

    let last_removal = alice.remove(&7).unwrap();
    bob.receive(last_removal.change()).unwrap();
    let (identity, kernel) = stale.clone().into_kernel();
    let old = SetChange::try_from_kernel(identity, kernel, Limits::default()).unwrap();
    assert_eq!(old, SetChange::from(stale));
    alice.receive(&old).unwrap();
    bob.receive(&old).unwrap();
    assert!(!alice.contains(&7));
    assert_eq!(alice.kernel(), bob.kernel());
}

#[test]
fn absent_removals_and_clears_are_real_fresh_events() {
    let mut tags = set(0);
    let remove = tags.remove(&99).unwrap();
    let insert = tags.insert(99).unwrap();
    assert_eq!(remove.events()[0].dot().counter(), 1);
    assert_eq!(insert.events()[0].dot().counter(), 2);
    assert_eq!(remove.events()[0].dot().station(), 0);

    let mut value = register(0);
    let clear = value.clear().unwrap();
    let assign = value.assign(10).unwrap();
    assert_eq!(clear.events()[0].dot().counter(), 1);
    assert_eq!(assign.events()[0].dot().counter(), 2);
}

#[test]
fn duplicates_and_reordered_delivery_preserve_causal_removal() {
    let mut sender = register(1);
    let a = sender.assign(1).unwrap();
    let b = sender.assign(2).unwrap();
    let clear = sender.clear().unwrap();
    let mut receiver = register(2);
    for change in [
        clear.change(),
        b.change(),
        a.change(),
        b.change(),
        clear.change(),
    ] {
        receiver.receive(change).unwrap();
    }
    assert_eq!(receiver.read(), RegisterRead::Empty);
    assert_eq!(receiver.kernel(), sender.kernel());
    assert!(!receiver.receive(clear.change()).unwrap().changed());
}

#[test]
fn all_routing_coordinates_refuse_without_changing_state_or_allocation() {
    for foreign in [
        Identity::new(18, 23, 4),
        Identity::new(17, 24, 4),
        Identity::new(17, 23, 5),
    ] {
        let mut sender =
            MultiValueRegister::new(foreign, Writer::assume_exclusive(1), Limits::default());
        let change = sender.assign(5).unwrap();
        let mut receiver = register(2);
        let before = receiver.snapshot();
        assert!(matches!(
            receiver.receive(change.change()),
            Err(Error::IdentityMismatch { .. })
        ));
        assert!(matches!(
            receiver.changes_since(&sender.claim(), SyncLimits::new(9, Limits::default())),
            Err(Error::IdentityMismatch { .. })
        ));
        assert_eq!(receiver.snapshot(), before);
        assert_eq!(receiver.assign(6).unwrap().events()[0].dot().counter(), 1);

        let mut sender = ObservedSet::new(foreign, Writer::assume_exclusive(1), Limits::default());
        let change = sender.insert(5).unwrap();
        let mut receiver = set(2);
        let before = receiver.snapshot();
        assert!(matches!(
            receiver.receive(change.change()),
            Err(Error::IdentityMismatch { .. })
        ));
        assert!(matches!(
            receiver.changes_since(&sender.claim(), SyncLimits::new(9, Limits::default())),
            Err(Error::IdentityMismatch { .. })
        ));
        assert_eq!(receiver.snapshot(), before);
    }
}

#[test]
fn scoped_event_ids_can_share_kernel_coordinates_without_aliasing_objects() {
    let mut a = register(1);
    let mut b = MultiValueRegister::new(
        Identity::new(18, 23, 4),
        Writer::assume_exclusive(1),
        Limits::default(),
    );
    let a = a.assign(1).unwrap();
    let b = b.assign(1).unwrap();
    assert_eq!(a.events()[0].dot(), b.events()[0].dot());
    assert_eq!((a.events()[0].station(), a.events()[0].counter()), (1, 1));
    assert_ne!(a.events()[0], b.events()[0]);
}

#[test]
fn comparable_binding_disagreement_refuses_for_both_families() {
    // Deliberately violate exclusive writer assignment to test admission's
    // comparable-evidence guard; wrapper construction is not an authority service.
    let mut a = register(1);
    let mut fork = register(1);
    let a = a.assign(10).unwrap();
    let fork = fork.assign(20).unwrap();
    let mut receiver = register(2);
    receiver.receive(a.change()).unwrap();
    let before = receiver.snapshot();
    assert_eq!(
        receiver.receive(fork.change()),
        Err(Error::BindingConflict {
            element: a.events()[0]
        })
    );
    assert_eq!(receiver.snapshot(), before);

    let mut a = set(1);
    let mut fork = set(1);
    let a = a.insert(10).unwrap();
    let fork = fork.insert(20).unwrap();
    let mut receiver = set(2);
    receiver.receive(a.change()).unwrap();
    let before = receiver.snapshot();
    assert_eq!(
        receiver.receive(fork.change()),
        Err(Error::BindingConflict {
            element: a.events()[0]
        })
    );
    assert_eq!(receiver.snapshot(), before);
}

#[test]
fn removed_binding_checks_do_not_pretend_to_retain_historical_values() {
    let mut a = register(1);
    let mut fork = register(1);
    let first = a.assign(10).unwrap();
    let conflicting_old = fork.assign(20).unwrap();
    let removal = a.clear().unwrap();
    let mut receiver = register(2);
    receiver.receive(first.change()).unwrap();
    receiver.receive(removal.change()).unwrap();
    // There is no comparable retained value now. Causal removal still prevents
    // resurrection, without manufacturing a historical consistency verdict.
    receiver.receive(conflicting_old.change()).unwrap();
    assert_eq!(receiver.read(), RegisterRead::Empty);
}

#[test]
fn a_set_writer_resumed_from_stale_state_refuses_its_own_later_history() {
    let mut active = set(1);
    active.insert(1).unwrap();
    let old = active.snapshot();
    let later = active.remove(&1).unwrap();
    let mut stale =
        ObservedSet::resume(old, Writer::assume_exclusive(1), Limits::default()).unwrap();
    let before = stale.snapshot();
    assert_eq!(
        stale.receive(later.change()),
        Err(Error::WriterAhead {
            station: 1,
            held: 1,
            incoming: 2
        })
    );
    assert_eq!(stale.snapshot(), before);
}

#[test]
fn own_station_advancement_is_an_inert_recovery_signal() {
    let mut active = register(1);
    active.assign(1).unwrap();
    let old = active.snapshot();
    let later = active.assign(2).unwrap();
    let mut rollback =
        MultiValueRegister::resume(old, Writer::assume_exclusive(1), Limits::default()).unwrap();
    let before = rollback.snapshot();
    assert_eq!(
        rollback.receive(later.change()),
        Err(Error::WriterAhead {
            station: 1,
            held: 1,
            incoming: 2
        })
    );
    assert_eq!(rollback.snapshot(), before);

    let mut recovered = MultiValueRegister::resume(
        active.into_snapshot(),
        Writer::assume_exclusive(1),
        Limits::default(),
    )
    .unwrap();
    assert_eq!(recovered.assign(3).unwrap().events()[0].dot().counter(), 3);
}

#[test]
fn snapshot_continuation_with_a_fresh_writer_preserves_distinct_operation_identities() {
    let mut a = register(1);
    let first = a.assign(1).unwrap();
    let mut b =
        MultiValueRegister::resume(a.snapshot(), Writer::assume_exclusive(2), Limits::default())
            .unwrap();
    let next = b.assign(2).unwrap();
    assert_eq!(next.events()[0].dot().counter(), 1);
    assert_ne!(first.events()[0], next.events()[0]);
    a.receive(next.change()).unwrap();
    assert_eq!(a.kernel(), b.kernel());
}

#[test]
fn allocation_ceiling_and_failed_batch_never_reuse_an_exposed_identity() {
    let limits = Limits::new(2, 1, 1);
    let context = dense_prefix(1, u64::MAX - 1);
    let snapshot =
        RegisterSnapshot::try_from_parts(ID, DotFun::new(), context.clone(), limits).unwrap();
    let mut value =
        MultiValueRegister::resume(snapshot, Writer::assume_exclusive(1), limits).unwrap();
    let last = value.assign(7).unwrap();
    assert_eq!(last.events()[0].dot().counter(), u64::MAX);
    let before = value.snapshot();
    assert_eq!(value.assign(8), Err(Error::CounterExhausted { station: 1 }));
    assert_eq!(value.snapshot(), before);

    let snapshot = SetSnapshot::try_from_parts(ID, DotMap::new(), context, limits).unwrap();
    let mut tags = ObservedSet::resume(snapshot, Writer::assume_exclusive(1), limits).unwrap();
    let before = tags.snapshot();
    assert_eq!(
        tags.apply_batch([SetEdit::Insert(7), SetEdit::Remove(7)], 2),
        Err(Error::CounterExhausted { station: 1 })
    );
    assert_eq!(tags.snapshot(), before);
    // Failed declarative work exposed no final ID. The next committed receipt
    // can therefore use the still-unpublished final counter exactly once.
    assert_eq!(
        tags.insert(8).unwrap().events()[0].dot().counter(),
        u64::MAX
    );
    assert_eq!(tags.insert(9), Err(Error::CounterExhausted { station: 1 }));
}

#[test]
fn compact_dense_history_is_allowed_but_sync_never_walks_its_logical_prefix() {
    let limits = Limits::new(1, 2, 0);
    let context = dense_prefix(7, u64::MAX);
    let snapshot =
        RegisterSnapshot::<u8>::try_from_parts(ID, DotFun::new(), context.clone(), limits).unwrap();
    let mut sender =
        MultiValueRegister::resume(snapshot, Writer::assume_exclusive(1), limits).unwrap();
    sender.assign(7).unwrap();
    let mut receiver = MultiValueRegister::new(ID, Writer::assume_exclusive(2), limits);
    let response = sender
        .changes_since(&receiver.claim(), SyncLimits::new(usize::MAX, limits))
        .unwrap();
    assert_eq!(response.mode(), SyncMode::FullState);
    receiver.receive(response.change()).unwrap();
    assert_eq!(sender.kernel(), receiver.kernel());

    let snapshot = SetSnapshot::<u8>::try_from_parts(ID, DotMap::new(), context, limits).unwrap();
    let mut sender = ObservedSet::resume(snapshot, Writer::assume_exclusive(1), limits).unwrap();
    sender.insert(7).unwrap();
    let mut receiver = ObservedSet::new(ID, Writer::assume_exclusive(2), limits);
    let response = sender
        .changes_since(&receiver.claim(), SyncLimits::new(usize::MAX, limits))
        .unwrap();
    assert_eq!(response.mode(), SyncMode::FullState);
    receiver.receive(response.change()).unwrap();
    assert_eq!(sender.kernel(), receiver.kernel());
}

#[test]
fn enormous_live_prefix_refuses_before_support_enumeration_and_uncovered_parts_refuse() {
    let limits = Limits::new(2, 1, 0);
    let dense = dense_prefix(7, u64::MAX);
    let store = DotMap::singleton(10, dense.clone());
    assert!(matches!(
        SetChange::try_from_parts(ID, store.clone(), dense.clone(), limits),
        Err(Error::LimitExceeded {
            resource: Resource::LiveBindings,
            ..
        })
    ));
    assert!(matches!(
        SetSnapshot::try_from_parts(ID, store, dense, limits),
        Err(Error::LimitExceeded {
            resource: Resource::LiveBindings,
            ..
        })
    ));

    let dot = Dot::from_parts(7, 1).unwrap();
    assert!(matches!(
        RegisterChange::try_from_parts(ID, DotFun::singleton(dot, 10), DotSet::new(), limits),
        Err(Error::UncoveredBinding { .. })
    ));
    let mut dots = DotSet::new();
    dots.insert(dot);
    assert!(matches!(
        SetChange::try_from_parts(ID, DotMap::singleton(10, dots), DotSet::new(), limits),
        Err(Error::UncoveredBinding { .. })
    ));
}

#[test]
fn checked_set_import_detects_cross_key_straddling_created_by_invalid_kernel_merge() {
    let dot = Dot::from_parts(1, 1).unwrap();
    let mut dots = DotSet::new();
    dots.insert(dot);
    let a = DotMap::singleton(10, dots.clone());
    let b = DotMap::singleton(20, dots.clone());
    // Calling the raw store merge with uncovered empty contexts violates its
    // caller contract and can build a cross-key straddle. The import catches it.
    let straddled = a.causal_merge(&DotSet::new(), &b, &DotSet::new());
    assert!(matches!(
        SetChange::try_from_parts(ID, straddled, dots, Limits::default()),
        Err(Error::BindingConflict { .. })
    ));
}

#[test]
fn bounded_delta_and_full_state_fallback_have_equal_observable_merge_results() {
    let mut sender = register(1);
    let first = sender.assign(1).unwrap();
    sender.assign(2).unwrap();
    let mut a = register(2);
    let mut b = register(3);
    a.receive(first.change()).unwrap();
    b.receive(first.change()).unwrap();
    let delta = sender
        .changes_since(&a.claim(), SyncLimits::new(1_000, Limits::default()))
        .unwrap();
    let full = sender
        .changes_since(&b.claim(), SyncLimits::new(0, Limits::default()))
        .unwrap();
    assert_eq!(delta.mode(), SyncMode::Delta);
    assert_eq!(full.mode(), SyncMode::FullState);
    a.receive(delta.change()).unwrap();
    b.receive(full.change()).unwrap();
    assert_eq!(a.kernel(), b.kernel());
    assert_eq!(a.kernel(), sender.kernel());

    // A caught-up delta omits surviving shared support without implying removal.
    let delta = sender
        .changes_since(&a.claim(), SyncLimits::new(1_000, Limits::default()))
        .unwrap();
    assert!(delta.change().kernel().store().is_empty());
    a.receive(delta.change()).unwrap();
    assert_eq!(a.kernel(), sender.kernel());
}

#[test]
fn a_delta_too_sparse_for_the_output_gives_way_to_the_full_state() {
    let mut tags = set(1);
    let mut peer = set(2);
    peer.receive(tags.insert(0).unwrap().change()).unwrap();
    // The peer holds 1.1, so a delta names 1.2 to 1.4 as three exceptions. The
    // full state names 1.1 to 1.4 as one prefix.
    for _ in 0..3 {
        tags.remove(&1).unwrap();
    }
    let answer = |exceptions| {
        tags.changes_since(
            &peer.claim(),
            SyncLimits::new(1_000, Limits::new(1, 1, exceptions)),
        )
        .unwrap()
    };
    assert_eq!(answer(3).mode(), SyncMode::Delta);
    let full = answer(2);
    assert_eq!(full.mode(), SyncMode::FullState);

    // Neither answer escapes the ceiling on live bindings.
    let no_bindings = SyncLimits::new(1_000, Limits::new(0, 1, 2));
    assert_eq!(
        tags.changes_since(&peer.claim(), no_bindings),
        Err(Error::LimitExceeded {
            resource: Resource::LiveBindings,
            limit: 0,
            required: 1,
        })
    );
    peer.receive(full.change()).unwrap();
    assert_eq!(peer.kernel(), tags.kernel());
}

#[test]
fn a_delta_is_complete_only_for_its_claimant_and_a_full_state_for_any() {
    let sync = SyncLimits::new(1_000, Limits::default());
    let (mut alice, mut bob, mut carol) = (register(1), register(2), register(3));
    carol.receive(alice.assign(1).unwrap().change()).unwrap();
    bob.receive(alice.assign(2).unwrap().change()).unwrap();

    // Bob holds the second version, so his answer names only what it replaced.
    let for_bob = alice.changes_since(&bob.claim(), sync).unwrap();
    assert_eq!(for_bob.mode(), SyncMode::Delta);
    let mut before = register(4);
    before.receive(&carol.snapshot().into()).unwrap();
    carol.receive(for_bob.change()).unwrap();
    assert_eq!(carol.read(), RegisterRead::Empty);

    let for_carol = alice.changes_since(&carol.claim(), sync).unwrap();
    carol.receive(for_carol.change()).unwrap();
    assert_eq!(carol.kernel(), alice.kernel());

    let full = SyncLimits::new(0, Limits::default());
    let for_bob = alice.changes_since(&bob.claim(), full).unwrap();
    assert_eq!(for_bob.mode(), SyncMode::FullState);
    before.receive(for_bob.change()).unwrap();
    assert_eq!(before.kernel(), alice.kernel());
}

#[test]
fn a_set_delta_is_complete_only_for_its_claimant_and_a_full_state_for_any() {
    let set = |station| ObservedSet::new(ID, Writer::assume_exclusive(station), Limits::default());
    let (mut alice, mut bob) = (set(1), set(2));
    bob.receive(alice.insert("held").unwrap().change()).unwrap();
    alice.insert("new").unwrap();
    for (visits, mode, keys) in [
        (1_000, SyncMode::Delta, vec!["new"]),
        (0, SyncMode::FullState, vec!["held", "new"]),
    ] {
        let answer = alice
            .changes_since(&bob.claim(), SyncLimits::new(visits, Limits::default()))
            .unwrap();
        assert_eq!(answer.mode(), mode);
        let mut carol = set(3);
        carol.receive(answer.change()).unwrap();
        assert_eq!(carol.iter().copied().collect::<Vec<_>>(), keys);
    }
}

#[test]
fn an_assignment_clones_its_value_once_and_never_an_older_one() {
    use std::{cell::Cell, rc::Rc};
    #[derive(Debug, PartialEq, Eq)]
    struct Counted(Rc<Cell<usize>>);
    impl Clone for Counted {
        fn clone(&self) -> Self {
            self.0.set(self.0.get() + 1);
            Self(self.0.clone())
        }
    }
    let mut owner = MultiValueRegister::new(ID, Writer::assume_exclusive(1), Limits::default());
    let clones = [Rc::default(), Rc::<Cell<usize>>::default()];
    for count in &clones {
        let applied = owner.assign(Counted(count.clone())).unwrap();
        assert_eq!(applied.change().kernel(), owner.kernel());
    }
    assert_eq!(clones.map(|count| count.get()), [1, 1]);
}

#[test]
fn a_lost_middle_assignment_leaves_no_superseded_version() {
    let mut alice = register(1);
    let first = alice.assign(1).unwrap();
    let _lost = alice.assign(2).unwrap();
    let third = alice.assign(3).unwrap();
    for delivered in [[&first, &third], [&third, &first]] {
        let mut bob = register(2);
        for edit in delivered {
            bob.receive(edit.change()).unwrap();
        }
        assert!(matches!(bob.read(), RegisterRead::One { value: &3, .. }));
        assert_eq!(bob.kernel(), alice.kernel());
    }
}

#[test]
fn tight_exception_cap_admits_a_register_change_after_any_loss() {
    let limits = Limits::new(1, 1, 0);
    let mut sender = MultiValueRegister::new(ID, Writer::assume_exclusive(1), limits);
    let mut receiver = MultiValueRegister::new(ID, Writer::assume_exclusive(2), limits);
    let first = sender.assign(1).unwrap();
    receiver.receive(first.change()).unwrap();
    let _lost = sender.assign(2).unwrap();
    let third = sender.assign(3).unwrap();

    // The change is the compact state, not the exceptions `{2, 3}` that name
    // the superseded second version and the fresh third.
    assert_eq!(third.change().kernel(), sender.kernel());
    assert_eq!(third.change().kernel().context().floor().get(1), 3);
    assert_eq!(third.change().kernel().context().exceptions_len(), 0);
    assert!(receiver.receive(third.change()).unwrap().changed());
    assert_eq!(receiver.kernel(), sender.kernel());
    assert!(matches!(
        receiver.read(),
        RegisterRead::One { value: &3, .. }
    ));
}

#[test]
fn tight_exception_cap_refuses_sparse_set_change_then_full_state_sync_converges() {
    let limits = Limits::new(2, 1, 0);
    let mut sender = ObservedSet::new(ID, Writer::assume_exclusive(1), limits);
    let mut receiver = ObservedSet::new(ID, Writer::assume_exclusive(2), limits);
    let first = sender.insert(1).unwrap();
    receiver.receive(first.change()).unwrap();
    let second = sender.insert(2).unwrap();

    // Retained contexts are prefixes, but this local change covers only the
    // second addition: one exception.
    assert_eq!(sender.kernel().context().floor().get(1), 2);
    assert_eq!(receiver.kernel().context().floor().get(1), 1);
    assert_eq!(sender.kernel().context().exceptions_len(), 0);
    assert_eq!(receiver.kernel().context().exceptions_len(), 0);
    assert_eq!(
        second
            .change()
            .kernel()
            .context()
            .dots()
            .map(|dot| dot.counter())
            .collect::<Vec<_>>(),
        [2]
    );
    let before = receiver.snapshot();
    assert_eq!(
        receiver.receive(second.change()),
        Err(Error::LimitExceeded {
            resource: Resource::ContextExceptions,
            limit: 0,
            required: 1,
        })
    );
    assert_eq!(receiver.snapshot(), before);

    // The kernel merge itself has the correct meaning; the refusal is input
    // representation admission, before this compact resulting state is built.
    assert_eq!(
        receiver.kernel().merge(second.change().kernel()),
        *sender.kernel()
    );
    let response = sender
        .changes_since(&receiver.claim(), SyncLimits::new(0, limits))
        .unwrap();
    assert_eq!(response.mode(), SyncMode::FullState);
    assert_eq!(response.change().kernel().context().exceptions_len(), 0);
    assert!(receiver.receive(response.change()).unwrap().changed());
    assert_eq!(receiver.kernel(), sender.kernel());
    assert_eq!(receiver.iter().copied().collect::<Vec<_>>(), [1, 2]);
}

#[test]
fn resource_refusal_is_inert_and_full_fallback_respects_output_limits() {
    let limits = Limits::new(1, 4, 4);
    let mut receiver = MultiValueRegister::new(ID, Writer::assume_exclusive(2), limits);
    receiver.assign(10).unwrap();
    let mut sender = register(1);
    let change = sender.assign(20).unwrap();
    let before = receiver.snapshot();
    assert!(matches!(
        receiver.receive(change.change()),
        Err(Error::LimitExceeded {
            resource: Resource::LiveBindings,
            ..
        })
    ));
    assert_eq!(receiver.snapshot(), before);
    assert_eq!(receiver.assign(30).unwrap().events()[0].dot().counter(), 2);

    let mut tags = ObservedSet::new(ID, Writer::assume_exclusive(1), limits);
    let before = tags.snapshot();
    assert!(matches!(
        tags.apply_batch([SetEdit::Insert(1), SetEdit::Insert(2)], 2),
        Err(Error::LimitExceeded {
            resource: Resource::LiveBindings,
            ..
        })
    ));
    assert_eq!(tags.snapshot(), before);
    assert_eq!(tags.insert(3).unwrap().events()[0].dot().counter(), 1);
    assert!(matches!(
        tags.changes_since(&set(2).claim(), SyncLimits::new(0, Limits::new(0, 4, 4))),
        Err(Error::LimitExceeded {
            resource: Resource::LiveBindings,
            ..
        })
    ));
}

#[test]
fn declarative_batch_receipts_follow_committed_operation_order_and_fail_without_partial_publication()
 {
    let mut value = register(1);
    let batch = value
        .apply_batch(
            [
                RegisterEdit::Assign(1),
                RegisterEdit::Clear,
                RegisterEdit::Assign(2),
            ],
            3,
        )
        .unwrap();
    assert_eq!(
        batch
            .events()
            .iter()
            .map(|id| id.dot().counter())
            .collect::<Vec<_>>(),
        [1, 2, 3]
    );
    let mut peer = register(2);
    peer.receive(batch.change()).unwrap();
    assert_eq!(value.kernel(), peer.kernel());

    let before = value.snapshot();
    assert!(matches!(
        value.apply_batch([RegisterEdit::Assign(3), RegisterEdit::Assign(4)], 1),
        Err(Error::LimitExceeded {
            resource: Resource::BatchOperations,
            ..
        })
    ));
    assert_eq!(value.snapshot(), before);
    assert_eq!(value.assign(5).unwrap().events()[0].dot().counter(), 4);
    let empty = value.apply_batch([], 0).unwrap();
    assert!(empty.events().is_empty());
    assert!(!peer.receive(empty.change()).unwrap().changed());
}

#[test]
fn raising_limits_supports_identical_change_retry_and_tightening_is_inert() {
    let small = Limits::new(1, 4, 4);
    let larger = Limits::new(2, 4, 4);
    let mut receiver = MultiValueRegister::new(ID, Writer::assume_exclusive(2), small);
    receiver.assign(10).unwrap();
    let mut sender = register(1);
    let change = sender.assign(20).unwrap();
    assert!(receiver.receive(change.change()).is_err());
    receiver.set_limits(larger).unwrap();
    receiver.receive(change.change()).unwrap();
    let before = receiver.snapshot();
    assert!(receiver.set_limits(small).is_err());
    assert_eq!(receiver.limits(), larger);
    assert_eq!(receiver.snapshot(), before);
    assert_eq!(receiver.assign(30).unwrap().events()[0].dot().counter(), 2);

    let mut receiver = ObservedSet::new(ID, Writer::assume_exclusive(2), small);
    receiver.insert(10).unwrap();
    let mut sender = set(1);
    let change = sender.insert(20).unwrap();
    assert!(receiver.receive(change.change()).is_err());
    receiver.set_limits(larger).unwrap();
    receiver.receive(change.change()).unwrap();
    let before = receiver.snapshot();
    assert!(receiver.set_limits(small).is_err());
    assert_eq!(receiver.limits(), larger);
    assert_eq!(receiver.snapshot(), before);
    assert_eq!(receiver.remove(&10).unwrap().events()[0].dot().counter(), 2);
}

#[test]
fn context_station_and_exception_refusals_preserve_owned_state() {
    let limits = Limits::new(4, 1, 1);
    let mut receiver = MultiValueRegister::<u8>::new(ID, Writer::assume_exclusive(1), limits);
    let mut context = DotSet::new();
    context.insert(Dot::from_parts(7, 10).unwrap());
    let one = RegisterChange::try_from_parts(ID, DotFun::new(), context.clone(), Limits::default())
        .unwrap();
    receiver.receive(&one).unwrap();
    let before = receiver.snapshot();
    // A local write would need a second station row; allocation cannot publish.
    assert!(matches!(
        receiver.assign(5),
        Err(Error::LimitExceeded {
            resource: Resource::ContextStations,
            ..
        })
    ));
    assert_eq!(receiver.snapshot(), before);
    receiver.set_limits(Limits::new(4, 2, 1)).unwrap();
    assert_eq!(receiver.assign(5).unwrap().events()[0].dot().counter(), 1);

    context.insert(Dot::from_parts(7, 20).unwrap());
    let two =
        RegisterChange::try_from_parts(ID, DotFun::new(), context, Limits::default()).unwrap();
    let before = receiver.snapshot();
    assert!(matches!(
        receiver.receive(&two),
        Err(Error::LimitExceeded {
            resource: Resource::ContextExceptions,
            ..
        })
    ));
    assert_eq!(receiver.snapshot(), before);
}

#[test]
fn transported_claim_data_is_checked_compactly_and_round_trips_for_sync() {
    let mut sender = register(1);
    let mut receiver = register(2);
    sender.assign(10).unwrap();
    let claim = receiver.claim();
    let decoded = RegisterClaim::try_from_context(
        claim.identity(),
        claim.context().clone(),
        Limits::default(),
    )
    .unwrap();
    assert_eq!(claim, decoded);
    let response = sender
        .changes_since(&decoded, SyncLimits::new(1_000, Limits::default()))
        .unwrap();
    receiver.receive(response.change()).unwrap();
    assert_eq!(sender.kernel(), receiver.kernel());

    let mut sender = set(1);
    let mut receiver = set(2);
    sender.insert(10).unwrap();
    let claim = receiver.claim();
    let decoded =
        SetClaim::try_from_context(claim.identity(), claim.context().clone(), Limits::default())
            .unwrap();
    assert_eq!(claim, decoded);
    let response = sender
        .changes_since(&decoded, SyncLimits::new(1_000, Limits::default()))
        .unwrap();
    receiver.receive(response.change()).unwrap();
    assert_eq!(sender.kernel(), receiver.kernel());

    let context = dense_prefix(7, u64::MAX);
    let compact = Limits::new(0, 1, 0);
    RegisterClaim::try_from_context(ID, context.clone(), compact).unwrap();
    SetClaim::try_from_context(ID, context, compact).unwrap();

    let before = receiver.snapshot();
    let mut sparse = DotSet::new();
    sparse.insert(Dot::from_parts(7, 10).unwrap());
    sparse.insert(Dot::from_parts(7, 20).unwrap());
    let bounded = Limits::new(0, 1, 1);
    assert!(matches!(
        RegisterClaim::try_from_context(ID, sparse.clone(), bounded),
        Err(Error::LimitExceeded {
            resource: Resource::ContextExceptions,
            ..
        })
    ));
    assert!(matches!(
        SetClaim::try_from_context(ID, sparse, bounded),
        Err(Error::LimitExceeded {
            resource: Resource::ContextExceptions,
            ..
        })
    ));
    assert_eq!(receiver.snapshot(), before);
}

// An independent tiny finite reference: explicit dot sets and bindings, without
// Minerva's compact representation or the frontend's owner/composer machinery.
type RefDot = (u32, u64);

#[derive(Clone, Default)]
struct Reference {
    seen: BTreeSet<RefDot>,
    live: BTreeMap<RefDot, u8>,
}

impl Reference {
    fn merge(&mut self, incoming: &Self) {
        self.live
            .retain(|dot, _| incoming.live.contains_key(dot) || !incoming.seen.contains(dot));
        for (&dot, &value) in &incoming.live {
            if self.live.contains_key(&dot) || !self.seen.contains(&dot) {
                self.live.insert(dot, value);
            }
        }
        self.seen.extend(&incoming.seen);
    }

    fn next(&self, station: u32) -> RefDot {
        let counter = self
            .seen
            .iter()
            .filter(|(writer, _)| *writer == station)
            .map(|(_, counter)| *counter)
            .max()
            .unwrap_or(0)
            + 1;
        (station, counter)
    }

    // A register edit supersedes all live bindings, so it sends the state it
    // leaves. A set edit sends only its own delta.
    fn assign(&mut self, station: u32, value: Option<u8>) -> Self {
        let dot = self.next(station);
        let mut delta = Self {
            seen: self.live.keys().copied().collect(),
            live: BTreeMap::new(),
        };
        delta.seen.insert(dot);
        if let Some(value) = value {
            delta.live.insert(dot, value);
        }
        self.merge(&delta);
        self.clone()
    }

    fn set_edit(&mut self, station: u32, insert: bool, value: u8) -> Self {
        let dot = self.next(station);
        let mut delta = Self::default();
        delta.seen.insert(dot);
        if insert {
            delta.live.insert(dot, value);
        } else {
            delta.seen.extend(
                self.live
                    .iter()
                    .filter(|(_, held)| **held == value)
                    .map(|(dot, _)| *dot),
            );
        }
        self.merge(&delta);
        delta
    }
}

fn register_values(owner: &MultiValueRegister<u8>) -> BTreeMap<RefDot, u8> {
    owner
        .versions()
        .map(|(id, value)| ((id.dot().station(), id.dot().counter()), *value))
        .collect()
}

fn set_values(owner: &ObservedSet<u8>) -> BTreeMap<RefDot, u8> {
    owner
        .iter()
        .flat_map(|key| {
            owner
                .additions(key)
                .map(move |id| ((id.dot().station(), id.dot().counter()), *key))
        })
        .collect()
}

#[derive(Clone, Debug)]
enum RegisterStep {
    Edit {
        writer: usize,
        edits: Vec<Option<u8>>,
    },
    Deliver {
        recipient: usize,
        change: prop::sample::Index,
    },
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    #[test]
    fn register_schedules_agree_with_explicit_reference(
        schedule in prop::collection::vec((0usize..3, any::<bool>(), 0u8..5, 0usize..3, any::<bool>()), 0..80)
    ) {
        let mut owners = [register(1), register(2), register(3)];
        let mut reference = [Reference::default(), Reference::default(), Reference::default()];
        let mut changes = Vec::new();
        for (writer, assign, value, recipient, duplicate) in schedule {
            let applied = if assign { owners[writer].assign(value).unwrap() } else { owners[writer].clear().unwrap() };
            let state = reference[writer].assign(writer as u32 + 1, assign.then_some(value));
            prop_assert_eq!(applied.change().kernel(), owners[writer].kernel());
            owners[recipient].receive(applied.change()).unwrap();
            reference[recipient].merge(&state);
            changes.push((applied.into_parts().0, state));
            if duplicate {
                let (old, model) = &changes[0];
                owners[recipient].receive(old).unwrap();
                reference[recipient].merge(model);
            }
            for i in 0..3 { prop_assert_eq!(register_values(&owners[i]), reference[i].live.clone()); }
        }
        // Current truthful claims plus actual bounded deltas must have the
        // same merge effect as the independent full reference state.
        for writer in 0..3 {
            for recipient in 0..3 {
                let response = owners[writer].changes_since(&owners[recipient].claim(), SyncLimits::new(1_000, Limits::default())).unwrap();
                let full = reference[writer].clone();
                owners[recipient].receive(response.change()).unwrap();
                reference[recipient].merge(&full);
                prop_assert_eq!(register_values(&owners[recipient]), reference[recipient].live.clone());
            }
        }
        prop_assert_eq!(owners[0].kernel(), owners[1].kernel());
        prop_assert_eq!(owners[1].kernel(), owners[2].kernel());
    }

    // Deliveries pick any earlier change, so they lose, repeat and reorder.
    #[test]
    fn a_received_register_change_hides_all_that_its_writer_had_observed(
        steps in prop::collection::vec(prop_oneof![
            (0usize..3, prop::collection::vec(prop::option::of(0u8..5), 1..4))
                .prop_map(|(writer, edits)| RegisterStep::Edit { writer, edits }),
            (0usize..3, any::<prop::sample::Index>())
                .prop_map(|(recipient, change)| RegisterStep::Deliver { recipient, change }),
        ], 0..80)
    ) {
        let mut owners = [register(1), register(2), register(3)];
        let mut hidden = [DotSet::new(), DotSet::new(), DotSet::new()];
        let mut sent = Vec::new();
        for step in steps {
            match step {
                RegisterStep::Edit { writer, edits } => {
                    let owner = &mut owners[writer];
                    let mut observed = owner.claim().context().clone();
                    let applied = match edits[..] {
                        [Some(value)] => owner.assign(value),
                        [None] => owner.clear(),
                        _ => owner.apply_batch(edits.into_iter().map(|edit| {
                            edit.map_or(RegisterEdit::Clear, RegisterEdit::Assign)
                        }), 3),
                    }.unwrap();
                    let (change, events) = applied.into_parts();
                    for event in &events[..events.len() - 1] {
                        let _ = observed.insert(event.dot());
                    }
                    hidden[writer] = hidden[writer].merge(&observed);
                    sent.push((change, observed));
                }
                RegisterStep::Deliver { recipient, change } if !sent.is_empty() => {
                    let (change, observed) = change.get(&sent);
                    owners[recipient].receive(change).unwrap();
                    hidden[recipient] = hidden[recipient].merge(observed);
                }
                RegisterStep::Deliver { .. } => {}
            }
            for (owner, hidden) in owners.iter().zip(&hidden) {
                prop_assert!(owner.versions().all(|(id, _)| !hidden.contains(id.dot())));
            }
            for (a, b) in [(0, 1), (0, 2), (1, 2)] {
                if owners[a].claim() == owners[b].claim() {
                    prop_assert_eq!(owners[a].kernel(), owners[b].kernel());
                }
            }
        }
    }

    #[test]
    fn observed_set_schedules_agree_with_explicit_reference(
        schedule in prop::collection::vec((0usize..3, any::<bool>(), 0u8..5, 0usize..3, any::<bool>()), 0..80)
    ) {
        let mut owners = [set(1), set(2), set(3)];
        let mut reference = [Reference::default(), Reference::default(), Reference::default()];
        let mut changes = Vec::new();
        for (writer, insert, value, recipient, duplicate) in schedule {
            let applied = if insert { owners[writer].insert(value).unwrap() } else { owners[writer].remove(&value).unwrap() };
            let delta = reference[writer].set_edit(writer as u32 + 1, insert, value);
            owners[recipient].receive(applied.change()).unwrap();
            reference[recipient].merge(&delta);
            changes.push((applied.into_parts().0, delta));
            if duplicate {
                let (old, model) = &changes[0];
                owners[recipient].receive(old).unwrap();
                reference[recipient].merge(model);
            }
            for i in 0..3 { prop_assert_eq!(set_values(&owners[i]), reference[i].live.clone()); }
        }
        for writer in 0..3 {
            for recipient in 0..3 {
                let response = owners[writer].changes_since(&owners[recipient].claim(), SyncLimits::new(1_000, Limits::default())).unwrap();
                let full = reference[writer].clone();
                owners[recipient].receive(response.change()).unwrap();
                reference[recipient].merge(&full);
                prop_assert_eq!(set_values(&owners[recipient]), reference[recipient].live.clone());
            }
        }
        prop_assert_eq!(owners[0].kernel(), owners[1].kernel());
        prop_assert_eq!(owners[1].kernel(), owners[2].kernel());
    }

    #[test]
    fn single_register_methods_match_one_edit_batches(
        gap in 2u64..64,
        high in 65u64..128,
        assign in any::<bool>(),
        value in any::<u8>(),
        next_value in any::<u8>(),
    ) {
        let snapshot = sparse_register_snapshot(gap, high);
        // These are isolated comparison fixtures. They never exchange changes.
        let mut direct = MultiValueRegister::resume(
            snapshot.clone(), Writer::assume_exclusive(1), Limits::default(),
        ).unwrap();
        let mut batch = MultiValueRegister::resume(
            snapshot.clone(), Writer::assume_exclusive(1), Limits::default(),
        ).unwrap();

        let actual = if assign {
            direct.assign(value).unwrap()
        } else {
            direct.clear().unwrap()
        };
        let expected = if assign {
            batch.apply_batch([RegisterEdit::Assign(value)], 1).unwrap()
        } else {
            batch.apply_batch([RegisterEdit::Clear], 1).unwrap()
        };
        prop_assert_eq!(actual.events(), expected.events());
        prop_assert_eq!(actual.change(), expected.change());
        prop_assert_eq!(direct.snapshot(), batch.snapshot());

        let mut projected = snapshot.kernel().context().clone();
        let _ = projected.insert(actual.events()[0].dot());
        prop_assert_eq!(direct.kernel().context(), &projected);

        let next_actual = direct.assign(next_value).unwrap();
        let next_expected = batch.apply_batch([RegisterEdit::Assign(next_value)], 1).unwrap();
        prop_assert_eq!(next_actual.events(), next_expected.events());
        prop_assert_eq!(next_actual.change(), next_expected.change());
        prop_assert_eq!(direct.snapshot(), batch.snapshot());
    }

    #[test]
    fn single_set_methods_match_one_edit_batches(
        gap in 2u64..64,
        high in 65u64..128,
    ) {
        let snapshot = sparse_set_snapshot(gap, high);
        // Key seven holds two concurrent additions. Inserts there are duplicates
        // in presence but mint new dots; missing-key removals still mint events.
        for (insert, key) in [(true, 7u8), (true, 9), (false, 7), (false, 9)] {
            let mut direct = ObservedSet::resume(
                snapshot.clone(), Writer::assume_exclusive(1), Limits::default(),
            ).unwrap();
            let mut batch = ObservedSet::resume(
                snapshot.clone(), Writer::assume_exclusive(1), Limits::default(),
            ).unwrap();
            let actual = if insert {
                direct.insert(key).unwrap()
            } else {
                direct.remove(&key).unwrap()
            };
            let expected = if insert {
                batch.apply_batch([SetEdit::Insert(key)], 1).unwrap()
            } else {
                batch.apply_batch([SetEdit::Remove(key)], 1).unwrap()
            };
            prop_assert_eq!(actual.events(), expected.events());
            prop_assert_eq!(actual.change(), expected.change());
            prop_assert_eq!(direct.snapshot(), batch.snapshot());

            let mut projected = snapshot.kernel().context().clone();
            let _ = projected.insert(actual.events()[0].dot());
            prop_assert_eq!(direct.kernel().context(), &projected);

            let next_actual = direct.insert(11).unwrap();
            let next_expected = batch.apply_batch([SetEdit::Insert(11)], 1).unwrap();
            prop_assert_eq!(next_actual.events(), next_expected.events());
            prop_assert_eq!(next_actual.change(), next_expected.change());
            prop_assert_eq!(direct.snapshot(), batch.snapshot());
        }
    }
}

#[test]
fn single_edit_refusals_preserve_precedence_state_and_next_event() {
    // Context-station refusal precedes a simultaneous live-binding refusal.
    let mut remote_context = DotSet::new();
    let _ = remote_context.insert(Dot::from_parts(2, 9).unwrap());
    let context_tight = Limits::new(0, 1, 1);
    let snapshot =
        RegisterSnapshot::try_from_parts(ID, DotFun::new(), remote_context, context_tight).unwrap();
    let mut direct =
        MultiValueRegister::resume(snapshot.clone(), Writer::assume_exclusive(1), context_tight)
            .unwrap();
    let mut batch =
        MultiValueRegister::resume(snapshot.clone(), Writer::assume_exclusive(1), context_tight)
            .unwrap();
    let before_direct = direct.snapshot();
    let before_batch = batch.snapshot();
    let expected = Err(Error::LimitExceeded {
        resource: Resource::ContextStations,
        limit: 1,
        required: 2,
    });
    assert_eq!(direct.assign(44), expected);
    assert_eq!(batch.apply_batch([RegisterEdit::Assign(44)], 1), expected);
    assert_eq!(direct.snapshot(), before_direct);
    assert_eq!(batch.snapshot(), before_batch);

    let relaxed = Limits::new(1, 2, 1);
    direct.set_limits(relaxed).unwrap();
    batch.set_limits(relaxed).unwrap();
    let direct_next = direct.assign(44).unwrap();
    let batch_next = batch.apply_batch([RegisterEdit::Assign(44)], 1).unwrap();
    assert_eq!(direct_next.events(), batch_next.events());
    assert_eq!(
        direct_next.events()[0].dot(),
        Dot::from_parts(1, 1).unwrap()
    );
    assert_eq!(direct.snapshot(), batch.snapshot());

    // A resource refusal at the final available counter cannot consume it.
    let last_counter = dense_prefix(1, u64::MAX - 1);
    let no_live = Limits::new(0, 1, 0);
    let snapshot =
        RegisterSnapshot::try_from_parts(ID, DotFun::new(), last_counter, no_live).unwrap();
    let mut direct =
        MultiValueRegister::resume(snapshot.clone(), Writer::assume_exclusive(1), no_live).unwrap();
    let mut batch =
        MultiValueRegister::resume(snapshot.clone(), Writer::assume_exclusive(1), no_live).unwrap();
    let before_direct = direct.snapshot();
    let before_batch = batch.snapshot();
    let expected = Err(Error::LimitExceeded {
        resource: Resource::LiveBindings,
        limit: 0,
        required: 1,
    });
    assert_eq!(direct.assign(55), expected);
    assert_eq!(batch.apply_batch([RegisterEdit::Assign(55)], 1), expected);
    assert_eq!(direct.snapshot(), before_direct);
    assert_eq!(batch.snapshot(), before_batch);

    let one_live = Limits::new(1, 1, 0);
    direct.set_limits(one_live).unwrap();
    batch.set_limits(one_live).unwrap();
    let direct_last = direct.assign(55).unwrap();
    let batch_last = batch.apply_batch([RegisterEdit::Assign(55)], 1).unwrap();
    assert_eq!(direct_last.events(), batch_last.events());
    assert_eq!(direct_last.events()[0].dot().counter(), u64::MAX);
    assert_eq!(direct.snapshot(), batch.snapshot());

    let before_direct = direct.snapshot();
    let before_batch = batch.snapshot();
    assert_eq!(
        direct.assign(56),
        Err(Error::CounterExhausted { station: 1 })
    );
    assert_eq!(
        batch.apply_batch([RegisterEdit::Assign(56)], 1),
        Err(Error::CounterExhausted { station: 1 })
    );
    assert_eq!(direct.clear(), Err(Error::CounterExhausted { station: 1 }));
    assert_eq!(
        batch.apply_batch([RegisterEdit::Clear], 1),
        Err(Error::CounterExhausted { station: 1 })
    );
    assert_eq!(direct.snapshot(), before_direct);
    assert_eq!(batch.snapshot(), before_batch);
}

#[test]
fn single_edit_exception_refusal_precedes_live_binding_refusal() {
    let mut context = DotSet::new();
    let _ = context.insert(Dot::from_parts(1, 1).unwrap());
    let _ = context.insert(Dot::from_parts(1, 3).unwrap());
    let tight = Limits::new(0, 1, 1);
    let snapshot = RegisterSnapshot::try_from_parts(ID, DotFun::new(), context, tight).unwrap();
    let mut direct =
        MultiValueRegister::resume(snapshot.clone(), Writer::assume_exclusive(1), tight).unwrap();
    let mut batch =
        MultiValueRegister::resume(snapshot.clone(), Writer::assume_exclusive(1), tight).unwrap();
    let before_direct = direct.snapshot();
    let before_batch = batch.snapshot();
    let expected = Err(Error::LimitExceeded {
        resource: Resource::ContextExceptions,
        limit: 1,
        required: 2,
    });
    assert_eq!(direct.assign(77), expected);
    assert_eq!(batch.apply_batch([RegisterEdit::Assign(77)], 1), expected);
    assert_eq!(direct.snapshot(), before_direct);
    assert_eq!(batch.snapshot(), before_batch);

    let relaxed = Limits::new(1, 1, 2);
    direct.set_limits(relaxed).unwrap();
    batch.set_limits(relaxed).unwrap();
    let actual = direct.assign(77).unwrap();
    let expected = batch.apply_batch([RegisterEdit::Assign(77)], 1).unwrap();
    assert_eq!(actual.events(), expected.events());
    assert_eq!(actual.events()[0].dot(), Dot::from_parts(1, 4).unwrap());
    assert_eq!(direct.snapshot(), batch.snapshot());
}

#[test]
fn duplicate_set_insert_refusal_is_inert_and_retry_keeps_the_next_id() {
    let snapshot = sparse_set_snapshot(4, 9);
    let tight = Limits::new(3, 4, 4);

    // Removing the two observed additions under key seven lowers live support
    // from the exact ceiling to one; it must not be charged as an insertion.
    let mut remove_direct =
        ObservedSet::resume(snapshot.clone(), Writer::assume_exclusive(1), tight).unwrap();
    let mut remove_batch =
        ObservedSet::resume(snapshot.clone(), Writer::assume_exclusive(1), tight).unwrap();
    let removed_direct = remove_direct.remove(&7).unwrap();
    let removed_batch = remove_batch.apply_batch([SetEdit::Remove(7)], 1).unwrap();
    assert_eq!(removed_direct.events(), removed_batch.events());
    assert_eq!(removed_direct.change(), removed_batch.change());
    assert!(!remove_direct.contains(&7));
    assert_eq!(remove_direct.additions(&7).count(), 0);
    assert_eq!(remove_direct.snapshot(), remove_batch.snapshot());

    let mut direct =
        ObservedSet::resume(snapshot.clone(), Writer::assume_exclusive(1), tight).unwrap();
    let mut batch =
        ObservedSet::resume(snapshot.clone(), Writer::assume_exclusive(1), tight).unwrap();
    let before_direct = direct.snapshot();
    let before_batch = batch.snapshot();
    let expected = Err(Error::LimitExceeded {
        resource: Resource::LiveBindings,
        limit: 3,
        required: 4,
    });
    assert_eq!(direct.insert(7), expected);
    assert_eq!(batch.apply_batch([SetEdit::Insert(7)], 1), expected);
    assert_eq!(direct.snapshot(), before_direct);
    assert_eq!(batch.snapshot(), before_batch);

    let relaxed = Limits::new(4, 4, 4);
    direct.set_limits(relaxed).unwrap();
    batch.set_limits(relaxed).unwrap();
    let direct_next = direct.insert(7).unwrap();
    let batch_next = batch.apply_batch([SetEdit::Insert(7)], 1).unwrap();
    assert_eq!(direct_next.events(), batch_next.events());
    assert_eq!(
        direct_next.events()[0].dot(),
        Dot::from_parts(1, 1).unwrap()
    );
    assert_eq!(direct.snapshot(), batch.snapshot());

    let exhausted = dense_prefix(1, u64::MAX);
    let no_live = Limits::new(0, 1, 0);
    let exhausted =
        SetSnapshot::<u8>::try_from_parts(ID, DotMap::new(), exhausted, no_live).unwrap();
    let mut direct =
        ObservedSet::resume(exhausted.clone(), Writer::assume_exclusive(1), no_live).unwrap();
    let mut batch = ObservedSet::resume(exhausted, Writer::assume_exclusive(1), no_live).unwrap();
    let before_direct = direct.snapshot();
    let before_batch = batch.snapshot();
    assert_eq!(
        direct.insert(7),
        Err(Error::CounterExhausted { station: 1 })
    );
    assert_eq!(
        batch.apply_batch([SetEdit::Insert(7)], 1),
        Err(Error::CounterExhausted { station: 1 })
    );
    assert_eq!(
        direct.remove(&9),
        Err(Error::CounterExhausted { station: 1 })
    );
    assert_eq!(
        batch.apply_batch([SetEdit::Remove(9)], 1),
        Err(Error::CounterExhausted { station: 1 })
    );
    assert_eq!(direct.snapshot(), before_direct);
    assert_eq!(batch.snapshot(), before_batch);
}

#[test]
fn local_set_edits_clone_only_a_new_key_and_preserve_event_receipts() {
    use std::cell::Cell;
    use std::cmp::Ordering;
    use std::rc::Rc;

    #[derive(Debug)]
    struct Key {
        value: u32,
        clones: Rc<Cell<usize>>,
    }

    impl Clone for Key {
        fn clone(&self) -> Self {
            self.clones.set(self.clones.get() + 1);
            Self {
                value: self.value,
                clones: Rc::clone(&self.clones),
            }
        }
    }

    impl PartialEq for Key {
        fn eq(&self, other: &Self) -> bool {
            self.value == other.value
        }
    }

    impl Eq for Key {}

    impl PartialOrd for Key {
        fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
            Some(self.cmp(other))
        }
    }

    impl Ord for Key {
        fn cmp(&self, other: &Self) -> Ordering {
            self.value.cmp(&other.value)
        }
    }

    for held in [1u32, 64, 1_024] {
        let retained = Rc::new(Cell::new(0));
        let incoming = Rc::new(Cell::new(0));
        let store = DotMap::from_disjoint((1..=held).map(|counter| {
            let mut dots = DotSet::new();
            let _ = dots.insert(Dot::from_parts(1, u64::from(counter)).unwrap());
            (
                Key {
                    value: counter,
                    clones: Rc::clone(&retained),
                },
                dots,
            )
        }))
        .unwrap();
        let context = store.support();
        let snapshot = SetSnapshot::try_from_parts(ID, store, context, Limits::default()).unwrap();
        let mut owner =
            ObservedSet::resume(snapshot, Writer::assume_exclusive(2), Limits::default()).unwrap();
        retained.set(0);
        let fresh = Key {
            value: held + 1,
            clones: Rc::clone(&incoming),
        };
        let inserted = owner.insert(fresh.clone()).unwrap();
        // One explicit test clone above and one clone into the owned kernel;
        // the returned change keeps the original key.
        assert_eq!(incoming.get(), 2);
        assert_eq!(retained.get(), 0);
        assert_eq!(inserted.events().len(), 1);
        assert_eq!(inserted.events()[0].dot(), Dot::from_parts(2, 1).unwrap());
        assert_eq!(owner.len(), held as usize + 1);

        let removed = owner.remove(&fresh).unwrap();
        assert_eq!(removed.events()[0].dot(), Dot::from_parts(2, 2).unwrap());
        assert_eq!(incoming.get(), 2);
        assert_eq!(retained.get(), 0);
        assert!(!owner.contains(&fresh));
        let absent = owner.remove(&fresh).unwrap();
        assert_eq!(absent.events()[0].dot(), Dot::from_parts(2, 3).unwrap());
        assert_eq!(incoming.get(), 2);
        assert_eq!(retained.get(), 0);
    }
}
