use super::*;
use crate::desc::prepared::bank::{Bank, Buffers, Error, Role};

fn backing(admission: &Admission, padding: usize) -> Buffers {
    let snapshots = admission.refusal.is_some() || admission.step.kind != Kind::FaultAfterAppend;
    Buffers {
        prefix: Heap::vector(admission.prefix_length + padding).unwrap(),
        trace: Heap::vector(admission.event_count + padding).unwrap(),
        history: Heap::vector(usize::from(snapshots) + padding).unwrap(),
        view: Heap::vector(if snapshots {
            admission.prefix_length + padding
        } else {
            padding
        })
        .unwrap(),
        resource: Heap::vector(if snapshots {
            admission.prefix_length + padding
        } else {
            padding
        })
        .unwrap(),
        cumulative: Heap::vector(admission.trace_length + padding).unwrap(),
    }
}

fn inventory(buffers: &Buffers, store: &Store) -> Vec<Buffer> {
    let mut blocks = store_buffers(store);
    buffer(&mut blocks, BufferKind::Booleans, &buffers.prefix);
    buffer(&mut blocks, BufferKind::Events, &buffers.trace);
    buffer(&mut blocks, BufferKind::Packets, &buffers.history);
    buffer(&mut blocks, BufferKind::Booleans, &buffers.view);
    buffer(&mut blocks, BufferKind::Booleans, &buffers.resource);
    buffer(&mut blocks, BufferKind::Events, &buffers.cumulative);
    // Initialized contents change while allocation identity and capacity do not.
    for block in &mut blocks {
        block.length = 0;
    }
    distinct_buffers(blocks)
}

fn assert_empty(buffers: &Buffers) {
    assert!(buffers.prefix.is_empty());
    assert!(buffers.trace.is_empty());
    assert!(buffers.history.is_empty());
    assert!(buffers.view.is_empty());
    assert!(buffers.resource.is_empty());
    assert!(buffers.cumulative.is_empty());
}

fn compare_bank(prefix: Vec<bool>, epoch: u64, allowance: u64, kind: Kind, padding: usize) {
    let program = source(kind, Term::Axis(0), true);
    let (mut store, handle) = seeded(prefix, epoch, allowance);
    let before = snapshot(&store);
    let admission = admit::<Error>(&store, &program, handle, &[true], ROOM).unwrap();
    let buffers = backing(&admission, padding);
    let original = inventory(&buffers, &store);
    let mut bank = Bank::new(buffers);
    for _ in 0..2 {
        let usage = allocation_counter::measure(|| {
            bank.prepare(&mut store, &program, handle, &[true], ROOM)
                .unwrap()
                .cancel();
        });
        assert_eq!(usage, allocation_counter::AllocationInfo::default());
        assert_eq!(store, before);
    }
    let buffers = bank.into_buffers().unwrap();
    assert_empty(&buffers);
    assert_eq!(inventory(&buffers, &store), original);
    let mut bank = Bank::new(buffers);
    let mut reference = snapshot(&store);
    let expected = reference.run(&program, handle, &[true]).unwrap();
    let mut receipt = None;
    let usage = allocation_counter::measure(|| {
        receipt = Some(
            bank.prepare(&mut store, &program, handle, &[true], ROOM)
                .unwrap()
                .commit(),
        );
    });
    assert_eq!(usage, allocation_counter::AllocationInfo::default());
    let receipt = receipt.unwrap();
    assert_eq!(receipt.outcome(), &expected.0);
    assert_eq!(receipt.owner(), expected.1);
    assert_eq!(store, reference);
    assert_eq!(store.view(handle), Err(Refusal::Stale));
    let usage = allocation_counter::measure(|| receipt.retire());
    assert_eq!(usage, allocation_counter::AllocationInfo::default());
    let buffers = bank.into_buffers().unwrap();
    assert_empty(&buffers);
    assert_eq!(inventory(&buffers, &store), original);
}

#[test]
fn cancellation_and_retirement_conserve_backing_without_heap_activity() {
    for kind in [
        Kind::Append,
        Kind::RefuseAfterAppend,
        Kind::FaultAfterAppend,
    ] {
        for (epoch, allowance) in [(0, 1), (3, 0), (u64::MAX, 1)] {
            for prefix in [vec![], vec![false, true, false]] {
                for padding in [0, 7] {
                    compare_bank(prefix.clone(), epoch, allowance, kind, padding);
                }
            }
        }
    }
}

proptest! {
    #[test]
    fn bank_lifecycle_preserves_source_results_and_owned_allocations(
        prefix in prop::collection::vec(any::<bool>(), 0..65),
        epoch in prop_oneof![any::<u64>(), Just(u64::MAX)],
        allowance in prop_oneof![any::<u64>(), Just(0)],
        kind in prop_oneof![Just(Kind::Append), Just(Kind::RefuseAfterAppend), Just(Kind::FaultAfterAppend)],
        padding in 0..17usize,
    ) {
        compare_bank(prefix, epoch, allowance, kind, padding);
    }
}

#[test]
fn each_capacity_rejection_preserves_the_bank_and_store() {
    let program = source(Kind::Append, Term::Axis(0), true);
    let (mut store, handle) = seeded(vec![false], 0, 1);
    let before = snapshot(&store);
    let admission = admit::<Error>(&store, &program, handle, &[true], ROOM).unwrap();
    for role in [
        Role::Prefix,
        Role::Trace,
        Role::History,
        Role::View,
        Role::Resource,
        Role::Cumulative,
    ] {
        let mut buffers = backing(&admission, 0);
        let required = match role {
            Role::Prefix => {
                buffers.prefix = Vec::new();
                admission.prefix_length
            }
            Role::Trace => {
                buffers.trace = Vec::new();
                admission.event_count
            }
            Role::History => {
                buffers.history = Vec::new();
                1
            }
            Role::View => {
                buffers.view = Vec::new();
                admission.prefix_length
            }
            Role::Resource => {
                buffers.resource = Vec::new();
                admission.prefix_length
            }
            Role::Cumulative => {
                buffers.cumulative = Vec::new();
                admission.trace_length
            }
        };
        let original = inventory(&buffers, &store);
        let mut bank = Bank::new(buffers);
        let usage = allocation_counter::measure(|| {
            assert!(
                matches!(bank.prepare(&mut store, &program, handle, &[true], ROOM),
                Err(PrepareError::Storage(Error::Capacity { role: actual, required: amount, available: 0 }))
                if actual == role && amount == required)
            );
        });
        assert_eq!(usage, allocation_counter::AllocationInfo::default());
        assert_eq!(store, before);
        assert_eq!(inventory(&bank.into_buffers().unwrap(), &store), original);
    }
}

#[test]
fn unused_occupied_backing_is_rejected_and_protocol_admission_has_precedence() {
    let program = source(Kind::FaultAfterAppend, Term::Axis(0), true);
    let (mut store, handle) = seeded(vec![], 0, 1);
    let admission = admit::<Error>(&store, &program, handle, &[true], ROOM).unwrap();
    let mut buffers = backing(&admission, 1);
    buffers.view.push(false);
    let original = inventory(&buffers, &store);
    let mut bank = Bank::new(buffers);
    let usage = allocation_counter::measure(|| {
        assert!(matches!(
            bank.prepare(&mut store, &program, handle, &[], ROOM),
            Err(PrepareError::Refused(Refusal::Run(RunError::Scope(
                ScopeError::Environment
            ))))
        ));
        assert!(matches!(
            bank.prepare(&mut store, &program, handle, &[true], ROOM),
            Err(PrepareError::Storage(Error::Occupied(Role::View)))
        ));
    });
    assert_eq!(usage, allocation_counter::AllocationInfo::default());
    let buffers = bank.into_buffers().unwrap();
    assert_eq!(buffers.view, [false]);
    assert_eq!(inventory(&buffers, &store), original);
}

#[test]
fn a_retained_receipt_survives_a_second_banks_cancel_and_fault() {
    let (mut store, handle) = seeded(vec![false], 0, 2);
    let program = source(Kind::Append, Term::Axis(0), true);
    let admission = admit::<Error>(&store, &program, handle, &[true], ROOM).unwrap();
    let mut first_bank = Bank::new(backing(&admission, 7));
    let first = first_bank
        .prepare(&mut store, &program, handle, &[true], ROOM)
        .unwrap()
        .commit();
    let first_data = first.outcome().clone();
    let next = first.owner().unwrap();
    let fault = source(Kind::FaultAfterAppend, Term::Axis(0), false);
    let admission = admit::<Error>(&store, &fault, next, &[false], ROOM).unwrap();
    let mut second_bank = Bank::new(backing(&admission, 7));
    let mut second = None;
    let usage = allocation_counter::measure(|| {
        second_bank
            .prepare(&mut store, &fault, next, &[false], ROOM)
            .unwrap()
            .cancel();
        second = Some(
            second_bank
                .prepare(&mut store, &fault, next, &[false], ROOM)
                .unwrap()
                .commit(),
        );
    });
    assert_eq!(usage, allocation_counter::AllocationInfo::default());
    let second = second.unwrap();
    assert_eq!(second.owner(), None);
    assert_eq!(second.outcome().tag, Tag::Fault);
    assert_eq!(first.outcome(), &first_data);
    let usage = allocation_counter::measure(|| {
        second.retire();
        first.retire();
    });
    assert_eq!(usage, allocation_counter::AllocationInfo::default());
    assert_eq!(store.view(next), Err(Refusal::Stale));
    assert_empty(&first_bank.into_buffers().unwrap());
    assert_empty(&second_bank.into_buffers().unwrap());
}

#[test]
fn retired_capacity_is_rechecked_before_reuse() {
    let (mut store, handle) = seeded(vec![], 0, 2);
    let program = source(Kind::Append, Term::Axis(0), true);
    let admission = admit::<Error>(&store, &program, handle, &[true], ROOM).unwrap();
    let mut bank = Bank::new(backing(&admission, 7));
    let receipt = bank
        .prepare(&mut store, &program, handle, &[true], ROOM)
        .unwrap()
        .commit();
    let next = receipt.owner().unwrap();
    receipt.retire();
    let usage = allocation_counter::measure(|| {
        assert!(matches!(
            bank.prepare(&mut store, &program, next, &[true], ROOM),
            Err(PrepareError::Storage(Error::Capacity {
                role: Role::Prefix,
                required: 2,
                available: 0
            }))
        ));
    });
    assert_eq!(usage, allocation_counter::AllocationInfo::default());
    assert!(store.view(next).is_ok());
}

#[test]
fn dropping_a_checkout_does_not_claim_a_bank_return() {
    let (mut store, handle) = seeded(vec![], 0, 2);
    let before = snapshot(&store);
    let program = source(Kind::Append, Term::Axis(0), true);
    let admission = admit::<Error>(&store, &program, handle, &[true], ROOM).unwrap();
    let mut bank = Bank::new(backing(&admission, 0));
    drop(
        bank.prepare(&mut store, &program, handle, &[true], ROOM)
            .unwrap(),
    );
    assert_eq!(store, before);
    assert!(matches!(
        bank.prepare(&mut store, &program, handle, &[true], ROOM),
        Err(PrepareError::Storage(Error::Unavailable))
    ));
    assert!(bank.into_buffers().is_none());

    let mut bank = Bank::new(backing(&admission, 0));
    let receipt = bank
        .prepare(&mut store, &program, handle, &[true], ROOM)
        .unwrap()
        .commit();
    let next = receipt.owner().unwrap();
    drop(receipt);
    assert!(store.view(next).is_ok());
    assert!(bank.into_buffers().is_none());
}
