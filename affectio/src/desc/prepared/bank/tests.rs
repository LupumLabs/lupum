use super::*;
use proptest::prelude::*;

fn buffers() -> Buffers {
    Buffers {
        prefix: Vec::with_capacity(3),
        trace: Vec::with_capacity(5),
        history: Vec::with_capacity(1),
        view: Vec::with_capacity(7),
        resource: Vec::with_capacity(11),
        cumulative: Vec::with_capacity(13),
    }
}

fn identities(buffers: &Buffers) -> [(usize, usize, usize); 6] {
    [
        identity(&buffers.prefix),
        identity(&buffers.trace),
        identity(&buffers.history),
        identity(&buffers.view),
        identity(&buffers.resource),
        identity(&buffers.cumulative),
    ]
}

#[test]
fn mismatches_preserve_native_owners_at_every_request_prefix() {
    for fault in [false, true] {
        let mut storage = Reservations {
            buffers: buffers(),
            stage: Stage::Prefix,
            prefix_length: 1,
            event_count: 2,
            trace_length: 3,
            fault,
        };
        loop {
            let before = identities(&storage.buffers);
            let stage = mem::discriminant(&storage.stage);
            let usage = allocation_counter::measure(|| {
                assert!(matches!(storage.booleans(99), Err(Error::Sequence)));
                assert!(matches!(storage.events(99), Err(Error::Sequence)));
                assert!(matches!(storage.packets(99), Err(Error::Sequence)));
                match storage.stage {
                    Stage::Prefix | Stage::View | Stage::Resource => {
                        assert!(matches!(storage.events(2), Err(Error::Sequence)));
                        assert!(matches!(storage.packets(1), Err(Error::Sequence)));
                    }
                    Stage::Trace | Stage::Cumulative => {
                        assert!(matches!(storage.booleans(1), Err(Error::Sequence)));
                        assert!(matches!(storage.packets(1), Err(Error::Sequence)));
                    }
                    Stage::History => {
                        assert!(matches!(storage.booleans(1), Err(Error::Sequence)));
                        assert!(matches!(storage.events(2), Err(Error::Sequence)));
                    }
                    Stage::Done => {
                        assert!(matches!(storage.booleans(1), Err(Error::Sequence)));
                        assert!(matches!(storage.events(3), Err(Error::Sequence)));
                        assert!(matches!(storage.packets(1), Err(Error::Sequence)));
                    }
                }
            });
            assert_eq!(usage, allocation_counter::AllocationInfo::default());
            assert_eq!(identities(&storage.buffers), before);
            assert_eq!(mem::discriminant(&storage.stage), stage);
            assert_eq!(
                (
                    storage.prefix_length,
                    storage.event_count,
                    storage.trace_length,
                    storage.fault
                ),
                (1, 2, 3, fault)
            );
            match storage.stage {
                Stage::Prefix => drop(storage.booleans(1).unwrap()),
                Stage::Trace => drop(storage.events(2).unwrap()),
                Stage::History => drop(storage.packets(1).unwrap()),
                Stage::View | Stage::Resource => drop(storage.booleans(1).unwrap()),
                Stage::Cumulative => drop(storage.events(3).unwrap()),
                Stage::Done => break,
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Operation {
    Booleans(usize, usize, usize),
    Events(usize, usize, usize),
    Packet(usize, usize, usize),
}

#[derive(Default)]
struct ObservedRetirement {
    operations: [Option<Operation>; 6],
    count: usize,
}

fn identity<T>(values: &Vec<T>) -> (usize, usize, usize) {
    (values.as_ptr() as usize, values.len(), values.capacity())
}

proptest! {
    #[test]
    fn cumulative_take_and_two_fills_preserve_the_owner_and_retained_receipt(
        before in proptest::collection::vec(any::<bool>(), 0..33),
        extra in proptest::collection::vec(any::<bool>(), 0..33),
        padding in 0usize..17,
    ) {
        let program = Program::new(1, alloc::vec![crate::desc::Step {
            kind: Kind::Append,
            term: Term::Axis(0),
            tag: true,
        }]).unwrap();
        let mut store = Store::new().unwrap();
        let handle = store.allocate(2);
        let mut first_bank = Bank::new(buffers());
        let receipt = first_bank.prepare(
            &mut store, &program, handle, &[true], Limits { prefix: 3, trace: 5 },
        ).unwrap().commit();
        let retained = receipt.outcome().clone();
        let retained_owners = plan(
            &receipt.receipt.retired_state,
            &receipt.receipt.retired_trace,
            receipt.outcome(),
        ).operations;
        let before: Vec<_> = before.into_iter().enumerate()
            .map(|(key, bit)| Event::Write { key, bit }).collect();
        let extra: Vec<_> = extra.into_iter().enumerate()
            .map(|(key, bit)| Event::Write { key: key + 100, bit }).collect();
        let expected: Vec<_> = before.iter().chain(&extra).copied().collect();
        let length = expected.len();
        let mut buffers = buffers();
        buffers.cumulative = Vec::with_capacity(length + padding);
        let owners = identities(&buffers);
        let sources = [identity(&before), identity(&extra)];
        let mut storage = Reservations {
            buffers,
            stage: Stage::Cumulative,
            prefix_length: 3,
            event_count: extra.len(),
            trace_length: length,
            fault: false,
        };
        let mut output = None;
        let usage = allocation_counter::measure(|| {
            output = Some(super::super::fill_cumulative(
                &mut storage, length, &before, &extra,
            ).unwrap());
        });
        let output = output.unwrap();
        prop_assert_eq!(usage, allocation_counter::AllocationInfo::default());
        prop_assert_eq!(identity(&output), (owners[5].0, length, owners[5].2));
        prop_assert_eq!(output, expected);
        prop_assert_eq!(&identities(&storage.buffers)[..5], &owners[..5]);
        prop_assert_eq!(identity(&storage.buffers.cumulative).1, 0);
        prop_assert_eq!(identity(&storage.buffers.cumulative).2, 0);
        prop_assert!(matches!(storage.stage, Stage::Done));
        prop_assert_eq!(
            (storage.prefix_length, storage.event_count, storage.trace_length, storage.fault),
            (3, extra.len(), length, false),
        );
        prop_assert_eq!([identity(&before), identity(&extra)], sources);
        prop_assert_eq!(receipt.outcome(), &retained);
        prop_assert_eq!(plan(
            &receipt.receipt.retired_state,
            &receipt.receipt.retired_trace,
            receipt.outcome(),
        ).operations, retained_owners);
        receipt.retire();
    }
}

impl ObservedRetirement {
    fn record(&mut self, operation: Operation) {
        self.operations[self.count] = Some(operation);
        self.count += 1;
    }
}

impl Retirement for ObservedRetirement {
    fn clear_booleans(&mut self, values: Vec<bool>) -> Vec<bool> {
        let (address, length, capacity) = identity(&values);
        let values = NativeRetirement.clear_booleans(values);
        assert_eq!(identity(&values), (address, 0, capacity));
        self.record(Operation::Booleans(address, length, capacity));
        values
    }

    fn clear_events(&mut self, values: Vec<Event>) -> Vec<Event> {
        let (address, length, capacity) = identity(&values);
        let values = NativeRetirement.clear_events(values);
        assert_eq!(identity(&values), (address, 0, capacity));
        self.record(Operation::Events(address, length, capacity));
        values
    }

    fn detach_packet(&mut self, values: Vec<Packet>) -> (Vec<Packet>, Option<Packet>) {
        assert!(values.len() <= 1);
        let (address, length, capacity) = identity(&values);
        let child = values.first().map(|packet| identity(&packet.view.prefix));
        let metadata = values.first().map(|packet| (packet.value, packet.witness));
        let (values, packet) = NativeRetirement.detach_packet(values);
        assert_eq!(identity(&values), (address, 0, capacity));
        assert_eq!(
            packet.as_ref().map(|packet| identity(&packet.view.prefix)),
            child
        );
        assert_eq!(
            packet.as_ref().map(|packet| (packet.value, packet.witness)),
            metadata
        );
        self.record(Operation::Packet(address, length, capacity));
        (values, packet)
    }
}

fn plan(state: &State, cumulative: &Vec<Event>, outcome: &Outcome) -> ObservedRetirement {
    let mut plan = ObservedRetirement::default();
    let (address, length, capacity) = identity(&state.prefix);
    plan.record(Operation::Booleans(address, length, capacity));
    let (address, length, capacity) = identity(cumulative);
    plan.record(Operation::Events(address, length, capacity));
    let (address, length, capacity) = identity(&outcome.trace);
    plan.record(Operation::Events(address, length, capacity));
    let (address, length, capacity) = identity(&outcome.history);
    plan.record(Operation::Packet(address, length, capacity));
    for packet in &outcome.history {
        let (address, length, capacity) = identity(&packet.view.prefix);
        plan.record(Operation::Booleans(address, length, capacity));
    }
    if let Some(resource) = &outcome.resource {
        let (address, length, capacity) = identity(&resource.prefix);
        plan.record(Operation::Booleans(address, length, capacity));
    }
    plan
}

#[test]
fn native_retirement_uses_the_exact_owned_inputs_and_detaches_before_clearing_the_child() {
    for kind in [
        Kind::Append,
        Kind::RefuseAfterAppend,
        Kind::FaultAfterAppend,
    ] {
        for allowance in [0, 2] {
            let program = Program::new(
                1,
                alloc::vec![crate::desc::Step {
                    kind,
                    term: Term::Axis(0),
                    tag: true,
                }],
            )
            .unwrap();
            let mut store = Store::new().unwrap();
            let handle = store.allocate(allowance);
            let mut bank = Bank::new(buffers());
            let limits = Limits {
                prefix: 3,
                trace: 5,
            };
            let prepared = bank
                .prepare(&mut store, &program, handle, &[true], limits)
                .unwrap();
            let expected = plan(
                &prepared.prepared.state,
                &prepared.prepared.trace,
                &prepared.prepared.outcome,
            );
            let mut observed = ObservedRetirement::default();
            let usage = allocation_counter::measure(|| prepared.cancel_with(&mut observed));
            assert_eq!(usage, allocation_counter::AllocationInfo::default());
            assert_eq!(observed.operations, expected.operations);
            assert_eq!(
                observed.count,
                if kind == Kind::FaultAfterAppend && allowance > 0 {
                    4
                } else {
                    6
                }
            );

            let receipt = bank
                .prepare(&mut store, &program, handle, &[true], limits)
                .unwrap()
                .commit();
            let expected = plan(
                &receipt.receipt.retired_state,
                &receipt.receipt.retired_trace,
                &receipt.receipt.outcome,
            );
            let mut observed = ObservedRetirement::default();
            let usage = allocation_counter::measure(|| receipt.retire_with(&mut observed));
            assert_eq!(usage, allocation_counter::AllocationInfo::default());
            assert_eq!(observed.operations, expected.operations);
            assert_eq!(observed.count, expected.count);
        }
    }
}
