use super::*;
use crate::desc::Step;
use alloc::vec;
use core::hint::black_box;
use proptest::prelude::*;

mod backing;
mod bank;
mod fill;

const ROOM: Limits = Limits {
    prefix: 128,
    trace: 256,
};

fn source(kind: Kind, term: Term, tag: bool) -> Program {
    Program::new(1, vec![Step { kind, term, tag }]).unwrap()
}

fn seeded(prefix: Vec<bool>, epoch: u64, allowance: u64) -> (Store, Handle) {
    let mut store = Store::new().unwrap();
    let handle = store.allocate(allowance);
    store.resources[0].prefix = prefix;
    store.resources[0].epoch = epoch;
    store.trace.push(Event::Close { key: 7, written: 5 });
    (store, handle)
}

// Only tests duplicate a store, to compare both interpreters from identical data.
fn snapshot(store: &Store) -> Store {
    Store {
        identity: store.identity,
        resources: store.resources.clone(),
        leases: store.leases.clone(),
        trace: store.trace.clone(),
    }
}

fn commit_without_heap(prepared: Prepared<'_>) -> Receipt {
    let mut retained = None;
    let usage = allocation_counter::measure(|| {
        let receipt = black_box(prepared).commit();
        black_box(receipt.outcome());
        black_box(receipt.owner());
        retained = Some(black_box(receipt));
    });
    assert_eq!(usage, allocation_counter::AllocationInfo::default());
    retained.unwrap()
}

fn compare(
    prefix: Vec<bool>,
    epoch: u64,
    allowance: u64,
    kind: Kind,
    term: Term,
    bit: bool,
    tag: bool,
) {
    let program = source(kind, term, tag);
    let (mut actual, handle) = seeded(prefix, epoch, allowance);
    let mut reference = snapshot(&actual);
    let expected = reference.run(&program, handle, &[bit]).unwrap();
    let prepared = Prepared::new(&mut actual, &program, handle, &[bit], ROOM).unwrap();
    let receipt = commit_without_heap(prepared);
    assert_eq!(receipt.outcome(), &expected.0);
    assert_eq!(receipt.owner(), expected.1);
    assert_eq!(actual, reference);
    assert_eq!(actual.view(handle), Err(Refusal::Stale));
    assert_eq!(receipt.into_parts(), expected);
}

#[test]
fn every_primitive_outcome_matches_and_commits_without_heap_activity() {
    for kind in [
        Kind::Append,
        Kind::RefuseAfterAppend,
        Kind::FaultAfterAppend,
    ] {
        for (epoch, allowance) in [(0, 2), (9, 0), (u64::MAX, 3), (u64::MAX, 0)] {
            for prefix in [vec![], vec![false, true, false]] {
                for term in [Term::Axis(0), Term::Constant(false), Term::Constant(true)] {
                    for bit in [false, true] {
                        for tag in [false, true] {
                            compare(prefix.clone(), epoch, allowance, kind, term, bit, tag);
                        }
                    }
                }
            }
        }
    }
}

proptest! {
    #[test]
    fn complete_transition_correspondence(
        prefix in prop::collection::vec(any::<bool>(), 0..65),
        epoch in prop_oneof![any::<u64>(), Just(u64::MAX)],
        allowance in prop_oneof![any::<u64>(), Just(0)],
        kind in prop_oneof![Just(Kind::Append), Just(Kind::RefuseAfterAppend), Just(Kind::FaultAfterAppend)],
        term in prop_oneof![Just(Term::Axis(0)), any::<bool>().prop_map(Term::Constant)],
        bit in any::<bool>(),
        tag in any::<bool>(),
    ) {
        compare(prefix, epoch, allowance, kind, term, bit, tag);
    }
}

#[test]
fn the_last_epoch_and_lease_commit_without_wraparound() {
    for kind in [
        Kind::Append,
        Kind::RefuseAfterAppend,
        Kind::FaultAfterAppend,
    ] {
        let program = source(kind, Term::Axis(0), true);
        let (mut store, handle) = seeded(vec![false], u64::MAX - 1, 2);
        store.leases[0] = u64::MAX - 1;
        let handle = Handle {
            lease: u64::MAX - 1,
            ..handle
        };
        let mut reference = snapshot(&store);
        let expected = reference.run(&program, handle, &[true]).unwrap();
        let receipt = commit_without_heap(
            Prepared::new(&mut store, &program, handle, &[true], ROOM).unwrap(),
        );
        assert_eq!(store, reference);
        assert_eq!(store.resources[0].epoch, u64::MAX);
        assert_eq!(store.leases[0], u64::MAX);
        if let Some(next) = receipt.owner() {
            assert!(matches!(
                Prepared::new(&mut store, &program, next, &[true], ROOM),
                Err(PrepareError::Refused(Refusal::Exhausted))
            ));
            assert_eq!(store, reference);
        }
        assert_eq!(receipt.into_parts(), expected);
    }
}

struct FailAt {
    remaining: usize,
}

impl Reservation for FailAt {
    type Error = TryReserveError;

    fn booleans(&mut self, length: usize) -> Result<Vec<bool>, Self::Error> {
        self.vector(length)
    }

    fn events(&mut self, length: usize) -> Result<Vec<Event>, Self::Error> {
        self.vector(length)
    }

    fn packets(&mut self, length: usize) -> Result<Vec<Packet>, Self::Error> {
        self.vector(length)
    }
}

impl FailAt {
    fn vector<T>(&mut self, length: usize) -> Result<Vec<T>, TryReserveError> {
        if self.remaining == 0 {
            let error = Vec::<u8>::new().try_reserve_exact(usize::MAX).unwrap_err();
            Err(error)
        } else {
            self.remaining -= 1;
            Heap::vector(length)
        }
    }
}

#[test]
fn every_failed_reservation_preserves_the_handle_store_and_storage() {
    for kind in [
        Kind::Append,
        Kind::RefuseAfterAppend,
        Kind::FaultAfterAppend,
    ] {
        for allowance in [0, 1] {
            let program = source(kind, Term::Axis(0), true);
            let (mut store, handle) = seeded(vec![true], 1, allowance);
            let before = snapshot(&store);
            let reservations = if kind == Kind::FaultAfterAppend && allowance != 0 {
                3
            } else {
                6
            };
            for failure in 0..reservations {
                let mut storage = FailAt { remaining: failure };
                let usage = allocation_counter::measure(|| {
                    assert!(matches!(
                        prepare(&mut store, &program, handle, &[false], ROOM, &mut storage),
                        Err(PrepareError::Storage(_))
                    ));
                });
                assert_eq!(usage.count_current, 0);
                assert_eq!(usage.bytes_current, 0);
                assert_eq!(store, before);
                assert_eq!(store.view(handle), Ok(&before.resources[0]));
            }
            let prepared = prepare(
                &mut store,
                &program,
                handle,
                &[false],
                ROOM,
                &mut FailAt {
                    remaining: reservations,
                },
            )
            .unwrap();
            drop(prepared);
            assert_eq!(store, before);
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Request {
    Booleans(usize),
    Events(usize),
    Packets(usize),
}

struct Transcript {
    requests: [Option<(Request, Option<usize>)>; 6],
    count: usize,
    deny: Option<usize>,
}

impl Transcript {
    fn new(deny: Option<usize>) -> Self {
        Self {
            requests: [None; 6],
            count: 0,
            deny,
        }
    }

    fn vector<T>(&mut self, request: Request, length: usize) -> Result<Vec<T>, TryReserveError> {
        let index = self.count;
        self.count += 1;
        self.requests[index] = Some((request, None));
        if self.deny == Some(index) {
            return Err(Vec::<u8>::new().try_reserve_exact(usize::MAX).unwrap_err());
        }
        let values = Heap::vector(length)?;
        self.requests[index] = Some((request, Some(values.capacity())));
        Ok(values)
    }

    fn check(&self, expected: &[Request]) {
        assert_eq!(self.count, expected.len());
        for (index, expected) in expected.iter().enumerate() {
            let (actual, capacity) = self.requests[index].unwrap();
            assert_eq!(&actual, expected);
            if self.deny == Some(index) {
                assert_eq!(capacity, None);
            } else {
                let length = match actual {
                    Request::Booleans(n) | Request::Events(n) | Request::Packets(n) => n,
                };
                assert!(capacity.unwrap() >= length);
            }
        }
        assert!(self.requests[self.count..].iter().all(Option::is_none));
    }
}

impl Reservation for Transcript {
    type Error = TryReserveError;

    fn booleans(&mut self, length: usize) -> Result<Vec<bool>, Self::Error> {
        self.vector(Request::Booleans(length), length)
    }

    fn events(&mut self, length: usize) -> Result<Vec<Event>, Self::Error> {
        self.vector(Request::Events(length), length)
    }

    fn packets(&mut self, length: usize) -> Result<Vec<Packet>, Self::Error> {
        self.vector(Request::Packets(length), length)
    }
}

#[test]
fn reservation_profiles_include_zero_lengths_and_every_denied_request() {
    for kind in [
        Kind::Append,
        Kind::RefuseAfterAppend,
        Kind::FaultAfterAppend,
    ] {
        for length in [0, 3] {
            for (epoch, allowance) in [(2, 0), (u64::MAX, 2), (2, 2)] {
                let program = source(kind, Term::Axis(0), true);
                let (mut store, handle) = seeded(vec![false; length], epoch, allowance);
                let before = snapshot(&store);
                let mut reference = snapshot(&store);
                let (outcome, _) = reference.run(&program, handle, &[true]).unwrap();
                let resulting_prefix = reference.resources[0].prefix.len();
                let mut expected = vec![
                    Request::Booleans(resulting_prefix),
                    Request::Events(outcome.trace.len()),
                ];
                if outcome.tag != Tag::Fault {
                    expected.extend([
                        Request::Packets(1),
                        Request::Booleans(resulting_prefix),
                        Request::Booleans(resulting_prefix),
                    ]);
                }
                expected.push(Request::Events(reference.trace.len()));
                for denial in 0..expected.len() {
                    let mut provider = Transcript::new(Some(denial));
                    let usage = allocation_counter::measure(|| {
                        assert!(matches!(
                            prepare(&mut store, &program, handle, &[true], ROOM, &mut provider),
                            Err(PrepareError::Storage(_))
                        ));
                    });
                    provider.check(&expected[..=denial]);
                    assert_eq!(usage.count_current, 0);
                    assert_eq!(usage.bytes_current, 0);
                    assert_eq!(store, before);
                }
                let mut provider = Transcript::new(None);
                let mut receipt = None;
                let usage = allocation_counter::measure(|| {
                    receipt = Some(
                        prepare(&mut store, &program, handle, &[true], ROOM, &mut provider)
                            .unwrap()
                            .commit(),
                    );
                });
                provider.check(&expected);
                let (allocations, bytes) = provider.requests[..provider.count]
                    .iter()
                    .map(|entry| {
                        let (request, capacity) = entry.unwrap();
                        let capacity = capacity.unwrap();
                        let width = match request {
                            Request::Booleans(_) => size_of::<bool>(),
                            Request::Events(_) => size_of::<Event>(),
                            Request::Packets(_) => size_of::<Packet>(),
                        };
                        (usize::from(capacity != 0), capacity * width)
                    })
                    .fold((0, 0), |(count, bytes), (n, size)| {
                        (count + n, bytes + size)
                    });
                assert_eq!(usage.count_total as usize, allocations);
                assert_eq!(usage.bytes_total as usize, bytes);
                assert_eq!(usage.count_current, usage.count_total as i64);
                assert_eq!(usage.bytes_current, usage.bytes_total as i64);
                assert_eq!(store, reference);
                assert_eq!(receipt.unwrap().outcome(), &outcome);
            }
        }
    }
}

#[test]
fn dropping_preparation_keeps_authority_and_releases_all_prepared_storage() {
    let program = source(Kind::Append, Term::Axis(0), false);
    let (mut store, handle) = seeded(vec![true], 1, 2);
    let before = snapshot(&store);
    let usage = allocation_counter::measure(|| {
        drop(Prepared::new(&mut store, &program, handle, &[false], ROOM).unwrap());
    });
    assert_eq!(usage.count_current, 0);
    assert_eq!(usage.bytes_current, 0);
    assert_eq!(store, before);
    assert!(store.run(&program, handle, &[false]).is_ok());
}

#[test]
fn limits_use_the_actual_endpoint_and_cumulative_trace_before_reserving() {
    for (allowance, kind, prefix, trace) in [
        (0, Kind::FaultAfterAppend, 1, 2),
        (1, Kind::Append, 2, 2),
        (1, Kind::RefuseAfterAppend, 2, 3),
        (1, Kind::FaultAfterAppend, 2, 3),
    ] {
        let program = source(kind, Term::Axis(0), false);
        let (mut store, handle) = seeded(vec![true], 1, allowance);
        let before = snapshot(&store);
        let usage = allocation_counter::measure(|| {
            assert!(matches!(
                Prepared::new(
                    &mut store,
                    &program,
                    handle,
                    &[false],
                    Limits {
                        prefix: prefix - 1,
                        trace
                    }
                ),
                Err(PrepareError::PrefixLimit)
            ));
            assert!(matches!(
                Prepared::new(
                    &mut store,
                    &program,
                    handle,
                    &[false],
                    Limits {
                        prefix,
                        trace: trace - 1
                    }
                ),
                Err(PrepareError::TraceLimit)
            ));
        });
        assert_eq!(usage, allocation_counter::AllocationInfo::default());
        assert_eq!(store, before);
        let receipt = Prepared::new(
            &mut store,
            &program,
            handle,
            &[false],
            Limits { prefix, trace },
        )
        .unwrap()
        .commit();
        assert_eq!(store.resources[0].prefix.len(), prefix);
        assert_eq!(store.trace.len(), trace);
        drop(receipt);
    }
}

#[test]
fn admission_refusals_match_existing_priority_without_allocating() {
    let program = source(Kind::Append, Term::Axis(0), false);
    let (base, handle) = seeded(vec![], 0, 1);
    for (state, token, env, expected) in [
        (
            snapshot(&base),
            Handle {
                store: base.identity + 1,
                ..handle
            },
            &[][..],
            Refusal::Foreign,
        ),
        (
            snapshot(&base),
            Handle { lease: 1, ..handle },
            &[][..],
            Refusal::Stale,
        ),
        (
            snapshot(&base),
            handle,
            &[][..],
            Refusal::Run(RunError::Scope(ScopeError::Environment)),
        ),
        (
            {
                let mut s = snapshot(&base);
                s.resources[0].live = false;
                s
            },
            handle,
            &[][..],
            Refusal::Closed,
        ),
        (
            {
                let mut s = snapshot(&base);
                s.leases[0] = u64::MAX;
                s
            },
            Handle {
                lease: u64::MAX,
                ..handle
            },
            &[false][..],
            Refusal::Exhausted,
        ),
    ] {
        let mut store = state;
        let before = snapshot(&store);
        let usage = allocation_counter::measure(|| {
            assert!(
                matches!(Prepared::new(&mut store, &program, token, env, ROOM),
                Err(PrepareError::Refused(error)) if error == expected)
            );
        });
        assert_eq!(usage, allocation_counter::AllocationInfo::default());
        assert_eq!(store, before);
    }
}

#[test]
fn only_single_step_sources_are_admitted() {
    let (mut store, handle) = seeded(vec![], 0, 2);
    let before = snapshot(&store);
    for program in [
        Program::empty(1),
        Program::new(
            1,
            vec![Step::append(Term::Axis(0)), Step::append(Term::Last)],
        )
        .unwrap(),
    ] {
        assert!(matches!(
            Prepared::new(&mut store, &program, handle, &[true], ROOM),
            Err(PrepareError::StepCount)
        ));
        assert_eq!(store, before);
    }
}

#[test]
fn receipts_retain_actual_data_through_later_faults_without_reviving_authority() {
    let (mut store, handle) = seeded(vec![], 0, 3);
    let first_source = source(Kind::Append, Term::Axis(0), true);
    let first = commit_without_heap(
        Prepared::new(&mut store, &first_source, handle, &[true], ROOM).unwrap(),
    );
    let first_data = first.outcome().clone();
    let next = first.owner().unwrap();
    let fault_source = source(Kind::FaultAfterAppend, Term::Axis(0), false);
    let second = commit_without_heap(
        Prepared::new(&mut store, &fault_source, next, &[false], ROOM).unwrap(),
    );
    assert_eq!(first.outcome(), &first_data);
    assert_eq!(store.view(next), Err(Refusal::Stale));
    assert_eq!(second.owner(), None);
    assert_eq!(second.outcome().resource, None);
    assert_eq!(store.resources[0].prefix, [true, false]);
    assert_eq!(store.leases[0], 2);
}

#[test]
fn receipt_release_frees_displaced_buffers_and_leaks_nothing() {
    let usage = allocation_counter::measure(|| {
        let (mut store, handle) = seeded(vec![true], 1, 3);
        let program = source(Kind::Append, Term::Axis(0), true);
        let receipt = Prepared::new(&mut store, &program, handle, &[false], ROOM)
            .unwrap()
            .commit();
        let mut parts = None;
        let released = allocation_counter::measure(|| parts = Some(receipt.into_parts()));
        assert_eq!(released.count_total, 0);
        assert!(released.count_current < 0);
        black_box(parts);
    });
    assert_eq!(usage.count_current, 0);
    assert_eq!(usage.bytes_current, 0);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum BufferKind {
    Booleans,
    Events,
    Packets,
    States,
    Leases,
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Buffer {
    address: usize,
    kind: BufferKind,
    length: usize,
    capacity: usize,
    bytes: usize,
}

fn buffer<T>(blocks: &mut Vec<Buffer>, kind: BufferKind, value: &Vec<T>) {
    // Empty unbacked vectors can share dangling pointers.
    if value.capacity() != 0 {
        blocks.push(Buffer {
            address: value.as_ptr() as usize,
            kind,
            length: value.len(),
            capacity: value.capacity(),
            bytes: value.capacity() * core::mem::size_of::<T>(),
        });
    }
}

fn outcome_buffers(blocks: &mut Vec<Buffer>, outcome: &Outcome) {
    buffer(blocks, BufferKind::Packets, &outcome.history);
    for packet in &outcome.history {
        buffer(blocks, BufferKind::Booleans, &packet.view.prefix);
    }
    if let Some(resource) = &outcome.resource {
        buffer(blocks, BufferKind::Booleans, &resource.prefix);
    }
    buffer(blocks, BufferKind::Events, &outcome.trace);
}

fn store_buffers(store: &Store) -> Vec<Buffer> {
    let mut blocks = Vec::new();
    buffer(&mut blocks, BufferKind::States, &store.resources);
    buffer(&mut blocks, BufferKind::Leases, &store.leases);
    for state in &store.resources {
        buffer(&mut blocks, BufferKind::Booleans, &state.prefix);
    }
    buffer(&mut blocks, BufferKind::Events, &store.trace);
    blocks
}

fn prepared_buffers(value: &Prepared<'_>) -> Vec<Buffer> {
    let mut blocks = store_buffers(value.store);
    buffer(&mut blocks, BufferKind::Booleans, &value.state.prefix);
    buffer(&mut blocks, BufferKind::Events, &value.trace);
    outcome_buffers(&mut blocks, &value.outcome);
    blocks
}

fn receipt_buffers(blocks: &mut Vec<Buffer>, value: &Receipt) {
    buffer(blocks, BufferKind::Booleans, &value.retired_state.prefix);
    buffer(blocks, BufferKind::Events, &value.retired_trace);
    outcome_buffers(blocks, &value.outcome);
}

fn field_buffer<T>(kind: BufferKind, value: &Vec<T>) -> Option<Buffer> {
    let mut blocks = Vec::new();
    buffer(&mut blocks, kind, value);
    blocks.pop()
}

#[test]
fn commit_assigns_each_backing_to_its_original_field_without_heap_activity() {
    assert_eq!(
        field_buffer(BufferKind::Booleans, &Vec::<bool>::new()),
        None
    );
    let reserved = Vec::<bool>::with_capacity(7);
    let reserved = field_buffer(BufferKind::Booleans, &reserved).unwrap();
    assert_eq!(reserved.length, 0);
    assert!(reserved.capacity > 0);

    for kind in [Kind::Append, Kind::FaultAfterAppend] {
        let mut initial = Vec::with_capacity(17);
        initial.extend_from_slice(&[false, true]);
        let (mut store, handle) = seeded(initial, 0, 3);
        store.trace.reserve_exact(19);
        let frame = store.allocate(1);
        store.resources[frame.key].prefix = vec![true, false, true];
        let program = source(kind, Term::Constant(true), false);
        let prepared = Prepared::new(&mut store, &program, handle, &[true], ROOM).unwrap();

        let resources = field_buffer(BufferKind::States, &prepared.store.resources);
        let leases = field_buffer(BufferKind::Leases, &prepared.store.leases);
        let frame_prefix = field_buffer(
            BufferKind::Booleans,
            &prepared.store.resources[frame.key].prefix,
        );
        let retired_prefix = field_buffer(
            BufferKind::Booleans,
            &prepared.store.resources[handle.key].prefix,
        );
        let retired_trace = field_buffer(BufferKind::Events, &prepared.store.trace);
        let next_prefix = field_buffer(BufferKind::Booleans, &prepared.state.prefix);
        let next_trace = field_buffer(BufferKind::Events, &prepared.trace);
        let history = field_buffer(BufferKind::Packets, &prepared.outcome.history);
        let views: Vec<_> = prepared
            .outcome
            .history
            .iter()
            .map(|packet| field_buffer(BufferKind::Booleans, &packet.view.prefix))
            .collect();
        let resource = prepared
            .outcome
            .resource
            .as_ref()
            .and_then(|state| field_buffer(BufferKind::Booleans, &state.prefix));
        let outcome_trace = field_buffer(BufferKind::Events, &prepared.outcome.trace);
        if let Some(state) = &prepared.outcome.resource {
            assert_eq!(prepared.state.prefix, state.prefix);
            assert_ne!(
                next_prefix.as_ref().unwrap().address,
                resource.as_ref().unwrap().address
            );
        }

        let receipt = commit_without_heap(prepared);
        assert_eq!(
            field_buffer(BufferKind::States, &store.resources),
            resources
        );
        assert_eq!(field_buffer(BufferKind::Leases, &store.leases), leases);
        assert_eq!(
            field_buffer(BufferKind::Booleans, &store.resources[frame.key].prefix),
            frame_prefix
        );
        assert_eq!(
            field_buffer(BufferKind::Booleans, &store.resources[handle.key].prefix),
            next_prefix
        );
        assert_eq!(field_buffer(BufferKind::Events, &store.trace), next_trace);
        assert_eq!(
            field_buffer(BufferKind::Booleans, &receipt.retired_state.prefix),
            retired_prefix
        );
        assert_eq!(
            field_buffer(BufferKind::Events, &receipt.retired_trace),
            retired_trace
        );
        assert_eq!(
            field_buffer(BufferKind::Packets, &receipt.outcome.history),
            history
        );
        let returned_views: Vec<_> = receipt
            .outcome
            .history
            .iter()
            .map(|packet| field_buffer(BufferKind::Booleans, &packet.view.prefix))
            .collect();
        assert_eq!(returned_views, views);
        assert_eq!(
            receipt
                .outcome
                .resource
                .as_ref()
                .and_then(|state| field_buffer(BufferKind::Booleans, &state.prefix)),
            resource
        );
        assert_eq!(
            field_buffer(BufferKind::Events, &receipt.outcome.trace),
            outcome_trace
        );
    }
}

fn distinct_buffers(mut blocks: Vec<Buffer>) -> Vec<Buffer> {
    blocks.sort_unstable();
    assert!(
        blocks
            .windows(2)
            .all(|pair| pair[0].address != pair[1].address)
    );
    blocks
}

#[test]
fn commits_conserve_backing_with_two_receipts_and_release_only_displaced_buffers() {
    for kind in [
        Kind::Append,
        Kind::RefuseAfterAppend,
        Kind::FaultAfterAppend,
    ] {
        for allowance in [1, 2] {
            for length in [0, 3] {
                let mut initial = Vec::with_capacity(17);
                initial.resize(length, true);
                let (mut store, handle) = seeded(initial, 0, allowance);
                store.trace.reserve_exact(19);
                let frame = store.allocate(1);
                store.resources[frame.key].prefix = vec![false, true];
                let first_source = source(Kind::Append, Term::Axis(0), true);
                let prepared =
                    Prepared::new(&mut store, &first_source, handle, &[true], ROOM).unwrap();
                let before = distinct_buffers(prepared_buffers(&prepared));
                let first = commit_without_heap(prepared);
                let mut after = store_buffers(&store);
                receipt_buffers(&mut after, &first);
                assert_eq!(distinct_buffers(after), before);
                assert!(first.retired_state.prefix.capacity() > first.retired_state.prefix.len());
                assert!(first.retired_trace.capacity() > first.retired_trace.len());

                let tail_source = source(kind, Term::Axis(0), false);
                let prepared = Prepared::new(
                    &mut store,
                    &tail_source,
                    first.owner().unwrap(),
                    &[false],
                    ROOM,
                )
                .unwrap();
                let mut before = prepared_buffers(&prepared);
                receipt_buffers(&mut before, &first);
                let before = distinct_buffers(before);
                let second = commit_without_heap(prepared);
                let mut after = store_buffers(&store);
                receipt_buffers(&mut after, &second);
                receipt_buffers(&mut after, &first);
                assert_eq!(distinct_buffers(after), before);
                assert_eq!(store.view(frame).unwrap().prefix, [false, true]);

                let mut retired = Vec::new();
                buffer(
                    &mut retired,
                    BufferKind::Booleans,
                    &first.retired_state.prefix,
                );
                buffer(&mut retired, BufferKind::Events, &first.retired_trace);
                let released_bytes: usize = retired.iter().map(|block| block.bytes).sum();
                let expected: Vec<_> = before
                    .into_iter()
                    .filter(|block| !retired.contains(block))
                    .collect();
                let mut parts = None;
                let usage = allocation_counter::measure(|| parts = Some(first.into_parts()));
                assert_eq!(usage.count_total, 0);
                assert_eq!(usage.bytes_total, 0);
                assert_eq!(usage.count_current, -(retired.len() as i64));
                assert_eq!(usage.bytes_current, -(released_bytes as i64));
                let (first_outcome, _) = parts.unwrap();
                let mut after = store_buffers(&store);
                receipt_buffers(&mut after, &second);
                outcome_buffers(&mut after, &first_outcome);
                assert_eq!(distinct_buffers(after), expected);
            }
        }
    }
}

#[test]
fn a_failed_tail_preparation_preserves_the_first_receipt_and_current_authority() {
    let (mut store, handle) = seeded(vec![], 0, 3);
    let program = Program::new(0, vec![Step::append(Term::Constant(true))]).unwrap();
    let first =
        commit_without_heap(Prepared::new(&mut store, &program, handle, &[], ROOM).unwrap());
    let next = first.owner().unwrap();
    let first_data = first.outcome().clone();
    let before = snapshot(&store);
    assert!(matches!(
        prepare(
            &mut store,
            &program,
            next,
            &[],
            ROOM,
            &mut FailAt { remaining: 0 }
        ),
        Err(PrepareError::Storage(_))
    ));
    assert_eq!(store, before);
    assert_eq!(first.outcome(), &first_data);
    assert_eq!(
        store.view(next),
        first.outcome().resource.as_ref().ok_or(Refusal::Stale)
    );
    let tail = Prepared::new(&mut store, &program, next, &[], ROOM)
        .unwrap()
        .commit();
    assert_eq!(
        tail.outcome().resource.as_ref().unwrap().prefix,
        [true, true]
    );
}
