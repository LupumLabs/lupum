use super::*;

#[derive(Debug, PartialEq, Eq)]
enum PoolError {
    Denied,
    Mismatch,
}

enum Slot {
    Booleans {
        requested: usize,
        values: Vec<bool>,
    },
    Events {
        requested: usize,
        values: Vec<Event>,
    },
    Packets {
        requested: usize,
        values: Vec<Packet>,
    },
}

impl Slot {
    fn new(request: Request, padding: usize) -> Self {
        fn backed<T>(length: usize, padding: usize) -> Vec<T> {
            let values = Heap::vector(length.checked_add(padding).unwrap()).unwrap();
            assert!(values.is_empty());
            assert!(values.capacity() >= length);
            values
        }
        match request {
            Request::Booleans(requested) => Self::Booleans {
                requested,
                values: backed(requested, padding),
            },
            Request::Events(requested) => Self::Events {
                requested,
                values: backed(requested, padding),
            },
            Request::Packets(requested) => Self::Packets {
                requested,
                values: backed(requested, padding),
            },
        }
    }

    fn request(&self) -> Request {
        match self {
            Self::Booleans { requested, .. } => Request::Booleans(*requested),
            Self::Events { requested, .. } => Request::Events(*requested),
            Self::Packets { requested, .. } => Request::Packets(*requested),
        }
    }

    fn buffers(&self, blocks: &mut Vec<Buffer>) {
        match self {
            Self::Booleans { values, .. } => buffer(blocks, BufferKind::Booleans, values),
            Self::Events { values, .. } => buffer(blocks, BufferKind::Events, values),
            Self::Packets { values, .. } => buffer(blocks, BufferKind::Packets, values),
        }
    }
}

// The pool moves owned buffers; its fixed bookkeeping has no heap allocation.
struct Pool {
    slots: [Option<Slot>; 6],
    consumed: usize,
    attempts: usize,
    deny: Option<usize>,
}

impl Pool {
    fn new(requests: &[Request], padding: usize, deny: Option<usize>) -> Self {
        assert!(requests.len() <= 6);
        Self {
            slots: core::array::from_fn(|index| {
                requests
                    .get(index)
                    .map(|request| Slot::new(*request, padding))
            }),
            consumed: 0,
            attempts: 0,
            deny,
        }
    }

    fn take(&mut self, request: Request) -> Result<Slot, PoolError> {
        self.attempts += 1;
        let slot = self
            .slots
            .get(self.consumed)
            .and_then(Option::as_ref)
            .ok_or(PoolError::Mismatch)?;
        if slot.request() != request {
            return Err(PoolError::Mismatch);
        }
        if self.deny == Some(self.consumed) {
            return Err(PoolError::Denied);
        }
        let storage = self.slots[self.consumed].take().unwrap();
        self.consumed += 1;
        Ok(storage)
    }

    fn buffers(&self) -> Vec<Buffer> {
        let mut blocks = Vec::new();
        for slot in self.slots.iter().flatten() {
            slot.buffers(&mut blocks);
        }
        blocks
    }
}

impl Reservation for Pool {
    type Error = PoolError;

    fn booleans(&mut self, length: usize) -> Result<Vec<bool>, Self::Error> {
        match self.take(Request::Booleans(length))? {
            Slot::Booleans { values, .. } => Ok(values),
            _ => unreachable!("the matched request fixes the storage type"),
        }
    }

    fn events(&mut self, length: usize) -> Result<Vec<Event>, Self::Error> {
        match self.take(Request::Events(length))? {
            Slot::Events { values, .. } => Ok(values),
            _ => unreachable!("the matched request fixes the storage type"),
        }
    }

    fn packets(&mut self, length: usize) -> Result<Vec<Packet>, Self::Error> {
        match self.take(Request::Packets(length))? {
            Slot::Packets { values, .. } => Ok(values),
            _ => unreachable!("the matched request fixes the storage type"),
        }
    }
}

fn plan(admission: &Admission) -> Vec<Request> {
    let mut requests = vec![
        Request::Booleans(admission.prefix_length),
        Request::Events(admission.event_count),
    ];
    if admission.refusal.is_some() || admission.step.kind != Kind::FaultAfterAppend {
        requests.extend([
            Request::Packets(1),
            Request::Booleans(admission.prefix_length),
            Request::Booleans(admission.prefix_length),
        ]);
    }
    requests.push(Request::Events(admission.trace_length));
    requests
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Allocation {
    address: usize,
    kind: BufferKind,
    capacity: usize,
    bytes: usize,
}

// Initialization changes length while preserving these allocation identities.
fn allocations(blocks: Vec<Buffer>) -> Vec<Allocation> {
    let blocks = distinct_buffers(blocks);
    for block in &blocks {
        let (width, alignment) = match block.kind {
            BufferKind::Booleans => (size_of::<bool>(), align_of::<bool>()),
            BufferKind::Events => (size_of::<Event>(), align_of::<Event>()),
            BufferKind::Packets => (size_of::<Packet>(), align_of::<Packet>()),
            BufferKind::States => (size_of::<State>(), align_of::<State>()),
            BufferKind::Leases => (size_of::<u64>(), align_of::<u64>()),
        };
        assert_eq!(block.address % alignment, 0);
        assert_eq!(block.capacity.checked_mul(width), Some(block.bytes));
        assert!(block.bytes <= isize::MAX as usize);
        assert!(block.address.checked_add(block.bytes).is_some());
    }
    for pair in blocks.windows(2) {
        assert!(pair[0].address + pair[0].bytes <= pair[1].address);
    }
    blocks
        .into_iter()
        .map(|block| Allocation {
            address: block.address,
            kind: block.kind,
            capacity: block.capacity,
            bytes: block.bytes,
        })
        .collect()
}

#[test]
fn prebacked_preparation_retains_capacity_even_for_zero_length_requests() {
    for padding in [0, 7] {
        let program = source(Kind::Append, Term::Constant(true), true);
        let (mut store, handle) = seeded(Vec::new(), 0, 0);
        let admitted = admit::<PoolError>(&store, &program, handle, &[true], ROOM).unwrap();
        assert_eq!(admitted.prefix_length, 0);
        let requests = plan(&admitted);
        assert_eq!(
            requests
                .iter()
                .filter(|r| **r == Request::Booleans(0))
                .count(),
            3
        );
        let mut pool = Pool::new(&requests, padding, None);
        let mut expected_backing = store_buffers(&store);
        expected_backing.extend(pool.buffers());
        let expected_backing = allocations(expected_backing);
        let mut reference = snapshot(&store);
        let expected = reference.run(&program, handle, &[true]).unwrap();
        let mut result = None;
        let usage = allocation_counter::measure(|| {
            result = Some(
                prepare(&mut store, &program, handle, &[true], ROOM, &mut pool)
                    .unwrap()
                    .commit(),
            );
        });
        assert_eq!(usage, allocation_counter::AllocationInfo::default());
        let receipt = result.unwrap();
        assert_eq!(pool.consumed, requests.len());
        assert!(pool.slots.iter().all(Option::is_none));
        assert_eq!(store, reference);
        assert_eq!(receipt.outcome(), &expected.0);
        assert_eq!(receipt.owner(), expected.1);
        let mut actual_backing = store_buffers(&store);
        receipt_buffers(&mut actual_backing, &receipt);
        assert_eq!(allocations(actual_backing), expected_backing);
    }
}

fn frame(store: &Store, first: &Receipt) -> Vec<Buffer> {
    let mut blocks = store_buffers(store);
    receipt_buffers(&mut blocks, first);
    blocks
}

#[test]
fn prebacked_preparation_conserves_the_actual_pool_through_success_denial_and_cancellation() {
    for kind in [
        Kind::Append,
        Kind::RefuseAfterAppend,
        Kind::FaultAfterAppend,
    ] {
        for allowance in [1, 2] {
            for length in [0, 3] {
                for padding in [0, 7] {
                    let first_source = source(Kind::Append, Term::Axis(0), true);
                    let tail_source = source(kind, Term::Axis(0), false);
                    let (mut store, handle) = seeded(vec![false; length], 0, allowance);
                    let first = commit_without_heap(
                        Prepared::new(&mut store, &first_source, handle, &[true], ROOM).unwrap(),
                    );
                    let next = first.owner().unwrap();
                    let before = snapshot(&store);
                    let first_data = first.outcome().clone();
                    let original = allocations(frame(&store, &first));
                    let admitted =
                        admit::<PoolError>(&store, &tail_source, next, &[false], ROOM).unwrap();
                    let requests = plan(&admitted);

                    for ordinal in 0..requests.len() {
                        let mut pool = Pool::new(&requests, padding, Some(ordinal));
                        let mut released = Vec::new();
                        let mut retained = Vec::new();
                        for (index, slot) in pool.slots.iter().enumerate() {
                            if let Some(slot) = slot {
                                slot.buffers(if index < ordinal {
                                    &mut released
                                } else {
                                    &mut retained
                                });
                            }
                        }
                        let bytes: usize = released.iter().map(|block| block.bytes).sum();
                        let usage = allocation_counter::measure(|| {
                            assert!(matches!(
                                prepare(&mut store, &tail_source, next, &[false], ROOM, &mut pool),
                                Err(PrepareError::Storage(PoolError::Denied))
                            ));
                        });
                        assert_eq!(usage.count_total, 0);
                        assert_eq!(usage.bytes_total, 0);
                        assert_eq!(usage.count_current, -(released.len() as i64));
                        assert_eq!(usage.bytes_current, -(bytes as i64));
                        assert_eq!(pool.consumed, ordinal);
                        assert_eq!(pool.attempts, ordinal + 1);
                        assert_eq!(allocations(pool.buffers()), allocations(retained));
                        assert_eq!(allocations(frame(&store, &first)), original);
                        assert_eq!(store, before);
                        assert_eq!(first.outcome(), &first_data);
                        assert_eq!(store.view(next), Ok(&before.resources[0]));

                        // A repeated denial preserves the usable suffix and advances only attempts.
                        let usage = allocation_counter::measure(|| {
                            assert!(matches!(
                                pool.take(requests[ordinal]),
                                Err(PoolError::Denied)
                            ));
                        });
                        assert_eq!(usage, allocation_counter::AllocationInfo::default());
                        assert_eq!(pool.consumed, ordinal);
                        assert_eq!(pool.attempts, ordinal + 2);
                        let residual = allocations(pool.buffers());
                        let residual_bytes: usize = residual.iter().map(|block| block.bytes).sum();
                        pool.deny = None;
                        let mut reclaimed: [Option<Slot>; 6] = core::array::from_fn(|_| None);
                        let usage = allocation_counter::measure(|| {
                            for (index, request) in
                                requests.iter().copied().enumerate().skip(ordinal)
                            {
                                reclaimed[index] = Some(match request {
                                    Request::Booleans(requested) => Slot::Booleans {
                                        requested,
                                        values: pool.booleans(requested).unwrap(),
                                    },
                                    Request::Events(requested) => Slot::Events {
                                        requested,
                                        values: pool.events(requested).unwrap(),
                                    },
                                    Request::Packets(requested) => Slot::Packets {
                                        requested,
                                        values: pool.packets(requested).unwrap(),
                                    },
                                });
                            }
                        });
                        assert_eq!(usage, allocation_counter::AllocationInfo::default());
                        assert_eq!(pool.consumed, requests.len());
                        assert_eq!(pool.attempts, requests.len() + 2);
                        let mut reclaimed_buffers = Vec::new();
                        for slot in reclaimed.iter().flatten() {
                            slot.buffers(&mut reclaimed_buffers);
                        }
                        assert_eq!(allocations(reclaimed_buffers), residual);
                        let usage = allocation_counter::measure(|| drop(reclaimed));
                        assert_eq!(usage.count_total, 0);
                        assert_eq!(usage.bytes_total, 0);
                        assert_eq!(usage.count_current, -(residual.len() as i64));
                        assert_eq!(usage.bytes_current, -(residual_bytes as i64));
                        let usage = allocation_counter::measure(|| drop(pool));
                        assert_eq!(usage, allocation_counter::AllocationInfo::default());
                        assert_eq!(allocations(frame(&store, &first)), original);
                        assert_eq!(store, before);
                        assert_eq!(first.outcome(), &first_data);
                    }

                    let mut pool = Pool::new(&requests, padding, None);
                    let supplied = pool.buffers();
                    let count = supplied.len();
                    let bytes: usize = supplied.iter().map(|block| block.bytes).sum();
                    let usage = allocation_counter::measure(|| {
                        drop(
                            prepare(&mut store, &tail_source, next, &[false], ROOM, &mut pool)
                                .unwrap(),
                        );
                    });
                    assert_eq!(usage.count_total, 0);
                    assert_eq!(usage.bytes_total, 0);
                    assert_eq!(usage.count_current, -(count as i64));
                    assert_eq!(usage.bytes_current, -(bytes as i64));
                    assert_eq!(pool.consumed, requests.len());
                    assert!(pool.slots.iter().all(Option::is_none));
                    assert_eq!(store, before);
                    assert_eq!(allocations(frame(&store, &first)), original);

                    let mut pool = Pool::new(&requests, padding, None);
                    let mut expected_backing = frame(&store, &first);
                    expected_backing.extend(pool.buffers());
                    let expected_backing = allocations(expected_backing);
                    let mut reference = snapshot(&store);
                    let expected = reference.run(&tail_source, next, &[false]).unwrap();
                    let mut second = None;
                    let usage = allocation_counter::measure(|| {
                        second = Some(
                            prepare(&mut store, &tail_source, next, &[false], ROOM, &mut pool)
                                .unwrap()
                                .commit(),
                        );
                    });
                    assert_eq!(usage, allocation_counter::AllocationInfo::default());
                    let second = second.unwrap();
                    assert_eq!(pool.consumed, requests.len());
                    assert!(pool.slots.iter().all(Option::is_none));
                    let mut actual_backing = frame(&store, &first);
                    receipt_buffers(&mut actual_backing, &second);
                    assert_eq!(allocations(actual_backing), expected_backing);
                    assert_eq!(store, reference);
                    assert_eq!(second.outcome(), &expected.0);
                    assert_eq!(second.owner(), expected.1);
                    assert_eq!(first.outcome(), &first_data);
                }
            }
        }
    }
}

#[test]
fn mismatched_pool_requests_preserve_and_release_the_residual_provider() {
    for mismatched in [Request::Events(0), Request::Booleans(9)] {
        let program = source(Kind::Append, Term::Axis(0), true);
        let (mut store, handle) = seeded(vec![false], 0, 2);
        let before = snapshot(&store);
        let original = allocations(store_buffers(&store));
        let mut pool = Pool::new(&[mismatched], 7, None);
        let residual = allocations(pool.buffers());
        let bytes: usize = residual.iter().map(|block| block.bytes).sum();
        let usage = allocation_counter::measure(|| {
            assert!(matches!(
                prepare(&mut store, &program, handle, &[true], ROOM, &mut pool),
                Err(PrepareError::Storage(PoolError::Mismatch))
            ));
        });
        assert_eq!(usage, allocation_counter::AllocationInfo::default());
        assert_eq!(pool.attempts, 1);
        assert_eq!(pool.consumed, 0);
        assert_eq!(allocations(pool.buffers()), residual);
        assert_eq!(store.view(handle), Ok(&before.resources[0]));
        let usage = allocation_counter::measure(|| drop(pool));
        assert_eq!(usage.count_total, 0);
        assert_eq!(usage.bytes_total, 0);
        assert_eq!(usage.count_current, -(residual.len() as i64));
        assert_eq!(usage.bytes_current, -(bytes as i64));
        assert_eq!(store, before);
        assert_eq!(allocations(store_buffers(&store)), original);
    }
}
