use super::*;
use proptest::prelude::*;
use vav::{assignment, boolean, owned, record};

mod family;

const ROOM: Limits = Limits {
    prefix: 128,
    trace: 256,
};

fn boolean(arity: usize, body: &str) -> boolean::Program {
    let inputs = (0..arity)
        .map(|i| format!("p{i}: ::core::primitive::bool"))
        .collect::<Vec<_>>()
        .join(", ");
    boolean::Program::parse(
        format!("fn value({inputs}) -> ::core::primitive::bool {{ {body} }}")
            .parse()
            .unwrap(),
    )
    .unwrap()
}

fn quotation(arity: usize, body: &str) -> boolean::Quotation {
    let term = boolean(arity, body).lower();
    let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
    boolean::Quotation::new(term, bytes).unwrap()
}

fn components(
    captures: usize,
    length: usize,
) -> (record::Program, record::continuation::Continuation) {
    let template = record::Program::new(
        assignment::Quotation::new(
            quotation(captures + 1, "p0"),
            assignment::Lengths {
                when_false: 0,
                when_true: length,
            },
        )
        .unwrap(),
        record::Body::value(boolean(captures + 1, "p0")).unwrap(),
    )
    .unwrap();
    let consumer =
        record::continuation::Continuation::new(false, quotation(2, "p0 && p1")).unwrap();
    (template, consumer)
}

fn raw(operations: &[owned::Operation], captures: usize, length: usize) -> source::Source {
    let tails = operations[1..]
        .iter()
        .map(|operation| {
            let (template, consumer) = components(captures, length);
            source::Tail::new(*operation, template, consumer)
        })
        .collect();
    source::Source {
        parameters: captures as u8,
        first: source::First {
            operation: operations[0],
            argument: owned::Pure::Constant(false),
        },
        tails,
    }
}

fn plan(operations: &[owned::Operation], captures: Vec<bool>, length: usize) -> Prepared {
    let program =
        source::Program::admit(raw(operations, captures.len(), length), operations.len()).unwrap();
    Prepared::new(program.capture(captures).unwrap()).unwrap()
}

fn stopped<E>(progress: Progress<'_, E>) -> Execution<'_> {
    match progress {
        Progress::Stopped(execution) => execution,
        _ => panic!("expected entered stop"),
    }
}

fn paused<E>(progress: Progress<'_, E>) -> (PrepareError<E>, Residual<'_>) {
    match progress {
        Progress::Paused { error, residual } => (error, residual),
        _ => panic!("expected preparation refusal"),
    }
}

fn seeded(prefix: &[bool], allowance: u64) -> (desc::Store, desc::Handle) {
    let mut store = desc::Store::new().unwrap();
    let mut owner = store.allocate(allowance + prefix.len() as u64);
    for bit in prefix {
        owner = store
            .run(&primitive(owned::Operation::Append, *bit), owner, &[])
            .unwrap()
            .1
            .unwrap();
    }
    (store, owner)
}

#[test]
fn three_stage_denial_resumes_without_replaying_prefix() {
    let values = vec![true, false];
    let captures = values.as_ptr();
    let plan = plan(&[owned::Operation::Append; 3], values, usize::MAX);
    assert_eq!(plan.source().captures().as_ptr(), captures);
    let (mut store, owner) = seeded(&[], 3);
    let (error, residual) = paused(
        plan.start(&mut store, owner, Limits { prefix: 1, ..ROOM })
            .unwrap(),
    );
    assert!(matches!(error, PrepareError::PrefixLimit));
    assert_eq!(residual.stage(), 1);
    assert_eq!(residual.receipt_count(), 1);
    assert!(std::ptr::eq(residual.prepared(), &plan));
    assert!(std::ptr::eq(residual.pending(), &plan.tails[0].when_true));
    let current = residual.attempted();
    assert_eq!(residual.receipt(0).unwrap().owner(), Some(current));
    assert_eq!(store.view(current).unwrap().prefix, [false]);
    let record = residual.record_for_tail(0).unwrap();
    assert!(std::ptr::eq(record.witness(), residual.receipt(0).unwrap()));
    assert_eq!(record.len(), usize::MAX);
    assert_eq!(record.get(usize::MAX - 1), Some(true));
    let pointer = residual.journal.slots.as_ptr();
    let capacity = residual.journal.slots.capacity();
    let pending = residual.pending() as *const desc::Program;
    let mut residual = residual;
    for _ in 0..3 {
        let (error, same) = paused(residual.resume(&mut store, Limits { prefix: 1, ..ROOM }));
        assert!(matches!(error, PrepareError::PrefixLimit));
        assert_eq!(same.pending() as *const _, pending);
        assert_eq!(same.attempted(), current);
        assert_eq!(same.stage(), 1);
        assert_eq!(same.receipt_count(), 1);
        assert_eq!(same.journal.slots.as_ptr(), pointer);
        assert_eq!(store.trace(), &[desc::Event::Write { key: 0, bit: false }]);
        residual = same;
    }
    let execution = stopped(residual.resume(&mut store, Limits { prefix: 3, ..ROOM }));
    assert_eq!(execution.stop(), Stop::Completed);
    assert_eq!(execution.stage(), 2);
    assert_eq!(execution.receipt_count(), 3);
    assert_eq!(execution.journal.slots.as_ptr(), pointer);
    assert_eq!(execution.journal.slots.capacity(), capacity);
    assert_eq!(
        store.view(execution.owner().unwrap()).unwrap().prefix,
        [false, true, false]
    );
    assert_eq!(
        store.trace(),
        &[
            desc::Event::Write { key: 0, bit: false },
            desc::Event::Write { key: 0, bit: true },
            desc::Event::Write { key: 0, bit: false }
        ]
    );
    assert_eq!(store.view(current), Err(desc::Refusal::Stale));
    assert_eq!(
        execution
            .receipt(0)
            .unwrap()
            .outcome()
            .resource
            .as_ref()
            .unwrap()
            .prefix,
        [false]
    );
    assert_eq!(
        execution
            .receipt(1)
            .unwrap()
            .outcome()
            .resource
            .as_ref()
            .unwrap()
            .prefix,
        [false, true]
    );
    assert_eq!(execution.prepared().source().captures(), [true, false]);
    assert!(execution.receipt(3).is_none());
    assert!(execution.receipt(usize::MAX).is_none());
}

#[test]
fn distinct_captured_tails_keep_the_selected_primitive_across_resume() {
    for values in [[true, false], [false, true]] {
        let tail = |condition, body| {
            source::Tail::new(
                owned::Operation::Append,
                record::Program::new(
                    assignment::Quotation::new(
                        quotation(3, condition),
                        assignment::Lengths {
                            when_false: 1,
                            when_true: 2,
                        },
                    )
                    .unwrap(),
                    record::Body::value(boolean(3, body)).unwrap(),
                )
                .unwrap(),
                record::continuation::Continuation::new(false, quotation(2, "p0 && p1")).unwrap(),
            )
        };
        let captured = values.to_vec();
        let backing = captured.as_ptr();
        let plan = Prepared::new(
            source::Program::admit(
                source::Source {
                    parameters: 2,
                    first: source::First {
                        operation: owned::Operation::Append,
                        argument: owned::Pure::Constant(false),
                    },
                    tails: vec![tail("p1", "p2"), tail("p2", "p1")],
                },
                3,
            )
            .unwrap()
            .capture(captured)
            .unwrap(),
        )
        .unwrap();
        let (mut store, owner) = seeded(&[], 3);
        let (error, residual) = paused(
            plan.start(&mut store, owner, Limits { prefix: 1, ..ROOM })
                .unwrap(),
        );
        assert!(matches!(error, PrepareError::PrefixLimit));
        assert_eq!(residual.stage(), 1);
        assert_eq!(residual.receipt_count(), 1);
        assert_eq!(residual.prepared().source().captures(), values);
        assert_eq!(residual.prepared().source().captures().as_ptr(), backing);
        let first = residual.record_for_tail(0).unwrap();
        assert_eq!(first.len(), if values[0] { 2 } else { 1 });
        assert_eq!(first.get(0), Some(values[1]));
        let expected = if values[1] {
            &plan.tails[0].when_true
        } else {
            &plan.tails[0].when_false
        };
        assert!(std::ptr::eq(residual.pending(), expected));
        let current = residual.attempted();
        let other = store.allocate(1);
        let other = store
            .run(&primitive(owned::Operation::Append, true), other, &[])
            .unwrap()
            .1
            .unwrap();
        let frame = store.view(other).unwrap().clone();
        let (error, residual) = paused(residual.resume(&mut store, Limits { prefix: 1, ..ROOM }));
        assert!(matches!(error, PrepareError::PrefixLimit));
        assert_eq!(residual.attempted(), current);
        assert!(std::ptr::eq(residual.pending(), expected));
        let execution = stopped(residual.resume(&mut store, ROOM));
        assert_eq!(execution.stop(), Stop::Completed);
        assert_eq!(execution.receipt_count(), 3);
        assert_eq!(execution.prepared().source().captures().as_ptr(), backing);
        assert_eq!(
            store.view(execution.owner().unwrap()).unwrap().prefix,
            [false, values[1], values[0]]
        );
        let second = execution.record_for_tail(1).unwrap();
        assert_eq!(second.len(), if values[1] { 2 } else { 1 });
        assert_eq!(second.get(0), Some(values[0]));
        assert_eq!(store.view(other).unwrap(), &frame);
        for (index, bit) in [false, values[1], values[0]].into_iter().enumerate() {
            assert_eq!(
                execution.receipt(index).unwrap().outcome().trace,
                [desc::Event::Write { key: 0, bit }]
            );
        }
    }
}

#[test]
fn wrong_store_refusal_retains_residual_for_original_store() {
    let plan = plan(&[owned::Operation::Append; 3], vec![], 1);
    let (mut store, owner) = seeded(&[], 3);
    let (_, residual) = paused(
        plan.start(&mut store, owner, Limits { prefix: 1, ..ROOM })
            .unwrap(),
    );
    let original = residual.attempted();
    let pending = residual.pending() as *const _;
    let (mut foreign, foreign_owner) = seeded(&[true], 7);
    let before = foreign.view(foreign_owner).unwrap().clone();
    let trace = foreign.trace().to_vec();
    let (error, residual) = paused(residual.resume(&mut foreign, ROOM));
    assert!(matches!(
        error,
        PrepareError::Refused(desc::Refusal::Foreign)
    ));
    assert_eq!(foreign.view(foreign_owner).unwrap(), &before);
    assert_eq!(foreign.trace(), trace);
    assert_eq!(residual.attempted(), original);
    assert_eq!(residual.pending() as *const _, pending);
    assert_eq!(residual.stage(), 1);
    assert_eq!(residual.receipt_count(), 1);
    let execution = stopped(residual.resume(&mut store, ROOM));
    assert_eq!(
        store.view(execution.owner().unwrap()).unwrap().prefix,
        [false, true, false]
    );
    assert_eq!(foreign.view(foreign_owner).unwrap(), &before);
}

#[test]
fn refusal_retains_selected_primitive_after_store_changes() {
    let plan = plan(&[owned::Operation::Append; 3], vec![], 1);
    let (mut store, owner) = seeded(&[], 5);
    let (_, residual) = paused(
        plan.start(&mut store, owner, Limits { prefix: 1, ..ROOM })
            .unwrap(),
    );
    let alias = residual.attempted();
    let pending = residual.pending() as *const _;
    assert!(std::ptr::eq(residual.pending(), &plan.tails[0].when_true));
    let renewed = store
        .run(&primitive(owned::Operation::Append, false), alias, &[])
        .unwrap()
        .1
        .unwrap();
    assert_eq!(store.view(renewed).unwrap().prefix, [false, false]);
    let before = store.view(renewed).unwrap().clone();
    let trace = store.trace().to_vec();
    let mut residual = residual;
    for _ in 0..2 {
        let (error, same) = paused(residual.resume(&mut store, ROOM));
        assert!(matches!(error, PrepareError::Refused(desc::Refusal::Stale)));
        assert_eq!(same.attempted(), alias);
        assert_eq!(same.pending() as *const _, pending);
        assert_eq!(
            same.receipt(0)
                .unwrap()
                .outcome()
                .resource
                .as_ref()
                .unwrap()
                .prefix,
            [false]
        );
        assert_eq!(store.view(renewed).unwrap(), &before);
        assert_eq!(store.trace(), trace);
        residual = same;
    }
    drop(residual);
    assert_eq!(store.view(renewed).unwrap(), &before);
}

#[test]
fn interleaved_owner_progress_uses_each_actual_trace_baseline() {
    let plan = plan(&[owned::Operation::Append; 3], vec![], 1);
    let (mut store, owner) = seeded(&[], 3);
    let (_, residual) = paused(
        plan.start(&mut store, owner, Limits { prefix: 1, ..ROOM })
            .unwrap(),
    );
    let pending = residual.pending() as *const _;
    let other = store.allocate(2);
    let other = store
        .run(&primitive(owned::Operation::Append, true), other, &[])
        .unwrap()
        .1
        .unwrap();
    let frame = store.view(other).unwrap().clone();
    let trace = store.trace().to_vec();
    let (error, residual) = paused(residual.resume(&mut store, Limits { trace: 2, ..ROOM }));
    assert!(matches!(error, PrepareError::TraceLimit));
    assert_eq!(store.trace(), trace);
    assert_eq!(residual.pending() as *const _, pending);
    let execution = stopped(residual.resume(&mut store, Limits { trace: 4, ..ROOM }));
    assert_eq!(store.view(other).unwrap(), &frame);
    assert_eq!(
        store.view(execution.owner().unwrap()).unwrap().prefix,
        [false, true, false]
    );
    assert_eq!(
        store.trace(),
        &[
            desc::Event::Write { key: 0, bit: false },
            desc::Event::Write { key: 1, bit: true },
            desc::Event::Write { key: 0, bit: true },
            desc::Event::Write { key: 0, bit: false }
        ]
    );
    assert_eq!(execution.receipt_count(), 3);
    for (index, bit) in [false, true, false].into_iter().enumerate() {
        assert_eq!(
            execution.receipt(index).unwrap().outcome().trace,
            [desc::Event::Write { key: 0, bit }]
        );
    }
}

#[test]
fn entered_refusal_and_fault_stop_without_running_the_next_tail() {
    for (operation, stop, tag) in [
        (
            owned::Operation::RefuseAfterAppend,
            Stop::Refused,
            desc::Tag::Refusal,
        ),
        (
            owned::Operation::FaultAfterAppend,
            Stop::Faulted,
            desc::Tag::Fault,
        ),
    ] {
        let plan = plan(
            &[
                owned::Operation::Append,
                operation,
                owned::Operation::Append,
            ],
            vec![],
            1,
        );
        let (mut store, owner) = seeded(&[], 3);
        let execution = stopped(plan.start(&mut store, owner, ROOM).unwrap());
        assert_eq!(execution.stop(), stop);
        assert_eq!(execution.stage(), 1);
        assert_eq!(execution.receipt_count(), 2);
        assert_eq!(execution.last().outcome().tag, tag);
        assert_eq!(
            store.trace()[..2],
            [
                desc::Event::Write { key: 0, bit: false },
                desc::Event::Write { key: 0, bit: true }
            ]
        );
        assert_eq!(store.trace().len(), 3);
        assert!(execution.record_for_tail(0).is_some());
        assert!(execution.record_for_tail(1).is_none());
        match stop {
            Stop::Refused => {
                let current = execution.owner().unwrap();
                assert_eq!(store.view(current).unwrap().prefix, [false, true]);
                assert_eq!(store.trace()[2], desc::Event::RefuseDomain);
                drop(execution);
                assert!(store.view(current).is_ok());
            }
            Stop::Faulted => {
                assert!(execution.owner().is_none());
                assert!(execution.last().owner().is_none());
                assert!(execution.last().outcome().resource.is_none());
                assert_eq!(store.trace()[2], desc::Event::Fault);
            }
            _ => unreachable!(),
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Denial {
    Storage,
    StepCount,
    Prefix,
    Trace,
    Refused(desc::Refusal),
}

struct Deny {
    at: usize,
    calls: usize,
    kind: Denial,
}

impl Invoker for Deny {
    type Error = usize;
    fn invoke(
        &mut self,
        store: &mut desc::Store,
        program: &desc::Program,
        owner: desc::Handle,
        limits: Limits,
    ) -> Result<Receipt, PrepareError<usize>> {
        self.calls += 1;
        if self.calls == self.at {
            return Err(match self.kind {
                Denial::Storage => PrepareError::Storage(self.calls),
                Denial::StepCount => PrepareError::StepCount,
                Denial::Prefix => PrepareError::PrefixLimit,
                Denial::Trace => PrepareError::TraceLimit,
                Denial::Refused(reason) => PrepareError::Refused(reason),
            });
        }
        Ok(Native
            .invoke(store, program, owner, limits)
            .expect("the actual admitted native call fits"))
    }
}

#[test]
fn every_stage_and_returning_error_preserves_the_unfinished_cut() {
    let plan = plan(&[owned::Operation::Append; 4], vec![true], 1);
    for kind in [
        Denial::Storage,
        Denial::StepCount,
        Denial::Prefix,
        Denial::Trace,
        Denial::Refused(desc::Refusal::Foreign),
        Denial::Refused(desc::Refusal::Stale),
        Denial::Refused(desc::Refusal::Closed),
        Denial::Refused(desc::Refusal::Exhausted),
        Denial::Refused(desc::Refusal::Run(desc::RunError::Closed)),
        Denial::Refused(desc::Refusal::Run(desc::RunError::Scope(
            desc::ScopeError::Axis,
        ))),
        Denial::Refused(desc::Refusal::Run(desc::RunError::Scope(
            desc::ScopeError::Dependent,
        ))),
        Denial::Refused(desc::Refusal::Run(desc::RunError::Scope(
            desc::ScopeError::Substitution,
        ))),
        Denial::Refused(desc::Refusal::Run(desc::RunError::Scope(
            desc::ScopeError::Environment,
        ))),
    ] {
        for stage in 0..4 {
            let (mut store, owner) = seeded(&[], 4);
            let frame = store.allocate(9);
            let frame_state = store.view(frame).unwrap().clone();
            let mut invoker = Deny {
                at: stage + 1,
                calls: 0,
                kind,
            };
            let (error, residual) = paused(
                plan.start_with(&mut store, owner, ROOM, &mut invoker)
                    .unwrap(),
            );
            match (kind, error) {
                (Denial::Storage, PrepareError::Storage(call)) => assert_eq!(call, stage + 1),
                (Denial::StepCount, PrepareError::StepCount)
                | (Denial::Prefix, PrepareError::PrefixLimit)
                | (Denial::Trace, PrepareError::TraceLimit) => {}
                (Denial::Refused(expected), PrepareError::Refused(actual)) => {
                    assert_eq!(actual, expected)
                }
                _ => panic!("the driver must preserve the actual typed error"),
            }
            assert_eq!(residual.stage(), stage);
            assert_eq!(residual.receipt_count(), stage);
            assert_eq!(store.trace().len(), stage);
            assert_eq!(
                store.view(residual.attempted()).unwrap().prefix.len(),
                stage
            );
            assert_eq!(invoker.calls, stage + 1);
            assert_eq!(store.view(frame).unwrap(), &frame_state);
            assert!(residual.journal.slots[..stage].iter().all(Option::is_some));
            assert!(residual.journal.slots[stage..].iter().all(Option::is_none));
            let pointer = residual.journal.slots.as_ptr();
            let execution = stopped(residual.resume_with(&mut store, ROOM, &mut invoker));
            assert_eq!(execution.stop(), Stop::Completed);
            assert_eq!(execution.receipt_count(), 4);
            assert_eq!(execution.journal.slots.as_ptr(), pointer);
            assert_eq!(store.trace().len(), 4);
            assert_eq!(invoker.calls, 5);
            assert_eq!(store.view(frame).unwrap(), &frame_state);
        }
    }
}

#[test]
fn first_call_pause_and_single_call_completion_keep_eight_inputs() {
    let raw = source::Source {
        parameters: 8,
        first: source::First {
            operation: owned::Operation::Append,
            argument: owned::Pure::Parameter(7),
        },
        tails: vec![],
    };
    let plan = Prepared::new(
        source::Program::admit(raw, 1)
            .unwrap()
            .capture(vec![true; 8])
            .unwrap(),
    )
    .unwrap();
    let (mut store, owner) = seeded(&[], 1);
    let (error, residual) = paused(
        plan.start(&mut store, owner, Limits { prefix: 0, ..ROOM })
            .unwrap(),
    );
    assert!(matches!(error, PrepareError::PrefixLimit));
    assert_eq!(residual.stage(), 0);
    assert_eq!(residual.receipt_count(), 0);
    assert!(residual.receipt(0).is_none());
    assert_eq!(residual.attempted(), owner);
    let execution = stopped(residual.resume(&mut store, ROOM));
    assert_eq!(execution.stage(), 0);
    assert_eq!(execution.stop(), Stop::Completed);
    assert_eq!(execution.receipt_count(), 1);
    assert_eq!(
        store.view(execution.owner().unwrap()).unwrap().prefix,
        [true]
    );
    assert!(execution.record_for_tail(0).is_none());
}

#[test]
fn actual_journal_overflow_is_a_pre_entry_storage_error() {
    assert!(Journal::new(usize::MAX).is_err());
    let empty = Journal::new(0).unwrap();
    assert_eq!(empty.filled, 0);
    assert!(empty.receipt(usize::MAX).is_none());
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Buffer {
    Alternatives,
    Receipts,
}

struct Construction {
    deny: Option<Buffer>,
    calls: Vec<(Buffer, usize)>,
}

impl Construction {
    fn denial(&mut self, buffer: Buffer, count: usize) -> Result<(), TryReserveError> {
        self.calls.push((buffer, count));
        if self.deny == Some(buffer) {
            self.deny = None;
            return Vec::<Option<Receipt>>::new().try_reserve_exact(usize::MAX);
        }
        Ok(())
    }
}

impl Storage for Construction {
    fn alternatives(&mut self, count: usize) -> Result<Vec<Alternatives>, TryReserveError> {
        self.denial(Buffer::Alternatives, count)?;
        Heap.alternatives(count)
    }

    fn receipts(&mut self, count: usize) -> Result<Vec<Option<Receipt>>, TryReserveError> {
        self.denial(Buffer::Receipts, count)?;
        Heap.receipts(count)
    }
}

#[test]
fn both_construction_denials_retain_the_actual_source_and_pre_entry_store() {
    for buffer in [Buffer::Alternatives, Buffer::Receipts] {
        let mut slot = Some(plan(&[owned::Operation::Append], vec![true], 1));
        let old = slot.as_ref().unwrap().source().captures().as_ptr();
        let submitted = raw(&[owned::Operation::Append; 3], 0, 1);
        let tails = submitted.tails.as_ptr();
        let (mut store, owner) = seeded(&[true], 3);
        let frame = store.allocate(17);
        let initial = store.view(owner).unwrap().clone();
        let initial_frame = store.view(frame).unwrap().clone();
        let trace = store.trace().to_vec();
        let mut storage = Construction {
            deny: Some(buffer),
            calls: vec![],
        };
        match sequence_caller_with(
            submitted,
            3,
            vec![],
            &mut slot,
            &mut store,
            owner,
            ROOM,
            &mut storage,
            &mut Native,
        ) {
            Err(CallerError::Preparation(error)) => {
                assert_eq!(buffer, Buffer::Alternatives);
                assert!(std::error::Error::source(&error).is_some());
                let (_, source) = error.into_parts();
                assert_eq!(source.program().source().tails.as_ptr(), tails);
                assert_eq!(slot.as_ref().unwrap().source().captures().as_ptr(), old);
                assert_eq!(store.view(owner).unwrap(), &initial);
                assert_eq!(store.view(frame).unwrap(), &initial_frame);
                assert_eq!(store.trace(), trace);
                let prepared = Prepared::new_with(source, &mut storage).unwrap();
                let execution = stopped(
                    prepared
                        .start_backed(&mut store, owner, ROOM, &mut storage, &mut Native)
                        .unwrap(),
                );
                assert_eq!(execution.receipt_count(), 3);
            }
            Err(CallerError::Start(error)) => {
                assert_eq!(buffer, Buffer::Receipts);
                assert!(std::error::Error::source(&error).is_some());
                let (_, prepared, attempted) = error.into_parts();
                assert_eq!(attempted, owner);
                assert_eq!(prepared.source().program().source().tails.as_ptr(), tails);
                assert_eq!(store.view(owner).unwrap(), &initial);
                assert_eq!(store.view(frame).unwrap(), &initial_frame);
                assert_eq!(store.trace(), trace);
                let execution = stopped(
                    prepared
                        .start_backed(&mut store, attempted, ROOM, &mut storage, &mut Native)
                        .unwrap(),
                );
                assert_eq!(execution.receipt_count(), 3);
            }
            _ => panic!("each actual construction error must retain its distinct retry inputs"),
        }
        assert_eq!(storage.deny, None);
        assert_eq!(storage.calls.last(), Some(&(Buffer::Receipts, 3)));
        assert_eq!(store.view(frame).unwrap(), &initial_frame);
        assert_eq!(store.trace().len(), trace.len() + 3);
    }
}

#[test]
fn suffix_journal_reservation_can_retry_without_reentering_the_prefix() {
    use owned::Operation::Append;

    let prepare = |operations: &[owned::Operation], capture| {
        let mut source = raw(operations, 1, 1);
        source.first.argument = owned::Pure::Parameter(0);
        let admitted = source::Program::admit(source, operations.len()).unwrap();
        Prepared::new(admitted.capture(vec![capture]).unwrap()).unwrap()
    };
    let suffixes = [false, true].map(|bit| prepare(&[Append], bit));
    for bit in [false, true] {
        let prefix = prepare(&[Append; 2], bit);
        let (mut store, owner) = seeded(&[], 3);
        let mut invoker = Deny {
            at: usize::MAX,
            calls: 0,
            kind: Denial::Storage,
        };
        let first_two = stopped(
            prefix
                .start_with(&mut store, owner, ROOM, &mut invoker)
                .unwrap(),
        );
        assert_eq!(first_two.stop(), Stop::Completed);
        assert_eq!(first_two.receipt_count(), 2);
        let record = first_two.record_for_tail(0).unwrap();
        let earlier = record.witness();
        assert!(std::ptr::eq(earlier, first_two.receipt(0).unwrap()));
        let latest = first_two.receipt(1).unwrap();
        let earlier_snapshot = earlier.outcome().resource.as_ref().unwrap();
        assert_eq!(earlier_snapshot.prefix, [bit]);
        let earlier_outcome = earlier.outcome().clone();
        let latest_owner = first_two.owner().unwrap();
        assert_eq!(latest.owner(), Some(latest_owner));
        assert_eq!(
            store.view(earlier.owner().unwrap()),
            Err(desc::Refusal::Stale)
        );
        let state = store.view(latest_owner).unwrap().clone();
        assert_eq!(state.prefix, [bit, true]);
        let write = |bit| desc::Event::Write {
            key: state.key,
            bit,
        };
        let prefix_writes = [write(bit), write(true)];
        let check_prefix = || {
            let record = first_two.record_for_tail(0).unwrap();
            assert!(std::ptr::eq(record.witness(), earlier));
            assert_eq!(record.witness().outcome(), &earlier_outcome);
        };
        check_prefix();
        assert_eq!(store.trace(), prefix_writes);
        assert_eq!(invoker.calls, 2);

        let selected = !*earlier_snapshot.prefix.last().unwrap();
        let latest_snapshot = latest.outcome().resource.as_ref().unwrap();
        assert_eq!(selected != !*latest_snapshot.prefix.last().unwrap(), !bit);
        let suffix = &suffixes[usize::from(selected)];
        let (mut prepared, mut attempted) = (suffix, latest_owner);
        let mut storage = Construction {
            deny: None,
            calls: vec![],
        };
        for _ in 0..2 {
            storage.deny = Some(Buffer::Receipts);
            let Err(error) =
                prepared.start_backed(&mut store, attempted, ROOM, &mut storage, &mut invoker)
            else {
                panic!("suffix journal reservation must fail before invocation");
            };
            assert!(std::error::Error::source(&error).is_some());
            (_, prepared, attempted) = error.into_parts();
            assert!(std::ptr::eq(prepared, suffix));
            assert_eq!(attempted, latest_owner);
            assert_eq!(invoker.calls, 2);
            assert_eq!(store.trace(), prefix_writes);
            assert_eq!(store.view(latest_owner).unwrap(), &state);
            check_prefix();
        }

        let third = stopped(
            prepared
                .start_backed(&mut store, attempted, ROOM, &mut storage, &mut invoker)
                .unwrap(),
        );
        assert_eq!(storage.calls, [(Buffer::Receipts, 1); 3]);
        assert_eq!(third.stop(), Stop::Completed);
        assert_eq!(third.receipt_count(), 1);
        let receipt = third.receipt(0).unwrap();
        assert!(std::ptr::eq(receipt, third.last()));
        assert_eq!(
            receipt.outcome().resource.as_ref().unwrap().prefix,
            [bit, true, selected]
        );
        assert_eq!(store.trace(), [write(bit), write(true), write(selected)]);
        assert_eq!(invoker.calls, 3);
        assert_eq!(store.view(latest_owner), Err(desc::Refusal::Stale));
        check_prefix();
    }
}

#[test]
fn journal_reservation_layout_changes_which_native_appends_commit() {
    use owned::Operation::Append;

    #[derive(Clone)]
    struct JournalQuota {
        grants: usize,
        slots: usize,
        per_journal: usize,
        requests: Vec<usize>,
    }

    impl Storage for JournalQuota {
        fn alternatives(&mut self, count: usize) -> Result<Vec<Alternatives>, TryReserveError> {
            Heap.alternatives(count)
        }

        fn receipts(&mut self, count: usize) -> Result<Vec<Option<Receipt>>, TryReserveError> {
            self.requests.push(count);
            if self.grants == 0 || count > self.slots || count > self.per_journal {
                return Err(Vec::<Option<Receipt>>::new()
                    .try_reserve_exact(usize::MAX)
                    .unwrap_err());
            }
            let slots = Heap.receipts(count)?;
            self.grants -= 1;
            self.slots -= count;
            Ok(slots)
        }
    }

    // A zero-width record selects the same false operand as each first call.
    let fused = plan(&[Append; 3], vec![], 0);
    let prefix = plan(&[Append; 2], vec![], 0);
    let suffix = plan(&[Append], vec![], 0);
    let layouts: [(&[&Prepared], &[usize]); 2] =
        [(&[&fused], &[3]), (&[&prefix, &suffix], &[2, 1])];
    let generous = JournalQuota {
        grants: 2,
        slots: 3,
        per_journal: 3,
        requests: vec![],
    };
    let one_grant = JournalQuota {
        grants: 1,
        ..generous.clone()
    };
    let cap_two = JournalQuota {
        per_journal: 2,
        ..generous.clone()
    };

    for (policy, quota, expected) in [
        ("both layouts fit", generous, [(true, 3), (true, 3)]),
        ("one grant", one_grant, [(true, 3), (false, 2)]),
        ("three slots with cap two", cap_two, [(false, 0), (true, 3)]),
    ] {
        for ((segments, requests), (complete, entered)) in layouts.into_iter().zip(expected) {
            let mut storage = quota.clone();
            let (mut store, mut owner) = seeded(&[], 3);
            let key = store.view(owner).unwrap().key;
            let mut invoker = Deny {
                at: usize::MAX,
                calls: 0,
                kind: Denial::Storage,
            };
            let mut executions = Vec::new();
            let mut reservation_denied = false;
            for segment in segments {
                match segment.start_backed(&mut store, owner, ROOM, &mut storage, &mut invoker) {
                    Ok(progress) => {
                        let execution = stopped(progress);
                        assert_eq!(execution.stop(), Stop::Completed);
                        owner = execution.owner().unwrap();
                        executions.push(execution);
                    }
                    Err(error) => {
                        let (_, prepared, attempted) = error.into_parts();
                        assert!(std::ptr::eq(prepared, *segment));
                        assert_eq!(attempted, owner);
                        reservation_denied = true;
                        break;
                    }
                }
            }

            assert_eq!(reservation_denied, !complete, "{policy} with {requests:?}");
            assert_eq!(storage.requests, requests, "{policy}");
            assert_eq!(invoker.calls, entered, "{policy} with {requests:?}");
            let retained: Vec<_> = executions.iter().map(Execution::receipt_count).collect();
            assert_eq!(
                retained,
                requests[..requests.len() - usize::from(reservation_denied)]
            );
            assert_eq!(store.view(owner).unwrap().prefix, vec![false; entered]);
            assert_eq!(
                store.trace(),
                vec![desc::Event::Write { key, bit: false }; entered]
            );
        }
    }
}

#[test]
fn legacy_inline_lifecycle_and_allocation_behavior_are_preserved() {
    let (template, consumer) = components(0, 1);
    let old = super::super::Prepared::new(
        owned::continuation::Program::new(
            owned::Operation::Append,
            owned::Pure::Constant(false),
            template,
            consumer,
            owned::Operation::Append,
        )
        .unwrap()
        .capture(vec![])
        .unwrap(),
    );
    let new = plan(&[owned::Operation::Append; 2], vec![], 1);
    let (mut old_store, old_owner) = seeded(&[], 2);
    let (mut new_store, new_owner) = seeded(&[], 2);
    let mut old_result = None;
    let old_usage = allocation_counter::measure(|| {
        old_result = Some(old.run_protected(&mut old_store, old_owner, ROOM));
    });
    let old_result = old_result.unwrap();
    let mut new_result = None;
    let new_usage = allocation_counter::measure(|| {
        new_result = Some(new.start(&mut new_store, new_owner, ROOM).unwrap());
    });
    let new_result = stopped(new_result.unwrap());
    assert_eq!(new_usage.count_total, old_usage.count_total + 1);
    assert_eq!(new_usage.count_current, new_usage.count_total as i64);
    assert_eq!(old_usage.count_current, old_usage.count_total as i64);
    assert_eq!(new_store.trace(), old_store.trace());
    let super::super::protected::Outcome::Returned(old_endpoint) = old_result.outcome() else {
        panic!("legacy completion")
    };
    assert_eq!(new_result.last().outcome(), old_endpoint.outcome());
    let current = new_result.owner().unwrap();
    let observations = allocation_counter::measure(|| {
        std::hint::black_box(new_result.receipt(0));
        std::hint::black_box(new_result.record_for_tail(0).unwrap().get(0));
        std::hint::black_box(new_result.stage());
        std::hint::black_box(new_result.stop());
    });
    assert_eq!(observations, allocation_counter::AllocationInfo::default());
    drop(new_result);
    assert!(new_store.view(current).is_ok());
}

#[test]
fn full_caller_retains_source_owners_on_admission_and_capture_refusals() {
    let mut slot = Some(plan(&[owned::Operation::Append], vec![true], 1));
    let before = slot.as_ref().unwrap().source().captures().as_ptr();
    let (mut store, owner) = seeded(&[], 3);
    let mut invalid = raw(&[owned::Operation::Append; 3], 0, 1);
    invalid.tails[1] = {
        let (template, consumer) = components(1, 1);
        source::Tail::new(owned::Operation::Append, template, consumer)
    };
    let captures = vec![false, true, false];
    let capture_backing = captures.as_ptr();
    match sequence_caller(invalid, 3, captures, &mut slot, &mut store, owner, ROOM) {
        Err(CallerError::Admission { error, captures }) => {
            assert_eq!(
                error.error(),
                source::AdmissionError::TailCaptures {
                    stage: 2,
                    expected: 0,
                    actual: 1,
                }
            );
            assert_eq!(captures, [false, true, false]);
            assert_eq!(captures.as_ptr(), capture_backing);
        }
        _ => panic!("dead tail must fail before replacing the slot"),
    }
    assert_eq!(slot.as_ref().unwrap().source().captures().as_ptr(), before);
    match sequence_caller(
        raw(&[owned::Operation::Append], 1, 1),
        1,
        vec![false, true],
        &mut slot,
        &mut store,
        owner,
        ROOM,
    ) {
        Err(CallerError::Capture(failure)) => assert_eq!(failure.into_parts().2, [false, true]),
        _ => panic!("capture count must fail before replacing the slot"),
    }
    assert_eq!(slot.as_ref().unwrap().source().captures().as_ptr(), before);
    assert!(store.view(owner).is_ok());
    assert!(store.trace().is_empty());
}

proptest! {
    #[test]
    fn no_interference_pause_resume_matches_complete_native_run(
        count in 1usize..=6, choice in any::<usize>(), prefix in prop::collection::vec(any::<bool>(), 0..=4),
        length in prop_oneof![Just(0usize), Just(1usize), Just(usize::MAX)]
    ) {
        let cut = choice % (count + 1);
        let plan = plan(&vec![owned::Operation::Append; count], vec![true, false], length);
        let (mut whole_store, whole_owner) = seeded(&prefix, count as u64);
        let (mut split_store, split_owner) = seeded(&prefix, count as u64);
        let whole = stopped(plan.start(&mut whole_store, whole_owner, ROOM).unwrap());
        let progress = plan.start(&mut split_store, split_owner, Limits { prefix: prefix.len() + cut, ..ROOM }).unwrap();
        let split = match progress {
            Progress::Paused { error, residual } => {
                prop_assert!(matches!(error, PrepareError::PrefixLimit));
                prop_assert_eq!(residual.receipt_count(), cut);
                prop_assert_eq!(residual.stage(), cut);
                let pointer = residual.journal.slots.as_ptr();
                let split = stopped(residual.resume(&mut split_store, ROOM));
                prop_assert_eq!(split.journal.slots.as_ptr(), pointer);
                split
            }
            Progress::Stopped(split) => { prop_assert_eq!(cut, count); split }
        };
        prop_assert_eq!(whole.stop(), split.stop());
        prop_assert_eq!(whole.receipt_count(), split.receipt_count());
        prop_assert_eq!(whole_store.trace(), split_store.trace());
        prop_assert_eq!(whole_store.view(whole.owner().unwrap()).unwrap(), split_store.view(split.owner().unwrap()).unwrap());
        for index in 0..count {
            prop_assert_eq!(whole.receipt(index).unwrap().outcome(), split.receipt(index).unwrap().outcome());
        }
    }
}

fn refused<E>(error: PrepareError<E>) -> desc::Refusal {
    match error {
        PrepareError::Refused(refusal) => refusal,
        _ => panic!("expected a refused handle"),
    }
}

// Each pause holds every committed receipt, and its handle is the last owner.
fn assert_cut(residual: &Residual<'_>, whole: &Execution<'_>, entry: desc::Handle, cut: usize) {
    assert_eq!(residual.stage(), cut);
    assert_eq!(residual.receipt_count(), cut);
    for index in 0..cut {
        assert_eq!(
            residual.receipt(index).unwrap().outcome(),
            whole.receipt(index).unwrap().outcome()
        );
    }
    assert!(residual.receipt(cut).is_none());
    let owner = match cut {
        0 => entry,
        _ => residual.receipt(cut - 1).unwrap().owner().unwrap(),
    };
    assert_eq!(residual.attempted(), owner);
}

// Pause before `first` on its prefix, allocate and write another slot, pause
// before `second` on the store trace, write that slot again, then finish.
fn split_at(plan: &Prepared, prefix: &[bool], allowance: u64, first: usize, second: usize) {
    let (mut whole_store, whole_owner) = seeded(prefix, allowance);
    let whole = stopped(plan.start(&mut whole_store, whole_owner, ROOM).unwrap());
    let (mut store, owner) = seeded(prefix, allowance);
    let limits = Limits {
        prefix: prefix.len() + first,
        ..ROOM
    };
    let (error, residual) = paused(plan.start(&mut store, owner, limits).unwrap());
    assert!(matches!(error, PrepareError::PrefixLimit));
    assert_cut(&residual, &whole, owner, first);
    let other = store.allocate(2);
    let other = store
        .run(&primitive(owned::Operation::Append, true), other, &[])
        .unwrap()
        .1
        .unwrap();
    let limits = Limits {
        trace: store.trace().len() + second - first,
        ..ROOM
    };
    let (error, residual) = paused(residual.resume(&mut store, limits));
    assert!(matches!(error, PrepareError::TraceLimit));
    assert_cut(&residual, &whole, owner, second);
    let other = store
        .run(&primitive(owned::Operation::Append, false), other, &[])
        .unwrap()
        .1
        .unwrap();
    let split = stopped(residual.resume(&mut store, ROOM));
    assert_eq!(split.stop(), whole.stop());
    assert_eq!(split.receipt_count(), whole.receipt_count());
    let mut events = vec![];
    for index in 0..whole.receipt_count() {
        let outcome = split.receipt(index).unwrap().outcome();
        assert_eq!(outcome, whole.receipt(index).unwrap().outcome());
        events.extend_from_slice(&outcome.trace);
    }
    let seed = prefix.len();
    assert_eq!(events, whole_store.trace()[seed..]);
    let mut expected = whole_store.trace().to_vec();
    expected.insert(seed + second, desc::Event::Write { key: 1, bit: false });
    expected.insert(seed + first, desc::Event::Write { key: 1, bit: true });
    assert_eq!(store.trace(), expected);
    match (whole.owner(), split.owner()) {
        (Some(whole_owner), Some(owner)) => assert_eq!(
            whole_store.view(whole_owner).unwrap(),
            store.view(owner).unwrap()
        ),
        (None, None) => assert_eq!(split.stop(), Stop::Faulted),
        _ => panic!("both runs return an owner or neither does"),
    }
    assert_eq!(store.view(other).unwrap().prefix, [true, false]);
}

#[test]
fn two_pauses_around_another_slot_match_one_run_through_every_stop() {
    use owned::Operation::{Append, FaultAfterAppend, RefuseAfterAppend};
    let words: [&[bool]; 7] = [
        &[],
        &[false],
        &[true],
        &[false, false],
        &[false, true],
        &[true, false],
        &[true, true],
    ];
    for count in 1..=5 {
        // Operations, allowance, the stopping stage, and whether that call writes.
        let mut cases = vec![(vec![Append; count], count as u64, count, true)];
        for stage in 0..count {
            for stop in [RefuseAfterAppend, FaultAfterAppend] {
                let mut operations = vec![Append; count];
                operations[stage] = stop;
                cases.push((operations, count as u64, stage, true));
            }
            cases.push((vec![Append; count], stage as u64, stage, false));
        }
        for (operations, allowance, end, writes) in cases {
            for length in [0, 1, usize::MAX] {
                let plan = plan(&operations, vec![true, false], length);
                for prefix in words {
                    let (mut store, owner) = seeded(prefix, allowance);
                    let execution = stopped(plan.start(&mut store, owner, ROOM).unwrap());
                    assert_eq!(execution.stage(), end.min(count - 1));
                    if !writes {
                        assert_eq!(execution.stop(), Stop::Refused);
                        assert_eq!(
                            execution.last().outcome().trace,
                            [desc::Event::RefuseAllowance]
                        );
                        assert!(execution.owner().is_some());
                    }
                    let last = end.min(count - 1);
                    for first in 0..=last {
                        if first == end && !writes {
                            continue;
                        }
                        for second in first..=last {
                            split_at(&plan, prefix, allowance, first, second);
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn a_committed_call_through_a_copy_fences_for_good_and_a_refused_one_does_not() {
    let plan = plan(&[owned::Operation::Append; 3], vec![], 1);
    let append = primitive(owned::Operation::Append, true);
    let tight = Limits {
        prefix: 0,
        trace: 0,
    };
    // Write, advance, close, run with no steps, suspend.
    for fence in 0..5 {
        let (mut store, owner) = seeded(&[true], 4);
        let frame = store.allocate(2);
        let frame_state = store.view(frame).unwrap().clone();
        let (_, residual) = paused(
            plan.start(&mut store, owner, Limits { prefix: 2, ..ROOM })
                .unwrap(),
        );
        let copy = residual.attempted();
        let pending = residual.pending() as *const _;
        let receipt = residual.receipt(0).unwrap().outcome().clone();
        let before = store.trace().len();
        let mut suspended = None;
        let current = match fence {
            0 => store.run(&append, copy, &[]).unwrap().1,
            1 => Some(store.advance(copy).unwrap()),
            2 => {
                store.close(copy).unwrap();
                None
            }
            3 => store.run(&desc::Program::empty(0), copy, &[]).unwrap().1,
            _ => {
                let once = desc::Once::suspend(&mut store, desc::Program::empty(0), copy, vec![]);
                suspended = Some(once.unwrap());
                None
            }
        };
        let written = match fence {
            0 | 2 => 1,
            _ => 0,
        };
        assert_eq!(store.trace().len(), before + written);
        assert_eq!(store.view(copy), Err(desc::Refusal::Stale));
        let trace = store.trace().to_vec();
        let state = current.map(|handle| store.view(handle).unwrap().clone());
        let mut residual = residual;
        for limits in [ROOM, tight, ROOM] {
            let (error, same) = paused(residual.resume(&mut store, limits));
            assert_eq!(refused(error), desc::Refusal::Stale);
            assert_eq!(same.attempted(), copy);
            assert_eq!(same.pending() as *const _, pending);
            assert_eq!((same.stage(), same.receipt_count()), (1, 1));
            assert_eq!(same.receipt(0).unwrap().outcome(), &receipt);
            assert_eq!(store.trace(), trace);
            assert_eq!(
                current.map(|handle| store.view(handle).unwrap().clone()),
                state
            );
            assert_eq!(store.view(frame).unwrap(), &frame_state);
            residual = same;
        }
        // The holder's generation did not move, and its next move keeps the fence.
        match (current, suspended) {
            (Some(handle), None) => {
                store.advance(handle).unwrap();
            }
            (None, Some(once)) => assert!(once.force(&mut store).unwrap().1.is_some()),
            (None, None) => {}
            _ => unreachable!(),
        }
        let trace = store.trace().to_vec();
        let (error, residual) = paused(residual.resume(&mut store, ROOM));
        assert_eq!(refused(error), desc::Refusal::Stale);
        assert_eq!(store.trace(), trace);
        drop(residual);
    }

    let (mut whole_store, whole_owner) = seeded(&[true], 4);
    let whole = stopped(plan.start(&mut whole_store, whole_owner, ROOM).unwrap());
    let (mut store, owner) = seeded(&[true], 4);
    let (_, residual) = paused(
        plan.start(&mut store, owner, Limits { prefix: 2, ..ROOM })
            .unwrap(),
    );
    let copy = residual.attempted();
    let state = store.view(copy).unwrap().clone();
    let trace = store.trace().to_vec();
    let (mut foreign, _) = seeded(&[], 1);
    assert!(matches!(
        store.run(&append, copy, &[true]),
        Err(desc::Refusal::Run(_))
    ));
    assert!(matches!(
        desc::Once::suspend(&mut store, desc::Program::empty(1), copy, vec![]),
        Err(desc::Refusal::Run(_))
    ));
    assert!(matches!(
        desc::prepared::Prepared::new(&mut store, &append, copy, &[], Limits { prefix: 2, ..ROOM }),
        Err(PrepareError::PrefixLimit)
    ));
    drop(desc::prepared::Prepared::new(&mut store, &append, copy, &[], ROOM).unwrap());
    assert_eq!(foreign.advance(copy), Err(desc::Refusal::Foreign));
    assert_eq!(foreign.close(copy), Err(desc::Refusal::Foreign));
    assert_eq!(store.view(copy).unwrap(), &state);
    assert_eq!(store.trace(), trace);
    let execution = stopped(residual.resume(&mut store, ROOM));
    assert_eq!(execution.stop(), Stop::Completed);
    assert_eq!(execution.receipt_count(), 3);
    for index in 0..3 {
        assert_eq!(
            execution.receipt(index).unwrap().outcome(),
            whole.receipt(index).unwrap().outcome()
        );
    }
    assert_eq!(store.trace(), whole_store.trace());
}

#[test]
fn a_wrong_store_answers_foreign_before_stale_and_the_home_store_resumes() {
    let plan = plan(&[owned::Operation::Append; 3], vec![], 1);
    let (mut store, owner) = seeded(&[], 3);
    let (_, residual) = paused(
        plan.start(&mut store, owner, Limits { prefix: 1, ..ROOM })
            .unwrap(),
    );
    // The attempted handle names key 0 at lease 1. On the first four wrong
    // stores a lease check alone refuses it: key 0 is absent, at lease 0, at
    // lease 3, or closed at lease 2. On the last the lease matches.
    let attempted = residual.attempted();
    let state = store.view(attempted).unwrap().clone();
    let trace = store.trace().to_vec();
    let (mut closed, handle) = seeded(&[true], 1);
    closed.close(handle).unwrap();
    let mut wrong = vec![
        desc::Store::new().unwrap(),
        seeded(&[], 1).0,
        seeded(&[true, false, true], 1).0,
        closed,
        seeded(&[true], 1).0,
    ];
    let traces: Vec<_> = wrong.iter().map(|store| store.trace().to_vec()).collect();
    let mut residual = residual;
    for foreign in &mut wrong {
        let (error, same) = paused(residual.resume(foreign, ROOM));
        assert_eq!(refused(error), desc::Refusal::Foreign);
        assert_eq!(same.attempted(), attempted);
        assert_eq!((same.stage(), same.receipt_count()), (1, 1));
        residual = same;
    }
    for (foreign, trace) in wrong.iter().zip(&traces) {
        assert_eq!(foreign.trace(), trace);
    }
    assert_eq!(store.view(attempted).unwrap(), &state);
    assert_eq!(store.trace(), trace);
    let execution = stopped(residual.resume(&mut store, ROOM));
    assert_eq!(execution.stop(), Stop::Completed);
    assert_eq!(
        store.view(execution.owner().unwrap()).unwrap().prefix,
        [false, true, false]
    );

    // Once a copy has moved the slot, a wrong store still answers Foreign and
    // the home store answers Stale, whichever comes first.
    let (mut store, owner) = seeded(&[], 3);
    let (_, residual) = paused(
        plan.start(&mut store, owner, Limits { prefix: 1, ..ROOM })
            .unwrap(),
    );
    let renewed = store.advance(residual.attempted()).unwrap();
    let state = store.view(renewed).unwrap().clone();
    let trace = store.trace().to_vec();
    let mut residual = residual;
    for home in [false, true, false, true] {
        let (error, same) = if home {
            paused(residual.resume(&mut store, ROOM))
        } else {
            paused(residual.resume(&mut wrong[1], ROOM))
        };
        let expected = if home {
            desc::Refusal::Stale
        } else {
            desc::Refusal::Foreign
        };
        assert_eq!(refused(error), expected);
        residual = same;
    }
    assert_eq!(store.view(renewed).unwrap(), &state);
    assert_eq!(store.trace(), trace);
    assert_eq!(wrong[1].trace(), traces[1]);
}
