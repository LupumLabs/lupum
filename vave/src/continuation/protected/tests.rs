use super::*;
use crate::continuation::{Outcome as OriginalOutcome, Prepared};
use proptest::prelude::*;
use std::hint::black_box;
use vav::{assignment, boolean, owned, record};

const ROOM: Limits = Limits {
    prefix: 128,
    trace: 256,
};

fn boolean_source(body: &str) -> boolean::Program {
    let source = format!(
        "fn subject(p0: ::core::primitive::bool, p1: ::core::primitive::bool) \
         -> ::core::primitive::bool {{ {body} }}"
    );
    boolean::Program::parse(source.parse().unwrap()).unwrap()
}

fn quotation(body: &str) -> boolean::Quotation {
    let term = boolean_source(body).lower();
    let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
    boolean::Quotation::new(term, bytes).unwrap()
}

fn plan(
    first: owned::Operation,
    then: owned::Operation,
    captured: bool,
    length: usize,
) -> Prepared {
    let template = record::Program::new(
        assignment::Quotation::new(
            quotation("p0"),
            assignment::Lengths {
                when_false: 0,
                when_true: length,
            },
        )
        .unwrap(),
        record::Body::value(boolean_source("p1")).unwrap(),
    )
    .unwrap();
    Prepared::new(
        owned::continuation::Program::new(
            first,
            owned::Pure::Parameter(0),
            template,
            record::continuation::Continuation::new(false, quotation("p0 && p1")).unwrap(),
            then,
        )
        .unwrap()
        .capture(vec![captured])
        .unwrap(),
    )
}

fn seeded(prefix: &[bool], allowance: u64) -> (desc::Store, desc::Handle) {
    let mut store = desc::Store::new().unwrap();
    let mut owner = store.allocate(allowance + prefix.len() as u64);
    for bit in prefix {
        let program = crate::primitive(owned::Operation::Append, *bit);
        owner = store.run(&program, owner, &[]).unwrap().1.unwrap();
    }
    (store, owner)
}

fn run_retained<'a>(
    plan: &'a Prepared,
    store: &mut desc::Store,
    owner: desc::Handle,
    limits: Limits,
) -> Execution<'a> {
    let mut execution = None;
    let usage = allocation_counter::measure(|| {
        execution = Some(black_box(plan).run_protected(store, owner, limits));
    });
    assert_eq!(usage.count_current, usage.count_total as i64);
    assert_eq!(usage.bytes_current, usage.bytes_total as i64);
    execution.unwrap()
}

fn compare(
    prefix: &[bool],
    allowance: u64,
    first: owned::Operation,
    then: owned::Operation,
    captured: bool,
    length: usize,
) {
    let plan = plan(first, then, captured, length);
    let (mut original, old_owner) = seeded(prefix, allowance);
    let (mut store, owner) = seeded(prefix, allowance);
    let frame = store.allocate(0);
    let frame_state = store.view(frame).unwrap().clone();
    let expected = plan.run(&mut original, old_owner);
    let execution = run_retained(&plan, &mut store, owner, ROOM);
    assert_eq!(execution.stage(), expected.stage());
    assert_eq!(
        execution.retained().is_some(),
        expected.retained().is_some()
    );
    assert_eq!(store.trace(), original.trace());
    assert_eq!(store.view(frame).unwrap(), &frame_state);
    match (execution.outcome(), expected.outcome()) {
        (Outcome::Returned(actual), OriginalOutcome::Returned(expected))
        | (Outcome::Refused(actual), OriginalOutcome::Refused(expected)) => {
            assert_eq!(actual.state(), expected.state());
            assert_eq!(actual.outcome().history, expected.observation().history());
            assert_eq!(actual.outcome().trace, expected.observation().trace());
            assert_eq!(store.view(actual.owner()).unwrap(), actual.state());
        }
        (Outcome::Faulted(actual), OriginalOutcome::Faulted(expected)) => {
            assert_eq!(actual.tag, desc::Tag::Fault);
            assert_eq!(actual.resource, None);
            assert_eq!(actual.history, expected.history());
            assert_eq!(actual.trace, expected.trace());
        }
        _ => panic!("protected and original outcomes must agree"),
    }
    if let (Some(actual), Some(expected)) = (execution.retained(), expected.retained()) {
        assert_eq!(actual.endpoint().state(), expected.endpoint().state());
        assert_eq!(
            actual.endpoint().outcome().history,
            expected.endpoint().observation().history()
        );
        let actual_record = actual.record();
        let expected_record = expected.record();
        assert!(std::ptr::eq(actual_record.witness(), actual.endpoint()));
        assert_eq!(
            actual.endpoint().cursor_is_odd(),
            expected.endpoint().cursor_is_odd()
        );
        assert_eq!(actual_record.len(), expected_record.len());
        for index in 0..actual_record.len().min(128) {
            assert_eq!(actual_record.get(index), expected_record.get(index));
        }
        for index in [0, length.saturating_sub(1), length, usize::MAX] {
            assert_eq!(actual_record.get(index), expected_record.get(index));
        }
        assert_eq!(
            store.view(actual.endpoint().owner()),
            Err(desc::Refusal::Stale)
        );
    }
    assert_eq!(store.view(owner), Err(desc::Refusal::Stale));
}

#[test]
fn every_protocol_branch_preserves_receipts_without_releasing_buffers() {
    use owned::Operation::{Append, FaultAfterAppend, RefuseAfterAppend};
    for first in [Append, RefuseAfterAppend, FaultAfterAppend] {
        for then in [Append, RefuseAfterAppend, FaultAfterAppend] {
            for allowance in 0..=2 {
                for captured in [false, true] {
                    for length in [0, 1, 3, usize::MAX] {
                        compare(&[], allowance, first, then, captured, length);
                    }
                }
            }
        }
    }
}

proptest! {
    #[test]
    fn selection_and_complete_observations_follow_the_actual_return(
        prefix in prop::collection::vec(any::<bool>(), 0..32),
        allowance in 0..=3u64,
        first in prop_oneof![Just(owned::Operation::Append),
            Just(owned::Operation::RefuseAfterAppend), Just(owned::Operation::FaultAfterAppend)],
        then in prop_oneof![Just(owned::Operation::Append),
            Just(owned::Operation::RefuseAfterAppend), Just(owned::Operation::FaultAfterAppend)],
        captured in any::<bool>(),
        length in 0..128usize,
    ) {
        compare(&prefix, allowance, first, then, captured, length);
    }
}

#[test]
fn first_and_tail_entry_limits_preserve_the_actual_cut() {
    let plan = plan(
        owned::Operation::Append,
        owned::Operation::Append,
        true,
        usize::MAX,
    );
    for (prefix_limit, expected_stage, writes) in [(0, Stage::First, 0), (1, Stage::Then, 1)] {
        let (mut store, owner) = seeded(&[], 3);
        let execution = run_retained(
            &plan,
            &mut store,
            owner,
            Limits {
                prefix: prefix_limit,
                ..ROOM
            },
        );
        assert_eq!(execution.stage(), expected_stage);
        assert_eq!(store.trace().len(), writes);
        let Outcome::NotStarted {
            error: PrepareError::PrefixLimit,
            attempted,
        } = execution.outcome()
        else {
            panic!("prefix denial")
        };
        assert_eq!(store.view(attempted).unwrap().prefix.len(), writes);
        if let Some(retained) = execution.retained() {
            assert_eq!(attempted, retained.endpoint().owner());
            assert_eq!(retained.record().len(), usize::MAX);
            assert_eq!(retained.record().get(usize::MAX - 1), Some(true));
        } else {
            assert_eq!(attempted, owner);
        }
    }
}

#[test]
fn tail_trace_denial_preserves_the_producer_without_running_the_fault() {
    let plan = plan(
        owned::Operation::Append,
        owned::Operation::FaultAfterAppend,
        true,
        3,
    );
    let (mut store, owner) = seeded(&[], 3);
    let execution = run_retained(&plan, &mut store, owner, Limits { trace: 1, ..ROOM });
    assert_eq!(execution.stage(), Stage::Then);
    let Outcome::NotStarted {
        error: PrepareError::TraceLimit,
        attempted,
    } = execution.outcome()
    else {
        panic!("trace denial")
    };
    let retained = execution.retained().unwrap();
    assert_eq!(attempted, retained.endpoint().owner());
    assert_eq!(store.view(attempted).unwrap(), retained.endpoint().state());
    assert_eq!(store.trace(), &[desc::Event::Write { key: 0, bit: true }]);
}

#[test]
fn returning_storage_errors_keep_the_producer_and_provider_attempts() {
    struct Deny {
        at: usize,
        calls: usize,
    }

    impl Invoker for Deny {
        type Error = ();

        fn invoke(
            &mut self,
            store: &mut desc::Store,
            program: &desc::Program,
            owner: desc::Handle,
            limits: Limits,
        ) -> Result<Receipt, PrepareError<()>> {
            self.calls += 1;
            if self.calls == self.at {
                Err(PrepareError::Storage(()))
            } else {
                Ok(invoke(store, program, owner, limits).unwrap())
            }
        }
    }

    let plan = plan(owned::Operation::Append, owned::Operation::Append, true, 3);
    for denied in 1..=2 {
        let (mut store, owner) = seeded(&[], 3);
        let mut invoker = Deny {
            at: denied,
            calls: 0,
        };
        let execution = run(&plan, &mut store, owner, ROOM, &mut invoker);
        assert_eq!(invoker.calls, denied);
        assert_eq!(store.trace().len(), denied - 1);
        let Outcome::NotStarted {
            error: PrepareError::Storage(()),
            attempted,
        } = execution.outcome()
        else {
            panic!("storage denial")
        };
        assert_eq!(store.view(attempted).unwrap().prefix.len(), denied - 1);
        assert_eq!(execution.retained().is_some(), denied == 2);
        if let Some(retained) = execution.retained() {
            assert_eq!(retained.record().get(2), Some(true));
            assert_eq!(retained.endpoint().owner(), attempted);
        }
    }
}

#[test]
fn historical_records_and_reporting_views_survive_later_calls() {
    let plan = plan(
        owned::Operation::Append,
        owned::Operation::Append,
        true,
        usize::MAX,
    );
    let (mut store, owner) = seeded(&[], 8);
    let first = run_retained(&plan, &mut store, owner, ROOM);
    let Outcome::Returned(endpoint) = first.outcome() else {
        panic!("first completion")
    };
    let next = endpoint.owner();
    let second = run_retained(&plan, &mut store, next, ROOM);
    let Outcome::Returned(endpoint) = second.outcome() else {
        panic!("second completion")
    };
    let current = endpoint.owner();
    drop(second);
    assert!(store.view(current).is_ok());
    assert_eq!(store.view(next), Err(desc::Refusal::Stale));
    let mut retained_execution = None;
    let usage = allocation_counter::measure(|| {
        let retained = first.retained().unwrap();
        let record = retained.record();
        black_box(first.stage());
        black_box(first.outcome());
        assert_eq!(record.witness().state().prefix, [true]);
        assert_eq!(record.get(usize::MAX - 1), Some(true));
        retained_execution = Some(first);
    });
    assert_eq!(usage, allocation_counter::AllocationInfo::default());
    let stale = plan.run_protected(&mut store, owner, ROOM);
    assert!(matches!(stale.outcome(), Outcome::NotStarted {
        error: PrepareError::Refused(desc::Refusal::Stale), attempted,
    } if attempted == owner));
    assert!(stale.retained().is_none());
    assert!(store.view(current).is_ok());
    drop(retained_execution);
    assert!(store.view(current).is_ok());
}
