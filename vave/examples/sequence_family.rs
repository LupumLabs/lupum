//! Normalize supplied payloads using actual successful finite-sequence receipts.

use vav::{
    assignment, boolean,
    finite::{Budget, Code, Value},
    owned::{self, sequence},
    record,
};
use vave::{
    continuation::sequence::{Prepared, Progress, StageError, Stop, SuccessfulStage},
    desc::{self, prepared::Limits},
};

const ROOM: Limits = Limits {
    prefix: 16,
    trace: 32,
};

fn boolean(body: &str) -> boolean::Program {
    boolean::Program::parse(
        format!(
            "fn value(p0: ::core::primitive::bool, p1: ::core::primitive::bool, \
             p2: ::core::primitive::bool) -> ::core::primitive::bool {{ {body} }}"
        )
        .parse()
        .unwrap(),
    )
    .unwrap()
}

fn quotation(program: &boolean::Program) -> boolean::Quotation {
    let term = program.lower();
    let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
    boolean::Quotation::new(term, bytes).unwrap()
}

fn tail(operation: owned::Operation) -> sequence::Tail {
    let template = record::Program::new(
        assignment::Quotation::new(
            quotation(&boolean("p0")),
            assignment::Lengths {
                when_false: 2,
                when_true: 2,
            },
        )
        .unwrap(),
        record::Body::value(boolean("p0 && p1")).unwrap(),
    )
    .unwrap();
    let consumer = boolean::Program::parse(
        "fn first(p0: ::core::primitive::bool, p1: ::core::primitive::bool) \
         -> ::core::primitive::bool { p0 }"
            .parse()
            .unwrap(),
    )
    .unwrap();
    sequence::Tail::new(
        operation,
        template,
        record::continuation::Continuation::new(false, quotation(&consumer)).unwrap(),
    )
}

fn prepared(first: owned::Operation, then: owned::Operation) -> Prepared {
    let program = sequence::Program::admit(
        sequence::Source {
            parameters: 2,
            first: sequence::First {
                operation: first,
                argument: owned::Pure::Constant(false),
            },
            tails: vec![tail(then), tail(owned::Operation::Append)],
        },
        3,
    )
    .unwrap();
    Prepared::new(program.capture(vec![true, false]).unwrap()).unwrap()
}

fn seeded() -> (desc::Store, desc::Handle) {
    let mut store = desc::Store::new().unwrap();
    let mut owner = store.allocate(5);
    let seed = desc::Program::new(0, vec![desc::Step::append(desc::Term::Constant(true))]).unwrap();
    for _ in 0..2 {
        let (outcome, renewed) = store.run(&seed, owner, &[]).unwrap();
        assert_eq!(outcome.tag, desc::Tag::Ok);
        owner = renewed.unwrap();
    }
    (store, owner)
}

fn inspect(stage: SuccessfulStage<'_>, raw: &Value) -> usize {
    let even = Code::product(
        Code::fin(2, Budget::MAX).unwrap(),
        Code::fin(3, Budget::MAX).unwrap(),
        Budget::MAX,
    )
    .unwrap();
    let odd = Code::fin(10, Budget::MAX).unwrap();
    let family = stage.family(even, odd, 4).unwrap();
    assert_eq!(family.rows(), (&[false, false][..], &[true, true][..]));

    // The adapter supplies the indexed receipt and its snapshot-derived count.
    let bound = family.normalize(raw).unwrap();
    let count = bound.count();
    assert!(core::ptr::eq(bound.receipt(), family.stage().receipt()));
    assert_eq!(bound.decode().as_ref(), Ok(raw));
    println!(
        "snapshot count={count}, supplied payload rank={} of {}",
        bound.normal().rank(),
        bound.normal().width(),
    );
    count
}

fn pause_and_resume() {
    let plan = prepared(owned::Operation::Append, owned::Operation::Append);
    let (mut store, owner) = seeded();
    let Progress::Paused { error, residual } = plan
        .start(&mut store, owner, Limits { prefix: 3, ..ROOM })
        .unwrap()
    else {
        panic!("the second invocation must pause before committing");
    };
    assert!(matches!(error, desc::prepared::PrepareError::PrefixLimit));
    assert_eq!(residual.receipt_count(), 1);
    assert_eq!(
        inspect(residual.successful_for_tail(0).unwrap(), &Value::Index(9)),
        3
    );
    assert!(matches!(
        residual.successful_for_tail(1),
        Err(StageError::Missing)
    ));

    let Progress::Stopped(execution) = residual.resume(&mut store, ROOM) else {
        panic!("fresh limits admit the remaining two invocations");
    };
    assert_eq!(execution.stop(), Stop::Completed);
    assert_eq!(execution.receipt_count(), 3);
    assert_eq!(
        store.view(execution.owner().unwrap()).unwrap().prefix.len(),
        5
    );
    assert_eq!(
        inspect(
            execution.successful_for_tail(1).unwrap(),
            &Value::Pair(Box::new(Value::Index(1)), Box::new(Value::Index(0)))
        ),
        4
    );
    assert!(matches!(
        execution.successful_for_tail(2),
        Err(StageError::Tail)
    ));
}

fn entered_stop(operation: owned::Operation, expected: Stop, first: bool) {
    let plan = if first {
        prepared(operation, owned::Operation::Append)
    } else {
        prepared(owned::Operation::Append, operation)
    };
    let (mut store, owner) = seeded();
    let Progress::Stopped(execution) = plan.start(&mut store, owner, ROOM).unwrap() else {
        panic!("the entered stop fits the operational limits");
    };
    assert_eq!(execution.stop(), expected);
    assert_eq!(execution.owner().is_some(), expected == Stop::Refused);
    assert!(execution.successful_for_tail(1).is_err());
    if first {
        assert_eq!(execution.receipt_count(), 1);
        assert!(matches!(
            execution.successful_for_tail(0),
            Err(StageError::NonSuccessful(_))
        ));
    } else {
        assert_eq!(execution.receipt_count(), 2);
        // The prior Ok receipt remains a witness after a later refusal or fault.
        assert_eq!(
            inspect(execution.successful_for_tail(0).unwrap(), &Value::Index(9)),
            3
        );
    }
}

fn main() {
    pause_and_resume();
    for first in [false, true] {
        entered_stop(owned::Operation::RefuseAfterAppend, Stop::Refused, first);
        entered_stop(owned::Operation::FaultAfterAppend, Stop::Faulted, first);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retained_singleton_replay() {
        let identity = boolean::Program::parse(
            "fn identity(p0: ::core::primitive::bool) -> ::core::primitive::bool { p0 }"
                .parse()
                .unwrap(),
        )
        .unwrap();
        let selector = boolean::Program::parse(
            "fn select(p0: ::core::primitive::bool, p1: ::core::primitive::bool) \
             -> ::core::primitive::bool { p0 }"
                .parse()
                .unwrap(),
        )
        .unwrap();
        let template = record::Program::new(
            assignment::Quotation::new(
                quotation(&identity),
                assignment::Lengths {
                    when_false: 1,
                    when_true: 1,
                },
            )
            .unwrap(),
            record::Body::value(identity).unwrap(),
        )
        .unwrap();
        let program = sequence::Program::admit(
            sequence::Source {
                parameters: 0,
                first: sequence::First {
                    operation: owned::Operation::Append,
                    argument: owned::Pure::Constant(false),
                },
                tails: vec![sequence::Tail::new(
                    owned::Operation::Append,
                    template,
                    record::continuation::Continuation::new(false, quotation(&selector)).unwrap(),
                )],
            },
            2,
        )
        .unwrap();
        let plan = Prepared::new(program.capture(vec![]).unwrap()).unwrap();
        let mut store = desc::Store::new().unwrap();
        let owner = store.allocate(2);
        let Progress::Paused { error, residual } = plan
            .start(&mut store, owner, Limits { prefix: 1, ..ROOM })
            .unwrap()
        else {
            panic!("the prefix limit admits exactly the first append");
        };
        assert!(matches!(error, desc::prepared::PrepareError::PrefixLimit));
        assert_eq!(residual.stage(), 1);
        assert_eq!(residual.receipt_count(), 1);
        let pending =
            desc::Program::new(0, vec![desc::Step::append(desc::Term::Constant(true))]).unwrap();
        assert_eq!(residual.pending(), &pending);
        let stage = residual.successful_for_tail(0).unwrap();
        assert!(std::ptr::eq(stage.source(), residual.prepared().source()));
        let renewed = stage.receipt().owner().unwrap();
        assert_eq!(residual.attempted(), renewed);
        let paused_state = store.view(renewed).unwrap();
        assert_eq!(paused_state.prefix, [false]);
        assert_eq!(paused_state, stage.snapshot());
        let [bit] = stage.snapshot().prefix.as_slice() else {
            panic!("the successful receipt must retain one bit");
        };
        assert!(!bit);
        let raw = Value::Index(usize::from(*bit));
        let family = stage
            .family(
                Code::fin(1, Budget::MAX).unwrap(),
                Code::fin(2, Budget::MAX).unwrap(),
                2,
            )
            .unwrap();
        assert_eq!(family.rows(), (&[false][..], &[true][..]));
        let normal = family.normalize(&raw).unwrap();
        assert!(std::ptr::eq(normal.receipt(), residual.receipt(0).unwrap()));
        assert_eq!(normal.count(), 1);
        assert_eq!(normal.normal().width(), 2);
        assert_eq!(normal.normal().rank(), 0);
        assert_eq!(normal.decode().as_ref(), Ok(&raw));
    }

    #[test]
    fn snapshots_supply_counts_across_pause_and_resume() {
        pause_and_resume();
    }

    #[test]
    fn stops_retain_prior_success_without_fabricating_a_terminal_success() {
        for first in [false, true] {
            entered_stop(owned::Operation::RefuseAfterAppend, Stop::Refused, first);
            entered_stop(owned::Operation::FaultAfterAppend, Stop::Faulted, first);
        }
    }
}
