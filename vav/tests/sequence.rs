//! Finite source admission, capture retention and shared continuation selection.

use proptest::prelude::*;
use vav::{
    assignment, boolean,
    owned::{self, sequence::*},
    record,
};

fn function(arity: usize, body: &str) -> boolean::Program {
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

fn quote(arity: usize, body: &str) -> boolean::Quotation {
    let term = function(arity, body).lower();
    let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
    boolean::Quotation::new(term, bytes).unwrap()
}

fn components(parameters: usize) -> (record::Program, record::continuation::Continuation) {
    let template = record::Program::new(
        assignment::Quotation::new(
            quote(parameters + 1, "p0"),
            assignment::Lengths {
                when_false: 0,
                when_true: 3,
            },
        )
        .unwrap(),
        record::Body::value(function(parameters + 1, "p0")).unwrap(),
    )
    .unwrap();
    (
        template,
        record::continuation::Continuation::new(false, quote(2, "p0 && p1")).unwrap(),
    )
}

fn tail(parameters: usize, operation: owned::Operation) -> Tail {
    let (template, consumer) = components(parameters);
    Tail::new(operation, template, consumer)
}

fn first(argument: owned::Pure) -> First {
    First {
        operation: owned::Operation::Append,
        argument,
    }
}

#[test]
fn one_call_preserves_all_eight_pure_inputs() {
    let program = Program::admit(
        Source {
            parameters: 8,
            first: first(owned::Pure::Parameter(7)),
            tails: vec![],
        },
        1,
    )
    .unwrap();
    let captures = vec![false, true, false, true, false, true, false, true];
    let pointer = captures.as_ptr();
    let captured = program.capture(captures).unwrap();
    assert_eq!(captured.program().invocations(), 1);
    assert_eq!(captured.captures().as_ptr(), pointer);
    assert_eq!(captured.first(), (owned::Operation::Append, true));
    assert!(captured.tail(0).is_none());
    assert!(captured.tail(usize::MAX).is_none());
}

#[test]
fn record_tail_inherits_seven_capture_limit_without_restricting_pure_calls() {
    let program = Program::admit(
        Source {
            parameters: 7,
            first: first(owned::Pure::Parameter(6)),
            tails: vec![tail(7, owned::Operation::Append)],
        },
        2,
    )
    .unwrap();
    assert!(program.capture(vec![true; 7]).unwrap().tail(0).is_some());
    let failure = Program::admit(
        Source {
            parameters: 8,
            first: first(owned::Pure::Parameter(7)),
            tails: vec![tail(7, owned::Operation::Append)],
        },
        2,
    )
    .err()
    .unwrap();
    assert_eq!(
        failure.error(),
        AdmissionError::TailCaptures {
            stage: 1,
            expected: 8,
            actual: 7
        }
    );
}

#[test]
fn dead_tail_admission_retains_the_exact_submitted_source() {
    let mut raw = Source {
        parameters: 0,
        first: First {
            operation: owned::Operation::FaultAfterAppend,
            argument: owned::Pure::Constant(false),
        },
        tails: vec![
            tail(0, owned::Operation::RefuseAfterAppend),
            tail(1, owned::Operation::Append),
        ],
    };
    let pointer = raw.tails.as_ptr();
    let failure = Program::admit(raw, 3).err().unwrap();
    assert_eq!(
        failure.error(),
        AdmissionError::TailCaptures {
            stage: 2,
            expected: 0,
            actual: 1
        }
    );
    let (_, recovered) = failure.into_parts();
    raw = recovered;
    assert_eq!(raw.tails.as_ptr(), pointer);
    assert_eq!(raw.first.operation, owned::Operation::FaultAfterAppend);
    assert_eq!(
        raw.tails[0].operation(),
        owned::Operation::RefuseAfterAppend
    );
    raw.tails[1] = tail(0, owned::Operation::Append);
    assert_eq!(Program::admit(raw, 3).unwrap().invocations(), 3);
}

#[test]
fn explicit_count_and_scope_errors_have_stable_precedence() {
    let failure = Program::admit(
        Source {
            parameters: 9,
            first: first(owned::Pure::Parameter(255)),
            tails: vec![],
        },
        0,
    )
    .err()
    .unwrap();
    assert_eq!(
        failure.error(),
        AdmissionError::InvocationLimit {
            required: 1,
            limit: 0
        }
    );
    let (_, raw) = failure.into_parts();
    let failure = Program::admit(raw, 1).err().unwrap();
    assert_eq!(failure.error(), AdmissionError::Parameters(9));
    let (_, mut raw) = failure.into_parts();
    raw.parameters = 8;
    let failure = Program::admit(raw, 1).err().unwrap();
    assert_eq!(failure.error(), AdmissionError::Parameter(255));
    let failure = Program::admit(
        Source {
            parameters: 0,
            first: first(owned::Pure::Constant(true)),
            tails: vec![tail(0, owned::Operation::Append)],
        },
        1,
    )
    .err()
    .unwrap();
    assert_eq!(
        failure.error(),
        AdmissionError::InvocationLimit {
            required: 2,
            limit: 1
        }
    );
}

#[test]
fn capture_refusal_returns_program_and_all_supplied_inputs() {
    let program = Program::admit(
        Source {
            parameters: 1,
            first: first(owned::Pure::Parameter(0)),
            tails: vec![tail(1, owned::Operation::Append)],
        },
        2,
    )
    .unwrap();
    let values = vec![true, false];
    let pointer = values.as_ptr();
    let failure = program.capture(values).err().unwrap();
    assert_eq!(
        failure.error(),
        CaptureError {
            expected: 1,
            actual: 2
        }
    );
    let (_, program, mut values) = failure.into_parts();
    assert_eq!(values.as_ptr(), pointer);
    assert_eq!(values, [true, false]);
    values.pop();
    assert_eq!(
        program.capture(values).unwrap().first(),
        (owned::Operation::Append, true)
    );
}

#[test]
fn legacy_and_finite_tails_use_the_same_borrowed_selection() {
    let (template, consumer) = components(1);
    let old = owned::continuation::Program::new(
        owned::Operation::Append,
        owned::Pure::Constant(false),
        template,
        consumer,
        owned::Operation::Append,
    )
    .unwrap()
    .capture(vec![true])
    .unwrap();
    let new = Program::admit(
        Source {
            parameters: 1,
            first: first(owned::Pure::Constant(false)),
            tails: vec![tail(1, owned::Operation::Append)],
        },
        2,
    )
    .unwrap()
    .capture(vec![true])
    .unwrap();
    let witness = 17;
    for readout in [false, true] {
        let view = old.tail_view();
        assert!(std::ptr::eq(view.template(), old.program().template()));
        assert!(std::ptr::eq(view.consumer(), old.program().consumer()));
        assert_eq!(view.captures().as_ptr(), old.captures().as_ptr());
        let a = old.bind(&witness, readout);
        let b = new.tail(0).unwrap().bind(&witness, readout);
        assert_eq!(a.len(), b.len());
        for index in 0..=3 {
            assert_eq!(a.get(index), b.get(index));
        }
        assert_eq!(
            old.select(&witness, readout),
            new.tail(0).unwrap().select(&witness, readout)
        );
    }
}

proptest! {
    #[test]
    fn admitted_pure_projection_retains_complete_context(values in prop::collection::vec(any::<bool>(), 1..=8), selector in any::<usize>()) {
        let index = selector % values.len();
        let expected = values[index];
        let program = Program::admit(Source { parameters: values.len() as u8, first: first(owned::Pure::Parameter(index as u8)), tails: vec![] }, 1).unwrap();
        let captured = program.capture(values.clone()).unwrap();
        prop_assert_eq!(captured.captures(), values.as_slice());
        prop_assert_eq!(captured.first().1, expected);
    }
}
