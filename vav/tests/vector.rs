//! Dependent admission, exact captured computation, and borrowed results.

use proptest::prelude::*;
use vav::{boolean, vector};

fn quotation(arity: usize, body: &str) -> boolean::Quotation {
    let parameters = (0..arity)
        .map(|slot| format!("p{slot}: ::core::primitive::bool"))
        .collect::<Vec<_>>()
        .join(", ");
    let source = format!("fn subject({parameters}) -> ::core::primitive::bool {{ {body} }}");
    let term = boolean::Program::parse(source.parse().unwrap())
        .unwrap()
        .lower();
    let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
    boolean::Quotation::new(term, bytes).unwrap()
}

fn capture(values: Vec<bool>, body: &str) -> vector::Captured {
    vector::Program::new(quotation(1, body))
        .unwrap()
        .capture(vector::Environment::new(values.len(), values).unwrap())
}

#[test]
fn admission_checks_the_actual_dependent_prefix() {
    for length in [0, 1, 2, usize::MAX] {
        match vector::Environment::new(length, vec![true, false]) {
            Ok(environment) => {
                assert_eq!(length, 2);
                assert_eq!(environment.values(), [true, false]);
            }
            Err(error) => {
                assert_ne!(length, 2);
                assert_eq!(
                    error,
                    vector::LengthError {
                        expected: length,
                        actual: 2
                    }
                );
            }
        }
    }
    let empty = vector::Environment::new(0, vec![]).unwrap();
    assert!(empty.is_empty());
    assert_eq!(empty.len(), 0);
}

#[test]
fn site_requires_exactly_its_selected_entry_scope() {
    for arity in 0..=8 {
        assert_eq!(
            vector::Program::new(quotation(arity, "true")).is_ok(),
            arity == 1
        );
    }
}

#[test]
fn constant_bodies_still_require_a_valid_dependent_argument() {
    for values in [vec![], vec![false], vec![true, false]] {
        let captured = capture(values, "true");
        let length = captured.environment().len();
        assert!(captured.apply(length).is_none());
        assert!(captured.apply(usize::MAX).is_none());
        for index in 0..length {
            assert!(captured.apply(index).unwrap().value());
        }
    }
}

#[test]
fn retained_results_identify_the_actual_code_and_environment() {
    let first = capture(vec![true, false], "p0");
    let second = capture(vec![false, true], "p0");
    let flipped = capture(vec![true, false], "!p0");
    for index in 0..2 {
        let result = first.apply(index).unwrap();
        assert!(std::ptr::eq(result.captured(), &first));
        assert_eq!(result.index(), index);
        assert_eq!(result.value(), first.environment().values()[index]);
        assert_ne!(result.value(), second.apply(index).unwrap().value());
        assert_ne!(result.value(), flipped.apply(index).unwrap().value());
    }
}

#[test]
fn retained_unary_source_lowers_to_its_exact_checked_target() {
    for body in ["true", "p0", "!p0"] {
        let captured = capture(vec![false, true], body);
        let quotation = captured.source().body();
        let lowered = quotation.source().lower();
        assert_eq!(quotation.source().arity(), 1);
        assert_eq!(lowered.arity(), quotation.checked_bytes().term().arity());
        lowered
            .check_bytes(1, quotation.checked_bytes().as_bytes())
            .unwrap();
    }
}

#[test]
fn capture_and_borrowed_application_preserve_owned_storage() {
    let values = vec![true, false, true];
    let buffer = values.as_ptr();
    let body = quotation(1, "!p0");
    let bytes = body.checked_bytes().as_bytes().as_ptr();
    let program = vector::Program::new(body).unwrap();
    let captured = program.capture(vector::Environment::new(3, values).unwrap());
    assert_eq!(captured.environment().values().as_ptr(), buffer);
    assert_eq!(
        captured.source().body().checked_bytes().as_bytes().as_ptr(),
        bytes
    );
    let first = captured.apply(0).unwrap();
    let last = captured.apply(2).unwrap();
    assert_eq!(first.captured().environment().values().as_ptr(), buffer);
    assert!(std::ptr::eq(first.captured(), last.captured()));
    assert_eq!(first.value(), last.value());
    assert_ne!(first.index(), last.index());
}

#[derive(Clone, Debug)]
enum Expression {
    Literal(bool),
    Input,
    Not(Box<Self>),
    And(Box<Self>, Box<Self>),
    If(Box<Self>, Box<Self>, Box<Self>),
}

impl Expression {
    fn source(&self) -> String {
        match self {
            Self::Literal(value) => value.to_string(),
            Self::Input => "p0".into(),
            Self::Not(value) => format!("!({})", value.source()),
            Self::And(left, right) => format!("({}) && ({})", left.source(), right.source()),
            Self::If(condition, yes, no) => format!(
                "if {} {{ {} }} else {{ {} }}",
                condition.source(),
                yes.source(),
                no.source()
            ),
        }
    }

    fn eval(&self, input: bool) -> bool {
        match self {
            Self::Literal(value) => *value,
            Self::Input => input,
            Self::Not(value) => !value.eval(input),
            Self::And(left, right) => left.eval(input) && right.eval(input),
            Self::If(condition, yes, no) => {
                if condition.eval(input) {
                    yes.eval(input)
                } else {
                    no.eval(input)
                }
            }
        }
    }
}

fn expression() -> impl Strategy<Value = Expression> {
    prop_oneof![
        any::<bool>().prop_map(Expression::Literal),
        Just(Expression::Input)
    ]
    .prop_recursive(3, 32, 3, |inner| {
        prop_oneof![
            inner
                .clone()
                .prop_map(|value| Expression::Not(Box::new(value))),
            (inner.clone(), inner.clone())
                .prop_map(|(left, right)| Expression::And(Box::new(left), Box::new(right))),
            (inner.clone(), inner.clone(), inner).prop_map(|(condition, yes, no)| Expression::If(
                Box::new(condition),
                Box::new(yes),
                Box::new(no)
            )),
        ]
    })
}

proptest! {
    #[test]
    fn application_preserves_the_complete_captured_interpretation(
        values in prop::collection::vec(any::<bool>(), 0..80),
        body in expression(),
    ) {
        let captured = capture(values.clone(), &body.source());
        prop_assert_eq!(captured.environment().len(), values.len());
        prop_assert_eq!(captured.environment().is_empty(), values.is_empty());
        prop_assert_eq!(captured.environment().values(), values.as_slice());
        for (index, input) in values.iter().copied().enumerate() {
            let result = captured.apply(index).unwrap();
            prop_assert!(std::ptr::eq(result.captured(), &captured));
            prop_assert_eq!(result.index(), index);
            prop_assert_eq!(result.value(), body.eval(input));
        }
        prop_assert!(captured.apply(values.len()).is_none());
        prop_assert!(captured.apply(usize::MAX).is_none());
    }
}
