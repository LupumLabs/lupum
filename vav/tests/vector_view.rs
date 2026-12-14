//! Checked code retains the complete borrowed telescope and its selected coordinate.

use proptest::prelude::*;
use vav::{
    boolean,
    telescope::{Context, Environment, Field, Value, substitution::Substitution},
    vector,
};

fn program(body: &str) -> vector::Program {
    let source =
        format!("fn subject(p0: ::core::primitive::bool) -> ::core::primitive::bool {{ {body} }}");
    let term = boolean::Program::parse(source.parse().unwrap())
        .unwrap()
        .lower();
    let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
    vector::Program::new(boolean::Quotation::new(term, bytes).unwrap()).unwrap()
}

#[test]
fn binding_requires_a_vector_even_when_the_body_is_constant() {
    let context = Context::new(vec![
        Field::Boolean,
        Field::Length,
        Field::Vector(1),
        Field::Length,
        Field::Vector(3),
    ])
    .unwrap();
    let input = Environment::new(
        &context,
        vec![
            Value::Boolean(true),
            Value::Length(0),
            Value::Vector(vec![]),
            Value::Length(0),
            Value::Vector(vec![]),
        ],
    )
    .unwrap();
    let map = Substitution::identity(&context);
    for field in [0, 1, 3, 5, usize::MAX] {
        assert!(
            program("true")
                .capture_view(map.view(&input).unwrap(), field)
                .is_none()
        );
    }
    for field in [2, 4] {
        let captured = program("true")
            .capture_view(map.view(&input).unwrap(), field)
            .unwrap();
        assert_eq!(captured.field(), field);
        for position in 0..context.fields().len() {
            assert!(std::ptr::eq(
                captured.environment().get(position).unwrap(),
                &input.values()[position]
            ));
        }
        assert!(captured.apply(0).is_none());
        assert!(captured.apply(usize::MAX).is_none());
    }
}

#[test]
fn actual_source_field_index_and_unused_captures_survive_application() {
    let context = Context::new(vec![
        Field::Length,
        Field::Vector(0),
        Field::Length,
        Field::Vector(2),
        Field::Boolean,
    ])
    .unwrap();
    let input = Environment::new(
        &context,
        vec![
            Value::Length(2),
            Value::Vector(vec![false, true]),
            Value::Length(2),
            Value::Vector(vec![true, false]),
            Value::Boolean(true),
        ],
    )
    .unwrap();
    let map = Substitution::identity(&context);
    for (body, expected) in [
        ("p0", [true, false]),
        ("!p0", [false, true]),
        ("true", [true, true]),
        ("false", [false, false]),
    ] {
        let source = program(body);
        let bytes = source.body().checked_bytes().as_bytes().as_ptr();
        let captured = source.capture_view(map.view(&input).unwrap(), 3).unwrap();
        assert_eq!(
            captured.source().body().checked_bytes().as_bytes().as_ptr(),
            bytes
        );
        assert_eq!(captured.field(), 3);
        for (index, expected) in expected.into_iter().enumerate() {
            let result = captured.apply(index).unwrap();
            assert!(std::ptr::eq(result.captured(), &captured));
            assert_eq!(result.index(), index);
            assert_eq!(result.value(), expected);
            assert!(std::ptr::eq(
                result.captured().environment().context(),
                &context
            ));
            for field in 0..context.fields().len() {
                assert!(std::ptr::eq(
                    result.captured().environment().get(field).unwrap(),
                    &input.values()[field]
                ));
            }
        }
        assert!(captured.apply(2).is_none());
        assert!(captured.apply(usize::MAX).is_none());
    }
}

#[test]
fn selected_literals_and_diagonals_keep_their_original_storage() {
    use vav::telescope::substitution::Term;
    let source = Context::new(vec![Field::Length, Field::Vector(0)]).unwrap();
    let target = Context::new(vec![
        Field::Length,
        Field::Vector(0),
        Field::Vector(0),
        Field::Length,
        Field::Vector(3),
    ])
    .unwrap();
    let input = Environment::new(
        &source,
        vec![Value::Length(2), Value::Vector(vec![false, true])],
    )
    .unwrap();
    let map = Substitution::new(
        &source,
        &target,
        vec![
            Term::Parameter(0),
            Term::Parameter(1),
            Term::Parameter(1),
            Term::Literal(Value::Length(2)),
            Term::Literal(Value::Vector(vec![true, false])),
        ],
    )
    .unwrap();
    for field in [1, 2, 4] {
        let captured = program("p0")
            .capture_view(map.view(&input).unwrap(), field)
            .unwrap();
        assert!(std::ptr::eq(
            captured.environment().get(1).unwrap(),
            captured.environment().get(2).unwrap()
        ));
        let original = if field == 4 {
            let Term::Literal(value) = &map.terms()[4] else {
                panic!()
            };
            value
        } else {
            &input.values()[1]
        };
        assert!(std::ptr::eq(
            captured.environment().get(field).unwrap(),
            original
        ));
        let Value::Vector(entries) = original else {
            panic!()
        };
        for (index, &entry) in entries.iter().enumerate() {
            assert_eq!(captured.apply(index).unwrap().value(), entry);
        }
    }
}

proptest! {
    #[test]
    fn borrowed_and_owned_selection_preserve_all_unary_functions(
        first in prop::collection::vec(any::<bool>(), 0..40),
        second in prop::collection::vec(any::<bool>(), 0..40),
        field in prop::sample::select(vec![1usize, 3]),
        body in prop::sample::select(vec!["p0", "!p0", "true", "false"]),
        witness in any::<bool>(),
    ) {
        let context = Context::new(vec![Field::Length, Field::Vector(0),
            Field::Length, Field::Vector(2), Field::Boolean]).unwrap();
        let selected = if field == 1 { first.clone() } else { second.clone() };
        let input = Environment::new(&context, vec![Value::Length(first.len()), Value::Vector(first),
            Value::Length(second.len()), Value::Vector(second), Value::Boolean(witness)]).unwrap();
        let map = Substitution::identity(&context);
        let borrowed = program(body).capture_view(map.view(&input).unwrap(), field).unwrap();
        let owned = program(body).capture(vector::Environment::new(selected.len(), selected.clone()).unwrap());
        for (index, bit) in selected.into_iter().enumerate() {
            let result = borrowed.apply(index).unwrap();
            let expected = match body { "p0" => bit, "!p0" => !bit, "true" => true, _ => false };
            prop_assert_eq!(result.value(), expected);
            prop_assert_eq!(result.value(), owned.apply(index).unwrap().value());
            prop_assert_eq!(result.index(), index);
            prop_assert_eq!(result.captured().field(), field);
        }
        prop_assert!(borrowed.apply(owned.environment().len()).is_none());
        prop_assert!(borrowed.apply(usize::MAX).is_none());
        for field in 0..context.fields().len() {
            prop_assert!(std::ptr::eq(borrowed.environment().get(field).unwrap(), &input.values()[field]));
        }
    }
}
