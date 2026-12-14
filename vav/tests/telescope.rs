//! Ordered formation and complete dependent environment admission.

use proptest::prelude::*;
use vav::telescope::{Context, ContextError, Environment, Error, Field, Value};

#[test]
fn vector_types_require_an_actual_earlier_length_field() {
    for (fields, field, length) in [
        (vec![Field::Vector(0)], 0, 0),
        (vec![Field::Vector(1), Field::Length], 0, 1),
        (vec![Field::Boolean, Field::Vector(0)], 1, 0),
        (
            vec![Field::Length, Field::Vector(usize::MAX)],
            1,
            usize::MAX,
        ),
        (
            vec![Field::Length, Field::Vector(0), Field::Vector(1)],
            2,
            1,
        ),
    ] {
        assert!(
            matches!(Context::new(fields), Err(error) if error == ContextError { field, length })
        );
    }
    let context = Context::new(vec![Field::Length, Field::Vector(0), Field::Vector(0)]).unwrap();
    assert_eq!(
        context.fields(),
        &[Field::Length, Field::Vector(0), Field::Vector(0)]
    );
}

#[test]
fn count_precedes_field_errors_and_fields_follow_declaration_order() {
    let context = Context::new(vec![Field::Boolean, Field::Length, Field::Vector(1)]).unwrap();
    assert!(matches!(
        Environment::new(&context, vec![Value::Length(3)]),
        Err(Error::Count {
            expected: 3,
            actual: 1
        })
    ));
    assert!(matches!(
        Environment::new(
            &context,
            vec![
                Value::Length(3),
                Value::Boolean(false),
                Value::Vector(vec![])
            ]
        ),
        Err(Error::Kind(0))
    ));
    assert!(matches!(
        Environment::new(
            &context,
            vec![
                Value::Boolean(true),
                Value::Boolean(false),
                Value::Vector(vec![])
            ]
        ),
        Err(Error::Kind(1))
    ));
}

#[test]
fn each_vector_uses_its_declared_prefix_even_when_another_length_fits() {
    let context = Context::new(vec![Field::Length, Field::Length, Field::Vector(0)]).unwrap();
    assert!(matches!(
        Environment::new(
            &context,
            vec![
                Value::Length(0),
                Value::Length(1),
                Value::Vector(vec![true])
            ]
        ),
        Err(Error::Length {
            field: 2,
            expected: 0,
            actual: 1
        })
    ));
    let environment = Environment::new(
        &context,
        vec![Value::Length(0), Value::Length(1), Value::Vector(vec![])],
    )
    .unwrap();
    assert!(matches!(environment.values()[1], Value::Length(1)));
}

#[test]
fn scalar_values_cannot_replace_a_vector_field() {
    let context = Context::new(vec![Field::Length, Field::Vector(0)]).unwrap();
    for value in [Value::Boolean(false), Value::Length(0)] {
        assert!(matches!(
            Environment::new(&context, vec![Value::Length(0), value]),
            Err(Error::Kind(1))
        ));
    }
}

#[test]
fn complete_capture_keeps_empty_prefixes_and_moves_vector_storage() {
    let context = Context::new(vec![
        Field::Boolean,
        Field::Length,
        Field::Vector(1),
        Field::Length,
        Field::Vector(3),
    ])
    .unwrap();
    let entries = vec![false, true, false];
    let storage = entries.as_ptr();
    let environment = Environment::new(
        &context,
        vec![
            Value::Boolean(true),
            Value::Length(0),
            Value::Vector(vec![]),
            Value::Length(3),
            Value::Vector(entries),
        ],
    )
    .unwrap();
    assert!(std::ptr::eq(environment.context(), &context));
    assert!(matches!(environment.values()[0], Value::Boolean(true)));
    let Value::Vector(entries) = &environment.values()[4] else {
        panic!("vector field");
    };
    assert_eq!(entries.as_ptr(), storage);
    assert_eq!(entries, &[false, true, false]);
}

#[test]
fn empty_context_and_uninhabited_machine_length_are_distinct() {
    let empty = Context::new(vec![]).unwrap();
    assert!(
        Environment::new(&empty, vec![])
            .unwrap()
            .values()
            .is_empty()
    );
    let context = Context::new(vec![Field::Length, Field::Vector(0)]).unwrap();
    assert!(matches!(
        Environment::new(
            &context,
            vec![Value::Length(usize::MAX), Value::Vector(vec![])]
        ),
        Err(Error::Length {
            field: 1,
            expected: usize::MAX,
            actual: 0
        })
    ));
}

proptest! {
    #[test]
    fn admission_preserves_every_declared_dependent_field(
        groups in prop::collection::vec((any::<bool>(), prop::collection::vec(any::<bool>(), 0..40)), 0..20),
    ) {
        let mut fields = Vec::new();
        let mut values = Vec::new();
        for (bit, entries) in &groups {
            let length = fields.len() + 1;
            fields.extend([Field::Boolean, Field::Length, Field::Vector(length), Field::Vector(length)]);
            values.extend([Value::Boolean(*bit), Value::Length(entries.len()),
                Value::Vector(entries.clone()), Value::Vector(entries.clone())]);
        }
        let context = Context::new(fields).unwrap();
        let environment = Environment::new(&context, values).unwrap();
        for (index, (bit, entries)) in groups.iter().enumerate() {
            prop_assert!(matches!(environment.values()[index * 4], Value::Boolean(actual) if actual == *bit));
            prop_assert!(matches!(environment.values()[index * 4 + 1], Value::Length(actual) if actual == entries.len()));
            for offset in [2, 3] {
                let Value::Vector(actual) = &environment.values()[index * 4 + offset] else { unreachable!() };
                prop_assert_eq!(actual, entries);
            }
        }
    }
}
