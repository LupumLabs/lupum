//! Borrowed dependent fields preserve complete values and their storage owners.

use proptest::prelude::*;
use vav::telescope::{
    Context, Environment, Field, Value,
    substitution::{ExpansionError, Substitution, Term, View},
};

fn observe(value: &Value) -> (u8, usize, Vec<bool>) {
    match value {
        Value::Boolean(bit) => (0, usize::from(*bit), vec![]),
        Value::Length(length) => (1, *length, vec![]),
        Value::Vector(entries) => (2, entries.len(), entries.clone()),
    }
}

fn observations(view: &View<'_, '_>) -> Vec<(u8, usize, Vec<bool>)> {
    (0..view.context().fields().len())
        .map(|index| observe(view.get(index).unwrap()))
        .collect()
}

#[test]
fn diagonals_borrow_the_actual_buffer_and_literals_borrow_the_map() {
    let source = Context::new(vec![Field::Length, Field::Vector(0)]).unwrap();
    let target = Context::new(vec![
        Field::Length,
        Field::Vector(0),
        Field::Vector(0),
        Field::Length,
        Field::Vector(3),
        Field::Boolean,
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
            Term::Literal(Value::Boolean(true)),
        ],
    )
    .unwrap();
    let view = map.view(&input).unwrap();
    assert!(std::ptr::eq(view.context(), &target));
    assert!(std::ptr::eq(view.get(1).unwrap(), &input.values()[1]));
    assert!(std::ptr::eq(view.get(1).unwrap(), view.get(2).unwrap()));
    let Term::Literal(literal) = &map.terms()[4] else {
        panic!()
    };
    assert!(std::ptr::eq(view.get(4).unwrap(), literal));
    assert!(view.get(6).is_none());
    assert!(view.get(usize::MAX).is_none());
    assert!(matches!(
        map.apply(&input, 0),
        Err(ExpansionError::Entries { field: 1, .. })
    ));
    assert_eq!(
        observations(&view),
        map.apply(&input, 6)
            .unwrap()
            .values()
            .iter()
            .map(observe)
            .collect::<Vec<_>>()
    );
    let retained_field = {
        let temporary = map.view(&input).unwrap();
        temporary.get(1).unwrap()
    };
    assert!(std::ptr::eq(retained_field, &input.values()[1]));
    let retained_literal = {
        let temporary = map.view(&input).unwrap();
        temporary.get(4).unwrap()
    };
    assert!(std::ptr::eq(retained_literal, literal));
}

#[test]
fn equal_headers_do_not_merge_independent_coordinates() {
    for (first, second) in [(vec![false, true], vec![true, false]), (vec![], vec![])] {
        let source = Context::new(vec![
            Field::Length,
            Field::Vector(0),
            Field::Length,
            Field::Vector(2),
        ])
        .unwrap();
        let target = Context::new(vec![
            Field::Length,
            Field::Vector(0),
            Field::Length,
            Field::Vector(2),
            Field::Vector(2),
        ])
        .unwrap();
        let input = Environment::new(
            &source,
            vec![
                Value::Length(first.len()),
                Value::Vector(first),
                Value::Length(second.len()),
                Value::Vector(second),
            ],
        )
        .unwrap();
        let map = Substitution::new(
            &source,
            &target,
            vec![
                Term::Parameter(2),
                Term::Parameter(3),
                Term::Parameter(0),
                Term::Parameter(1),
                Term::Parameter(1),
            ],
        )
        .unwrap();
        let view = map.view(&input).unwrap();
        assert!(std::ptr::eq(view.get(1).unwrap(), &input.values()[3]));
        assert!(std::ptr::eq(view.get(3).unwrap(), &input.values()[1]));
        assert!(std::ptr::eq(view.get(3).unwrap(), view.get(4).unwrap()));
        assert!(!std::ptr::eq(view.get(1).unwrap(), view.get(3).unwrap()));
    }
}

#[test]
fn composition_preserves_values_without_identifying_route_specific_storage() {
    let source = Context::new(vec![Field::Length, Field::Vector(0)]).unwrap();
    let target = Context::new(vec![Field::Length, Field::Vector(0), Field::Vector(0)]).unwrap();
    let input =
        Environment::new(&source, vec![Value::Length(1), Value::Vector(vec![true])]).unwrap();
    let before = Substitution::new(
        &source,
        &target,
        vec![Term::Parameter(0), Term::Parameter(1), Term::Parameter(1)],
    )
    .unwrap();
    let after = Substitution::identity(&target);
    let composed = after.compose(&before, 0).unwrap();
    let middle = before.apply(&input, 2).unwrap();
    let direct = composed.view(&input).unwrap();
    let sequential = after.view(&middle).unwrap();
    assert_eq!(observations(&direct), observations(&sequential));
    assert!(std::ptr::eq(direct.get(1).unwrap(), direct.get(2).unwrap()));
    assert!(std::ptr::eq(direct.get(1).unwrap(), &input.values()[1]));
    assert!(!std::ptr::eq(
        sequential.get(1).unwrap(),
        sequential.get(2).unwrap()
    ));
    assert!(std::ptr::eq(
        sequential.get(1).unwrap(),
        &middle.values()[1]
    ));
    assert!(std::ptr::eq(
        sequential.get(2).unwrap(),
        &middle.values()[2]
    ));
}

#[test]
fn context_agreement_compares_dependencies_not_addresses_or_values() {
    let fields = vec![Field::Length, Field::Length, Field::Vector(0)];
    let source = Context::new(fields.clone()).unwrap();
    let equivalent = Context::new(fields).unwrap();
    let different = Context::new(vec![Field::Length, Field::Length, Field::Vector(1)]).unwrap();
    let map = Substitution::identity(&source);
    let values = || vec![Value::Length(0), Value::Length(0), Value::Vector(vec![])];
    let input = Environment::new(&equivalent, values()).unwrap();
    let other = Environment::new(&different, values()).unwrap();
    let view = map.view(&input).unwrap();
    assert_eq!(
        observations(&view),
        vec![(1, 0, vec![]), (1, 0, vec![]), (2, 0, vec![])]
    );
    assert!(map.view(&other).is_none());
}

#[test]
fn empty_views_and_type_only_fields_are_complete() {
    let context = Context::new(vec![]).unwrap();
    let input = Environment::new(&context, vec![]).unwrap();
    let identity = Substitution::identity(&context);
    let view = identity.view(&input).unwrap();
    assert!(view.get(0).is_none());
    assert!(view.get(usize::MAX).is_none());

    let target = Context::new(vec![Field::Length, Field::Boolean]).unwrap();
    let map = Substitution::new(
        &context,
        &target,
        vec![
            Term::Literal(Value::Length(usize::MAX)),
            Term::Literal(Value::Boolean(false)),
        ],
    )
    .unwrap();
    let view = map.view(&input).unwrap();
    assert_eq!(
        observations(&view),
        vec![(1, usize::MAX, vec![]), (0, 0, vec![])]
    );
}

proptest! {
    #[test]
    fn independent_prefixes_and_diagonals_match_owned_application(
        first in proptest::collection::vec(any::<bool>(), 0..32),
        second in proptest::collection::vec(any::<bool>(), 0..32),
        literal in proptest::collection::vec(any::<bool>(), 0..32),
        tag in any::<bool>(),
    ) {
        let source = Context::new(vec![
            Field::Length, Field::Vector(0), Field::Boolean,
            Field::Length, Field::Vector(3),
        ]).unwrap();
        let target = Context::new(vec![
            Field::Length, Field::Vector(0), Field::Boolean,
            Field::Length, Field::Vector(3), Field::Vector(3),
            Field::Length, Field::Vector(6),
        ]).unwrap();
        let cost = second.len() + 2 * first.len() + literal.len();
        let input = Environment::new(&source, vec![
            Value::Length(first.len()), Value::Vector(first), Value::Boolean(tag),
            Value::Length(second.len()), Value::Vector(second),
        ]).unwrap();
        let map = Substitution::new(&source, &target, vec![
            Term::Parameter(3), Term::Parameter(4), Term::Parameter(2),
            Term::Parameter(0), Term::Parameter(1), Term::Parameter(1),
            Term::Literal(Value::Length(literal.len())), Term::Literal(Value::Vector(literal)),
        ]).unwrap();
        let view = map.view(&input).unwrap();
        let owned = map.apply(&input, cost).unwrap();
        prop_assert_eq!(observations(&view), owned.values().iter().map(observe).collect::<Vec<_>>());
        for (index, term) in map.terms().iter().enumerate() {
            let original = match term {
                Term::Parameter(parameter) => &input.values()[*parameter],
                Term::Literal(value) => value,
            };
            prop_assert!(std::ptr::eq(view.get(index).unwrap(), original));
            if let Field::Vector(length) = target.fields()[index] {
                let Value::Length(expected) = view.get(length).unwrap() else { panic!() };
                let Value::Vector(entries) = view.get(index).unwrap() else { panic!() };
                prop_assert_eq!(*expected, entries.len());
            }
        }

        let identity = Substitution::identity(&source);
        let identity_view = identity.view(&input).unwrap();
        prop_assert_eq!(observations(&identity_view), input.values().iter().map(observe).collect::<Vec<_>>());
        let composed = map.compose(&identity, cost).unwrap();
        let composed_view = composed.view(&input).unwrap();
        prop_assert_eq!(observations(&composed_view), observations(&view));

        let final_context = Context::new(vec![
            Field::Boolean, Field::Length, Field::Vector(1), Field::Vector(1),
            Field::Length, Field::Vector(4),
        ]).unwrap();
        let after = Substitution::new(&target, &final_context, vec![
            Term::Parameter(2), Term::Parameter(3), Term::Parameter(4),
            Term::Parameter(5), Term::Parameter(6), Term::Parameter(7),
        ]).unwrap();
        let composed = after.compose(&map, cost).unwrap();
        let sequential = after.view(&owned).unwrap();
        let direct = composed.view(&input).unwrap();
        prop_assert_eq!(observations(&direct), observations(&sequential));
    }
}
