//! Complete dependent substitution, resource preflight, and composition laws.

use proptest::prelude::*;
use vav::telescope::{
    Context, Environment, Field, Value,
    substitution::{Error, ExpansionError, Length, Substitution, Term},
};

fn pair() -> Context {
    Context::new(vec![Field::Length, Field::Vector(0)]).unwrap()
}

fn observe(environment: &Environment<'_>) -> Vec<(u8, usize, Vec<bool>)> {
    environment
        .values()
        .iter()
        .map(|value| match value {
            Value::Boolean(bit) => (0, usize::from(*bit), vec![]),
            Value::Length(length) => (1, *length, vec![]),
            Value::Vector(entries) => (2, entries.len(), entries.clone()),
        })
        .collect()
}

fn copy_term(term: &Term) -> Term {
    match term {
        Term::Parameter(index) => Term::Parameter(*index),
        Term::Literal(Value::Boolean(bit)) => Term::Literal(Value::Boolean(*bit)),
        Term::Literal(Value::Length(length)) => Term::Literal(Value::Length(*length)),
        Term::Literal(Value::Vector(entries)) => Term::Literal(Value::Vector(entries.clone())),
    }
}

fn copy_terms(terms: &[Term]) -> Vec<Term> {
    terms.iter().map(copy_term).collect()
}

#[test]
fn admission_checks_count_then_every_field_in_order() {
    let source = pair();
    let target = pair();
    assert!(matches!(
        Substitution::new(&source, &target, vec![Term::Parameter(usize::MAX)]),
        Err(Error::Count {
            expected: 2,
            actual: 1
        })
    ));
    assert!(matches!(
        Substitution::new(
            &source,
            &target,
            vec![Term::Parameter(usize::MAX), Term::Parameter(usize::MAX)]
        ),
        Err(Error::Parameter {
            field: 0,
            parameter: usize::MAX
        })
    ));
    assert!(matches!(
        Substitution::new(
            &source,
            &target,
            vec![
                Term::Literal(Value::Boolean(false)),
                Term::Parameter(usize::MAX)
            ]
        ),
        Err(Error::Kind(0))
    ));
    assert!(matches!(
        Substitution::new(
            &source,
            &target,
            vec![Term::Parameter(0), Term::Parameter(0)]
        ),
        Err(Error::Kind(1))
    ));
}

#[test]
fn dependent_projection_requires_the_same_length_expression() {
    let source = Context::new(vec![Field::Length, Field::Length, Field::Vector(0)]).unwrap();
    let target = pair();
    let input = Environment::new(
        &source,
        vec![Value::Length(0), Value::Length(0), Value::Vector(vec![])],
    )
    .unwrap();
    assert!(matches!(
        Substitution::new(
            &source,
            &target,
            vec![Term::Parameter(1), Term::Parameter(2)]
        ),
        Err(Error::Length {
            field: 1,
            expected: Length::Parameter(1),
            actual: Length::Parameter(0)
        })
    ));
    assert!(matches!(
        Substitution::new(
            &source,
            &target,
            vec![Term::Literal(Value::Length(0)), Term::Parameter(2)]
        ),
        Err(Error::Length {
            field: 1,
            expected: Length::Literal(0),
            actual: Length::Parameter(0)
        })
    ));
    assert!(matches!(
        Substitution::new(
            &source,
            &target,
            vec![Term::Parameter(0), Term::Literal(Value::Vector(vec![]))]
        ),
        Err(Error::Length {
            field: 1,
            expected: Length::Parameter(0),
            actual: Length::Literal(0)
        })
    ));
    let admitted = Substitution::new(
        &source,
        &target,
        vec![Term::Parameter(0), Term::Parameter(2)],
    )
    .unwrap();
    assert_eq!(
        observe(&admitted.apply(&input, 0).unwrap()),
        vec![(1, 0, vec![]), (2, 0, vec![])]
    );
}

#[test]
fn closed_vectors_bind_only_their_exact_literal_length() {
    let source = Context::new(vec![]).unwrap();
    let target = pair();
    assert!(matches!(
        Substitution::new(
            &source,
            &target,
            vec![
                Term::Literal(Value::Length(usize::MAX)),
                Term::Literal(Value::Vector(vec![]))
            ]
        ),
        Err(Error::Length {
            expected: Length::Literal(usize::MAX),
            actual: Length::Literal(0),
            ..
        })
    ));
    let entries = vec![true, false, true];
    let allocation = entries.as_ptr();
    let substitution = Substitution::new(
        &source,
        &target,
        vec![
            Term::Literal(Value::Length(3)),
            Term::Literal(Value::Vector(entries)),
        ],
    )
    .unwrap();
    let Term::Literal(Value::Vector(retained)) = &substitution.terms()[1] else {
        panic!()
    };
    assert_eq!(retained.as_ptr(), allocation);
    let input = Environment::new(&source, vec![]).unwrap();
    let output = substitution.apply(&input, 3).unwrap();
    assert!(std::ptr::eq(output.context(), &target));
    assert_eq!(
        observe(&output),
        vec![(1, 3, vec![]), (2, 3, vec![true, false, true])]
    );
}

#[test]
fn diagonal_copies_share_one_allowance_and_preserve_inputs_on_refusal() {
    let source = pair();
    let target = Context::new(vec![Field::Length, Field::Vector(0), Field::Vector(0)]).unwrap();
    let input = Environment::new(
        &source,
        vec![Value::Length(2), Value::Vector(vec![true, false])],
    )
    .unwrap();
    let substitution = Substitution::new(
        &source,
        &target,
        vec![Term::Parameter(0), Term::Parameter(1), Term::Parameter(1)],
    )
    .unwrap();
    let before = observe(&input);
    assert!(matches!(
        substitution.apply(&input, 3),
        Err(ExpansionError::Entries {
            field: 2,
            required: 2,
            remaining: 1
        })
    ));
    assert_eq!(observe(&input), before);
    let output = substitution.apply(&input, 4).unwrap();
    assert_eq!(
        observe(&output),
        vec![
            (1, 2, vec![]),
            (2, 2, vec![true, false]),
            (2, 2, vec![true, false])
        ]
    );
    let Value::Vector(first) = &output.values()[1] else {
        panic!()
    };
    let Value::Vector(second) = &output.values()[2] else {
        panic!()
    };
    assert_ne!(first.as_ptr(), second.as_ptr());
}

#[test]
fn context_matching_uses_all_declarations_and_precedes_copy_limits() {
    let source = Context::new(vec![Field::Length, Field::Length, Field::Vector(0)]).unwrap();
    let different = Context::new(vec![Field::Length, Field::Length, Field::Vector(1)]).unwrap();
    let same = Context::new(source.fields().to_vec()).unwrap();
    let input = Environment::new(
        &different,
        vec![
            Value::Length(1),
            Value::Length(1),
            Value::Vector(vec![true]),
        ],
    )
    .unwrap();
    let identity = Substitution::identity(&source);
    assert!(matches!(
        identity.apply(&input, 0),
        Err(ExpansionError::Context)
    ));
    assert!(matches!(
        identity.compose(&Substitution::identity(&different), 0),
        Err(ExpansionError::Context)
    ));
    let input = Environment::new(
        &same,
        vec![
            Value::Length(1),
            Value::Length(1),
            Value::Vector(vec![true]),
        ],
    )
    .unwrap();
    assert_eq!(
        observe(&identity.apply(&input, 1).unwrap()),
        observe(&input)
    );
}

#[test]
fn composition_counts_each_resulting_literal_and_retains_the_target() {
    let source = Context::new(vec![]).unwrap();
    let middle = pair();
    let target = Context::new(vec![Field::Length, Field::Vector(0), Field::Vector(0)]).unwrap();
    let before = Substitution::new(
        &source,
        &middle,
        vec![
            Term::Literal(Value::Length(2)),
            Term::Literal(Value::Vector(vec![false, true])),
        ],
    )
    .unwrap();
    let after = Substitution::new(
        &middle,
        &target,
        vec![Term::Parameter(0), Term::Parameter(1), Term::Parameter(1)],
    )
    .unwrap();
    assert!(matches!(
        after.compose(&before, 3),
        Err(ExpansionError::Entries {
            field: 2,
            required: 2,
            remaining: 1
        })
    ));
    let composed = after.compose(&before, 4).unwrap();
    assert!(std::ptr::eq(composed.source(), &source));
    assert!(std::ptr::eq(composed.target(), &target));
    let input = Environment::new(&source, vec![]).unwrap();
    assert_eq!(
        observe(&composed.apply(&input, 4).unwrap()),
        observe(&after.apply(&before.apply(&input, 2).unwrap(), 4).unwrap())
    );
}

#[test]
fn empty_and_scalar_maps_need_no_entry_allowance() {
    let empty = Context::new(vec![]).unwrap();
    let scalar = Context::new(vec![Field::Boolean, Field::Length]).unwrap();
    let input = Environment::new(&empty, vec![]).unwrap();
    let constants = Substitution::new(
        &empty,
        &scalar,
        vec![
            Term::Literal(Value::Boolean(true)),
            Term::Literal(Value::Length(usize::MAX)),
        ],
    )
    .unwrap();
    assert_eq!(
        observe(&constants.apply(&input, 0).unwrap()),
        vec![(0, 1, vec![]), (1, usize::MAX, vec![])]
    );
    let discard = Substitution::new(&scalar, &empty, vec![]).unwrap();
    let composed = discard.compose(&constants, 0).unwrap();
    assert!(composed.apply(&input, 0).unwrap().values().is_empty());
}

#[test]
fn reordered_dependent_composition_preserves_equal_length_indices() {
    let source = Context::new(vec![
        Field::Boolean,
        Field::Length,
        Field::Length,
        Field::Vector(2),
        Field::Vector(1),
    ])
    .unwrap();
    let middle = Context::new(vec![
        Field::Length,
        Field::Boolean,
        Field::Vector(0),
        Field::Length,
        Field::Vector(3),
    ])
    .unwrap();
    let target = Context::new(vec![
        Field::Boolean,
        Field::Length,
        Field::Vector(1),
        Field::Length,
        Field::Vector(3),
    ])
    .unwrap();
    let input = Environment::new(
        &source,
        vec![
            Value::Boolean(true),
            Value::Length(2),
            Value::Length(2),
            Value::Vector(vec![true, false]),
            Value::Vector(vec![false, true]),
        ],
    )
    .unwrap();
    let before = Substitution::new(
        &source,
        &middle,
        vec![
            Term::Parameter(2),
            Term::Parameter(0),
            Term::Parameter(3),
            Term::Parameter(1),
            Term::Parameter(4),
        ],
    )
    .unwrap();
    let after = Substitution::new(
        &middle,
        &target,
        vec![
            Term::Parameter(1),
            Term::Parameter(3),
            Term::Parameter(4),
            Term::Parameter(0),
            Term::Parameter(2),
        ],
    )
    .unwrap();
    assert!(matches!(
        Substitution::new(
            &source,
            &target,
            vec![
                Term::Parameter(0),
                Term::Parameter(1),
                Term::Parameter(3),
                Term::Parameter(2),
                Term::Parameter(4),
            ],
        ),
        Err(Error::Length {
            field: 2,
            expected: Length::Parameter(1),
            actual: Length::Parameter(2),
        })
    ));
    let composed = after.compose(&before, 0).unwrap();
    assert_eq!(
        observe(&composed.apply(&input, 4).unwrap()),
        observe(&after.apply(&before.apply(&input, 4).unwrap(), 4).unwrap())
    );
}

#[test]
fn applied_output_outlives_source_input_and_map() {
    let target = pair();
    let output = {
        let source = pair();
        let input = Environment::new(
            &source,
            vec![Value::Length(2), Value::Vector(vec![true, false])],
        )
        .unwrap();
        let substitution = Substitution::new(
            &source,
            &target,
            vec![Term::Parameter(0), Term::Parameter(1)],
        )
        .unwrap();
        substitution.apply(&input, 2).unwrap()
    };
    assert!(std::ptr::eq(output.context(), &target));
    assert_eq!(
        observe(&output),
        vec![(1, 2, vec![]), (2, 2, vec![true, false])]
    );
}

fn groups(count: usize) -> Context {
    Context::new(
        (0..count)
            .flat_map(|group| [Field::Boolean, Field::Length, Field::Vector(group * 3 + 1)])
            .collect(),
    )
    .unwrap()
}

fn group_terms(specs: &[(bool, usize, bool, Vec<bool>)], source_groups: usize) -> Vec<Term> {
    specs
        .iter()
        .flat_map(|(project, index, bit, entries)| {
            if *project {
                let start = (index % source_groups) * 3;
                [
                    Term::Parameter(start),
                    Term::Parameter(start + 1),
                    Term::Parameter(start + 2),
                ]
            } else {
                [
                    Term::Literal(Value::Boolean(*bit)),
                    Term::Literal(Value::Length(entries.len())),
                    Term::Literal(Value::Vector(entries.clone())),
                ]
            }
        })
        .collect()
}

fn specs() -> impl Strategy<Value = Vec<(bool, usize, bool, Vec<bool>)>> {
    prop::collection::vec(
        (
            any::<bool>(),
            any::<usize>(),
            any::<bool>(),
            prop::collection::vec(any::<bool>(), 0..16),
        ),
        1..10,
    )
}

proptest! {
    #[test]
    fn complete_substitution_obeys_identity_and_composition(
        data in prop::collection::vec((any::<bool>(), prop::collection::vec(any::<bool>(), 0..16)), 1..10),
        first in specs(), second in specs(), third in specs(),
    ) {
        let source = groups(data.len());
        let middle = groups(first.len());
        let target = groups(second.len());
        let final_context = groups(third.len());
        let values = data.iter().flat_map(|(bit, entries)| [Value::Boolean(*bit), Value::Length(entries.len()), Value::Vector(entries.clone())]).collect();
        let input = Environment::new(&source, values).unwrap();
        let before = Substitution::new(&source, &middle, group_terms(&first, data.len())).unwrap();
        let after = Substitution::new(&middle, &target, group_terms(&second, first.len())).unwrap();
        let last = Substitution::new(&target, &final_context, group_terms(&third, second.len())).unwrap();
        let composed = after.compose(&before, usize::MAX).unwrap();
        let sequential = after.apply(&before.apply(&input, usize::MAX).unwrap(), usize::MAX).unwrap();
        let direct = composed.apply(&input, usize::MAX).unwrap();
        let readmitted = Substitution::new(&source, &target, copy_terms(composed.terms())).unwrap();
        let readmitted_direct = readmitted.apply(&input, usize::MAX).unwrap();
        prop_assert_eq!(observe(&direct), observe(&sequential));
        prop_assert_eq!(observe(&readmitted_direct), observe(&direct));
        prop_assert_eq!(observe(&Substitution::identity(&source).apply(&input, usize::MAX).unwrap()), observe(&input));
        prop_assert_eq!(observe(&after.compose(&Substitution::identity(&middle), usize::MAX).unwrap().apply(&before.apply(&input, usize::MAX).unwrap(), usize::MAX).unwrap()), observe(&direct));
        let left = last.compose(&after, usize::MAX).unwrap().compose(&before, usize::MAX).unwrap();
        let right = last.compose(&composed, usize::MAX).unwrap();
        prop_assert_eq!(observe(&left.apply(&input, usize::MAX).unwrap()), observe(&right.apply(&input, usize::MAX).unwrap()));
        let copied: Vec<Value> = direct.values().iter().map(|value| match value {
            Value::Boolean(bit) => Value::Boolean(*bit),
            Value::Length(length) => Value::Length(*length),
            Value::Vector(entries) => Value::Vector(entries.clone()),
        }).collect();
        prop_assert!(Environment::new(&target, copied).is_ok());
    }

    #[test]
    fn application_and_composition_charge_exactly_one_copy_budget(
        entries in prop::collection::vec(any::<bool>(), 0..8),
        copies in 1usize..5,
    ) {
        let source = pair();
        let input = Environment::new(
            &source,
            vec![Value::Length(entries.len()), Value::Vector(entries.clone())],
        ).unwrap();
        let target = Context::new(
            std::iter::once(Field::Length)
                .chain((0..copies).map(|_| Field::Vector(0)))
                .collect(),
        ).unwrap();
        let terms = std::iter::once(Term::Parameter(0))
            .chain((0..copies).map(|_| Term::Parameter(1)))
            .collect();
        let substitution = Substitution::new(&source, &target, terms).unwrap();
        let required = entries.len() * copies;
        prop_assert_eq!(observe(&substitution.apply(&input, required).unwrap()).len(), copies + 1);
        if required > 0 {
            assert!(matches!(
                substitution.apply(&input, required - 1),
                Err(ExpansionError::Entries { field, required: needed, remaining })
                    if field == copies && needed == entries.len() && remaining == entries.len() - 1
            ));
        }

        let empty = Context::new(vec![]).unwrap();
        let middle = pair();
        let before = Substitution::new(
            &empty,
            &middle,
            vec![
                Term::Literal(Value::Length(entries.len())),
                Term::Literal(Value::Vector(entries.clone())),
            ],
        ).unwrap();
        let after = Substitution::new(
            &middle,
            &target,
            std::iter::once(Term::Parameter(0))
                .chain((0..copies).map(|_| Term::Parameter(1)))
                .collect(),
        ).unwrap();
        let composed = after.compose(&before, required).unwrap();
        let empty_input = Environment::new(&empty, vec![]).unwrap();
        prop_assert_eq!(
            observe(&composed.apply(&empty_input, required).unwrap()).len(),
            copies + 1
        );
        if required > 0 {
            assert!(matches!(
                after.compose(&before, required - 1),
                Err(ExpansionError::Entries { field, required: needed, remaining })
                    if field == copies && needed == entries.len() && remaining == entries.len() - 1
            ));
        }
    }
}
