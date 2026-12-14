//! Actual telescope substitutions interpret free paths without identifying them.

use potentia::{Endpoint, Incidence, PathError, Quiv};
use vav::{
    boolean,
    quiver::{BindingError, InterpretError, Telescope, ViewError},
    telescope::{
        Context, Environment, Field, Value,
        substitution::{Error, ExpansionError, Length, Substitution, Term, View},
    },
    vector,
};

#[derive(Debug, PartialEq, Eq)]
enum Observed<'a> {
    Boolean(bool),
    Length(usize),
    Vector(&'a [bool]),
}
fn value(value: &Value) -> Observed<'_> {
    match value {
        Value::Boolean(bit) => Observed::Boolean(*bit),
        Value::Length(length) => Observed::Length(*length),
        Value::Vector(entries) => Observed::Vector(entries),
    }
}
fn values<'a>(input: &'a Environment<'_>) -> Vec<Observed<'a>> {
    input.values().iter().map(value).collect()
}
fn view_values<'a>(view: &'a View<'_, '_>) -> Vec<Observed<'a>> {
    (0..view.context().fields().len())
        .map(|index| value(view.get(index).unwrap()))
        .collect()
}
#[derive(Debug, PartialEq, Eq)]
enum Expression<'a> {
    Parameter(usize),
    Literal(Observed<'a>),
}
fn terms<'a>(map: &'a Substitution<'_, '_>) -> Vec<Expression<'a>> {
    map.terms()
        .iter()
        .map(|term| match term {
            Term::Parameter(index) => Expression::Parameter(*index),
            Term::Literal(literal) => Expression::Literal(value(literal)),
        })
        .collect()
}
fn pair() -> Context {
    Context::new(vec![Field::Length, Field::Vector(0)]).unwrap()
}
fn negate() -> vector::Program {
    let term = boolean::Program::parse(
        "fn negate(input: ::core::primitive::bool) -> ::core::primitive::bool { !input }"
            .parse()
            .unwrap(),
    )
    .unwrap()
    .lower();
    let bytes = term.agda().unwrap().as_str().as_bytes().to_vec();
    vector::Program::new(boolean::Quotation::new(term, bytes).unwrap()).unwrap()
}

#[test]
fn dependent_reordering_and_diagonal_feed_the_actual_checked_vector_program() {
    let source = Context::new(vec![
        Field::Boolean,
        Field::Length,
        Field::Vector(1),
        Field::Length,
        Field::Vector(3),
    ])
    .unwrap();
    let middle = Context::new(vec![
        Field::Length,
        Field::Vector(0),
        Field::Boolean,
        Field::Length,
        Field::Vector(3),
    ])
    .unwrap();
    let target = Context::new(vec![
        Field::Length,
        Field::Vector(0),
        Field::Vector(0),
        Field::Boolean,
        Field::Length,
        Field::Vector(4),
    ])
    .unwrap();
    let reorder = Substitution::new(
        &source,
        &middle,
        vec![
            Term::Parameter(3),
            Term::Parameter(4),
            Term::Parameter(0),
            Term::Parameter(1),
            Term::Parameter(2),
        ],
    )
    .unwrap();
    let diagonal = Substitution::new(
        &middle,
        &target,
        vec![
            Term::Parameter(0),
            Term::Parameter(1),
            Term::Parameter(1),
            Term::Parameter(2),
            Term::Parameter(3),
            Term::Parameter(4),
        ],
    )
    .unwrap();
    let q = Quiv::new(
        [&source, &middle, &target],
        [Incidence::new(0, 1), Incidence::new(1, 2)],
    )
    .unwrap();
    let interpretation = Telescope::new(&q, [&reorder, &diagonal]).unwrap();
    let input = Environment::new(
        &source,
        vec![
            Value::Boolean(true),
            Value::Length(2),
            Value::Vector(vec![false, true]),
            Value::Length(2),
            Value::Vector(vec![true, false]),
        ],
    )
    .unwrap();
    let f = q.arrow(0).unwrap().path::<4>().unwrap();
    let g = q.arrow(1).unwrap().path::<4>().unwrap();
    let path = f.then(&g).unwrap();
    let image = interpretation.interpret(&path, 0).unwrap();
    assert!(std::ptr::eq(image.interpretation(), &interpretation));
    assert_eq!(image.path(), &path);
    assert!(std::ptr::eq(image.substitution().source(), &source));
    assert!(std::ptr::eq(image.substitution().target(), &target));
    assert_eq!(image.copied_entries(), 0);
    let view = image.view(&input).unwrap();
    assert!(std::ptr::eq(view.context(), &target));
    assert!(std::ptr::eq(view.get(1).unwrap(), &input.values()[4]));
    assert!(std::ptr::eq(view.get(1).unwrap(), view.get(2).unwrap()));
    assert!(std::ptr::eq(view.get(5).unwrap(), &input.values()[2]));
    let captured = negate().capture_view(view, 1).unwrap();
    assert!(!captured.apply(0).unwrap().value());
    assert!(captured.apply(1).unwrap().value());
    assert!(captured.apply(2).is_none());
    assert!(captured.apply(usize::MAX).is_none());
    let sequential = diagonal
        .apply(&reorder.apply(&input, 4).unwrap(), 6)
        .unwrap();
    assert_eq!(view_values(captured.environment()), values(&sequential));
    assert_eq!(
        terms(image.substitution()),
        terms(&diagonal.compose(&reorder, 0).unwrap())
    );
}

#[test]
fn binding_checks_both_exact_owners_and_retains_borrowed_generators() {
    let source = pair();
    let source_alias = pair();
    let target = pair();
    let target_alias = pair();
    let q = Quiv::new([&source, &target], [Incidence::new(0, 1)]).unwrap();
    let wrong_source = Substitution::new(
        &source_alias,
        &target,
        vec![Term::Parameter(0), Term::Parameter(1)],
    )
    .unwrap();
    let wrong_target = Substitution::new(
        &source,
        &target_alias,
        vec![Term::Parameter(0), Term::Parameter(1)],
    )
    .unwrap();
    assert_eq!(
        Telescope::new(&q, [&wrong_source]).err(),
        Some(BindingError {
            arrow: 0,
            endpoint: Endpoint::Source
        })
    );
    assert_eq!(
        Telescope::new(&q, [&wrong_target]).err(),
        Some(BindingError {
            arrow: 0,
            endpoint: Endpoint::Target
        })
    );
    let generator = Substitution::new(
        &source,
        &target,
        vec![Term::Parameter(0), Term::Parameter(1)],
    )
    .unwrap();
    let interpretation = Telescope::new(&q, [&generator]).unwrap();
    assert!(std::ptr::eq(interpretation.quiv(), &q));
    assert!(std::ptr::eq(
        interpretation.generator(q.arrow(0).unwrap()).unwrap(),
        &generator
    ));
    assert_eq!(
        terms(&wrong_source),
        vec![Expression::Parameter(0), Expression::Parameter(1)]
    );
    assert_eq!(terms(&wrong_target), terms(&generator));
}

#[test]
fn malformed_complete_field_maps_refuse_before_generator_registration() {
    let source = Context::new(vec![Field::Length, Field::Length, Field::Vector(0)]).unwrap();
    let target = pair();
    assert_eq!(
        Substitution::new(&source, &target, vec![Term::Parameter(0)]).err(),
        Some(Error::Count {
            expected: 2,
            actual: 1
        })
    );
    assert_eq!(
        Substitution::new(
            &source,
            &target,
            vec![Term::Parameter(usize::MAX), Term::Parameter(2)]
        )
        .err(),
        Some(Error::Parameter {
            field: 0,
            parameter: usize::MAX
        })
    );
    assert_eq!(
        Substitution::new(
            &source,
            &target,
            vec![Term::Literal(Value::Boolean(false)), Term::Parameter(2)]
        )
        .err(),
        Some(Error::Kind(0))
    );
    assert_eq!(
        Substitution::new(
            &source,
            &target,
            vec![Term::Parameter(1), Term::Parameter(2)]
        )
        .err(),
        Some(Error::Length {
            field: 1,
            expected: Length::Parameter(1),
            actual: Length::Parameter(0)
        })
    );
    let input = Environment::new(
        &source,
        vec![Value::Length(0), Value::Length(0), Value::Vector(vec![])],
    )
    .unwrap();
    let valid = Substitution::new(
        &source,
        &target,
        vec![Term::Parameter(0), Term::Parameter(2)],
    )
    .unwrap();
    let q = Quiv::new([&source, &target], [Incidence::new(0, 1)]).unwrap();
    let interpretation = Telescope::new(&q, [&valid]).unwrap();
    let path = q.arrow(0).unwrap().path::<1>().unwrap();
    let image = interpretation.interpret(&path, 0).unwrap();
    assert_eq!(
        view_values(&image.view(&input).unwrap()),
        vec![Observed::Length(0), Observed::Vector(&[])]
    );
}

#[test]
fn foreign_carriers_and_structurally_equal_input_owners_refuse() {
    let context = pair();
    let alias = pair();
    let map = Substitution::identity(&context);
    let q = Quiv::new([&context], [Incidence::new(0, 0)]).unwrap();
    let foreign = Quiv::new([&context], [Incidence::new(0, 0)]).unwrap();
    let interpretation = Telescope::new(&q, [&map]).unwrap();
    let foreign_path = foreign.arrow(0).unwrap().path::<1>().unwrap();
    assert_eq!(
        interpretation.interpret(&foreign_path, 0).err(),
        Some(InterpretError::WrongQuiv)
    );
    assert_eq!(
        interpretation.generator(foreign.arrow(0).unwrap()).err(),
        Some(InterpretError::WrongQuiv)
    );
    let input =
        Environment::new(&alias, vec![Value::Length(1), Value::Vector(vec![true])]).unwrap();
    let identity = q.vertex(0).unwrap().identity::<0>();
    let image = interpretation.interpret(&identity, 0).unwrap();
    assert!(image.substitution().view(&input).is_some());
    assert_eq!(image.view(&input).err(), Some(ViewError));
    assert_eq!(
        values(&input),
        vec![Observed::Length(1), Observed::Vector(&[true])]
    );
}

#[test]
fn literal_copies_use_one_path_budget_and_late_refusal_preserves_all_owners() {
    let source = Context::new(vec![]).unwrap();
    let target = pair();
    let literal = Substitution::new(
        &source,
        &target,
        vec![
            Term::Literal(Value::Length(2)),
            Term::Literal(Value::Vector(vec![true, false])),
        ],
    )
    .unwrap();
    let identity = Substitution::identity(&target);
    let q = Quiv::new(
        [&source, &target],
        [
            Incidence::new(0, 1),
            Incidence::new(1, 1),
            Incidence::new(1, 1),
        ],
    )
    .unwrap();
    let interpretation = Telescope::new(&q, [&literal, &identity, &identity]).unwrap();
    let input = Environment::new(&source, vec![]).unwrap();
    let original = match &literal.terms()[1] {
        Term::Literal(Value::Vector(entries)) => entries.as_ptr(),
        _ => panic!(),
    };
    let path = q.path::<3>(0, &[0, 1, 2]).unwrap();
    assert_eq!(
        interpretation.interpret(&path, 5).err(),
        Some(InterpretError::Composition {
            position: 2,
            arrow: 2,
            source: ExpansionError::Entries {
                field: 1,
                required: 2,
                remaining: 1
            }
        })
    );
    assert_eq!(
        terms(&literal),
        vec![
            Expression::Literal(Observed::Length(2)),
            Expression::Literal(Observed::Vector(&[true, false]))
        ]
    );
    assert_eq!(
        terms(&identity),
        vec![Expression::Parameter(0), Expression::Parameter(1)]
    );
    assert!(input.values().is_empty());
    let image = interpretation.interpret(&path, 6).unwrap();
    assert_eq!(image.copied_entries(), 6);
    let captured = negate()
        .capture_view(image.view(&input).unwrap(), 1)
        .unwrap();
    assert!(!captured.apply(0).unwrap().value());
    assert!(captured.apply(1).unwrap().value());
    match &literal.terms()[1] {
        Term::Literal(Value::Vector(entries)) => assert_eq!(entries.as_ptr(), original),
        _ => panic!(),
    }
    assert_eq!(
        q.path::<2>(0, &[0, 1, 2]).err(),
        Some(PathError::Capacity {
            needed: 3,
            capacity: 2
        })
    );
    assert_eq!(
        q.path::<3>(0, &[1]).err(),
        Some(PathError::Disconnected {
            position: 0,
            expected: 0,
            actual: 1
        })
    );
}

#[test]
fn nonuniform_three_step_fold_preserves_every_cutoff_and_unused_field() {
    let source = Context::new(vec![]).unwrap();
    let middle = pair();
    let diagonal = Context::new(vec![Field::Length, Field::Vector(0), Field::Vector(0)]).unwrap();
    let target = Context::new(vec![
        Field::Length,
        Field::Vector(0),
        Field::Boolean,
        Field::Length,
    ])
    .unwrap();
    let literal = Substitution::new(
        &source,
        &middle,
        vec![
            Term::Literal(Value::Length(2)),
            Term::Literal(Value::Vector(vec![true, false])),
        ],
    )
    .unwrap();
    let duplicate = Substitution::new(
        &middle,
        &diagonal,
        vec![Term::Parameter(0), Term::Parameter(1), Term::Parameter(1)],
    )
    .unwrap();
    let select = Substitution::new(
        &diagonal,
        &target,
        vec![
            Term::Parameter(0),
            Term::Parameter(2),
            Term::Literal(Value::Boolean(true)),
            Term::Literal(Value::Length(9)),
        ],
    )
    .unwrap();
    let q = Quiv::new(
        [&source, &middle, &diagonal, &target],
        [
            Incidence::new(0, 1),
            Incidence::new(1, 2),
            Incidence::new(2, 3),
        ],
    )
    .unwrap();
    let interpretation = Telescope::new(&q, [&literal, &duplicate, &select]).unwrap();
    let path = q.path::<3>(0, &[0, 1, 2]).unwrap();
    let input = Environment::new(&source, vec![]).unwrap();
    for allowance in 0..=10 {
        if allowance < 8 {
            let (position, field, remaining) = match allowance {
                0..=1 => (0, 1, allowance),
                2..=3 => (1, 1, allowance - 2),
                4..=5 => (1, 2, allowance - 4),
                _ => (2, 1, allowance - 6),
            };
            assert_eq!(
                interpretation.interpret(&path, allowance).err(),
                Some(InterpretError::Composition {
                    position,
                    arrow: position,
                    source: ExpansionError::Entries {
                        field,
                        required: 2,
                        remaining,
                    },
                })
            );
        } else {
            let image = interpretation.interpret(&path, allowance).unwrap();
            assert_eq!(image.copied_entries(), 8);
            assert_eq!(image.path(), &path);
            assert!(std::ptr::eq(image.interpretation(), &interpretation));
            assert!(std::ptr::eq(image.substitution().source(), &source));
            assert!(std::ptr::eq(image.substitution().target(), &target));
            let view = image.view(&input).unwrap();
            assert_eq!(
                view_values(&view),
                vec![
                    Observed::Length(2),
                    Observed::Vector(&[true, false]),
                    Observed::Boolean(true),
                    Observed::Length(9),
                ]
            );
            let captured = negate().capture_view(view, 1).unwrap();
            assert!(!captured.apply(0).unwrap().value());
            assert!(captured.apply(1).unwrap().value());
            assert!(captured.apply(2).is_none());
        }
    }
    assert!(input.values().is_empty());
    assert_eq!(literal.terms().len(), 2);
    assert_eq!(duplicate.terms().len(), 3);
    assert_eq!(select.terms().len(), 4);
}

#[test]
fn repeated_actual_generator_slots_are_charged_at_each_occurrence() {
    let context = pair();
    let literal = Substitution::new(
        &context,
        &context,
        vec![
            Term::Literal(Value::Length(2)),
            Term::Literal(Value::Vector(vec![true, false])),
        ],
    )
    .unwrap();
    let q = Quiv::new([&context], [Incidence::new(0, 0)]).unwrap();
    let interpretation = Telescope::new(&q, [&literal]).unwrap();
    let path = q.path::<3>(0, &[0, 0, 0]).unwrap();
    assert_eq!(
        interpretation.interpret(&path, 5).err(),
        Some(InterpretError::Composition {
            position: 2,
            arrow: 0,
            source: ExpansionError::Entries {
                field: 1,
                required: 2,
                remaining: 1,
            },
        })
    );
    let image = interpretation.interpret(&path, 6).unwrap();
    assert_eq!(image.copied_entries(), 6);
    assert_eq!(image.path().arrow_indices(), &[0, 0, 0]);
    assert!(std::ptr::eq(image.substitution().source(), &context));
    assert!(std::ptr::eq(image.substitution().target(), &context));
}

#[test]
fn empty_words_are_actual_full_field_identities_and_empty_quivers_stay_empty() {
    let context = Context::new(vec![Field::Boolean, Field::Length, Field::Vector(1)]).unwrap();
    let q = Quiv::new([&context], []).unwrap();
    let interpretation = Telescope::new(&q, []).unwrap();
    let input = Environment::new(
        &context,
        vec![
            Value::Boolean(false),
            Value::Length(2),
            Value::Vector(vec![false, true]),
        ],
    )
    .unwrap();
    let path = q.vertex(0).unwrap().identity::<0>();
    let image = interpretation.interpret(&path, 0).unwrap();
    assert_eq!(image.copied_entries(), 0);
    assert_eq!(
        terms(image.substitution()),
        vec![
            Expression::Parameter(0),
            Expression::Parameter(1),
            Expression::Parameter(2)
        ]
    );
    let view = image.view(&input).unwrap();
    assert!(std::ptr::eq(view.context(), &context));
    for index in 0..context.fields().len() {
        assert!(std::ptr::eq(
            view.get(index).unwrap(),
            &input.values()[index]
        ));
    }
    let empty: Quiv<&Context, 0, 0> = Quiv::new([], []).unwrap();
    let empty_interpretation = Telescope::new(&empty, []).unwrap();
    assert!(empty_interpretation.quiv().vertex(0).is_none());
}

#[test]
fn parallel_words_can_have_equal_interpretations_without_a_quotient() {
    let context = pair();
    let map = Substitution::identity(&context);
    let q = Quiv::new([&context], [Incidence::new(0, 0), Incidence::new(0, 0)]).unwrap();
    let interpretation = Telescope::new(&q, [&map, &map]).unwrap();
    let first = q.path::<2>(0, &[0]).unwrap();
    let second = q.path::<2>(0, &[1]).unwrap();
    let composite = first.then(&second).unwrap();
    let a = interpretation.interpret(&first, 0).unwrap();
    let b = interpretation.interpret(&second, 0).unwrap();
    let c = interpretation.interpret(&composite, 0).unwrap();
    assert_ne!(a.path(), b.path());
    assert_ne!(a.path(), c.path());
    assert_eq!(terms(a.substitution()), terms(b.substitution()));
    assert_eq!(terms(a.substitution()), terms(c.substitution()));
}

#[test]
fn interpreted_concatenation_and_associativity_hold_on_actual_small_field_maps() {
    let context = Context::new(vec![
        Field::Boolean,
        Field::Boolean,
        Field::Length,
        Field::Vector(2),
    ])
    .unwrap();
    let swap = Substitution::new(
        &context,
        &context,
        vec![
            Term::Parameter(1),
            Term::Parameter(0),
            Term::Parameter(2),
            Term::Parameter(3),
        ],
    )
    .unwrap();
    let constant = Substitution::new(
        &context,
        &context,
        vec![
            Term::Literal(Value::Boolean(true)),
            Term::Parameter(0),
            Term::Parameter(2),
            Term::Parameter(3),
        ],
    )
    .unwrap();
    let q = Quiv::new([&context], [Incidence::new(0, 0), Incidence::new(0, 0)]).unwrap();
    let interpretation = Telescope::new(&q, [&swap, &constant]).unwrap();
    let words = (0..=2)
        .flat_map(|length| {
            (0..1usize << length)
                .map(move |bits| (0..length).map(|i| (bits >> i) & 1).collect::<Vec<_>>())
        })
        .collect::<Vec<_>>();
    let paths = words
        .iter()
        .map(|word| q.path::<6>(0, word).unwrap())
        .collect::<Vec<_>>();
    let identity = interpretation
        .interpret(&q.vertex(0).unwrap().identity::<6>(), 0)
        .unwrap();
    for a in &paths {
        let ma = interpretation.interpret(a, 0).unwrap();
        assert_eq!(
            terms(
                &ma.substitution()
                    .compose(identity.substitution(), 0)
                    .unwrap()
            ),
            terms(ma.substitution())
        );
        for b in &paths {
            let mb = interpretation.interpret(b, 0).unwrap();
            let ab = a.then(b).unwrap();
            let mab = interpretation.interpret(&ab, 0).unwrap();
            assert_eq!(
                terms(mab.substitution()),
                terms(&mb.substitution().compose(ma.substitution(), 0).unwrap())
            );
            for c in &paths {
                let mc = interpretation.interpret(c, 0).unwrap();
                let abc = ab.then(c).unwrap();
                let mabc = interpretation.interpret(&abc, 0).unwrap();
                let left = mc
                    .substitution()
                    .compose(&mb.substitution().compose(ma.substitution(), 0).unwrap(), 0)
                    .unwrap();
                let right = mc
                    .substitution()
                    .compose(mb.substitution(), 0)
                    .unwrap()
                    .compose(ma.substitution(), 0)
                    .unwrap();
                assert_eq!(terms(mabc.substitution()), terms(&left));
                assert_eq!(terms(&left), terms(&right));
            }
        }
        for length in 0..=3 {
            for mask in 0..1usize << length {
                let entries = (0..length)
                    .map(|i| ((mask >> i) & 1) != 0)
                    .collect::<Vec<_>>();
                for bits in 0..4 {
                    let input = Environment::new(
                        &context,
                        vec![
                            Value::Boolean((bits & 1) != 0),
                            Value::Boolean((bits & 2) != 0),
                            Value::Length(length),
                            Value::Vector(entries.clone()),
                        ],
                    )
                    .unwrap();
                    let expected = match ma.substitution().terms()[0] {
                        Term::Parameter(index) => value(&input.values()[index]),
                        Term::Literal(ref literal) => value(literal),
                    };
                    let view = ma.view(&input).unwrap();
                    assert_eq!(value(view.get(0).unwrap()), expected);
                    assert!(std::ptr::eq(view.get(3).unwrap(), &input.values()[3]));
                    let captured = negate().capture_view(view, 3).unwrap();
                    for (index, entry) in entries.iter().enumerate() {
                        assert_eq!(captured.apply(index).unwrap().value(), !entry);
                    }
                    assert!(captured.apply(length).is_none());
                }
            }
        }
    }
}

#[test]
fn literal_diagonal_keeps_separate_copied_occurrences_borrowed_from_the_result() {
    let source = Context::new(vec![]).unwrap();
    let middle = pair();
    let target = Context::new(vec![Field::Length, Field::Vector(0), Field::Vector(0)]).unwrap();
    let literal = Substitution::new(
        &source,
        &middle,
        vec![
            Term::Literal(Value::Length(2)),
            Term::Literal(Value::Vector(vec![true, false])),
        ],
    )
    .unwrap();
    let diagonal = Substitution::new(
        &middle,
        &target,
        vec![Term::Parameter(0), Term::Parameter(1), Term::Parameter(1)],
    )
    .unwrap();
    let q = Quiv::new(
        [&source, &middle, &target],
        [Incidence::new(0, 1), Incidence::new(1, 2)],
    )
    .unwrap();
    let interpretation = Telescope::new(&q, [&literal, &diagonal]).unwrap();
    let path = q.path::<2>(0, &[0, 1]).unwrap();
    assert_eq!(
        interpretation.interpret(&path, 5).err(),
        Some(InterpretError::Composition {
            position: 1,
            arrow: 1,
            source: ExpansionError::Entries {
                field: 2,
                required: 2,
                remaining: 1
            }
        })
    );
    let image = interpretation.interpret(&path, 6).unwrap();
    let input = Environment::new(&source, vec![]).unwrap();
    let view = image.view(&input).unwrap();
    assert_eq!(image.copied_entries(), 6);
    assert_eq!(value(view.get(1).unwrap()), value(view.get(2).unwrap()));
    assert!(!std::ptr::eq(view.get(1).unwrap(), view.get(2).unwrap()));
    for field in [1, 2] {
        let Term::Literal(literal) = &image.substitution().terms()[field] else {
            panic!()
        };
        assert!(std::ptr::eq(view.get(field).unwrap(), literal));
    }
    let first = negate()
        .capture_view(image.view(&input).unwrap(), 1)
        .unwrap();
    let second = negate()
        .capture_view(image.view(&input).unwrap(), 2)
        .unwrap();
    for index in 0..2 {
        assert_eq!(
            first.apply(index).unwrap().value(),
            second.apply(index).unwrap().value()
        );
    }
}

#[test]
fn zero_length_literals_and_extreme_scalars_need_no_copied_entries() {
    let source = Context::new(vec![]).unwrap();
    let vectors = pair();
    let scalar = Context::new(vec![Field::Length]).unwrap();
    let empty = Substitution::new(
        &source,
        &vectors,
        vec![
            Term::Literal(Value::Length(0)),
            Term::Literal(Value::Vector(vec![])),
        ],
    )
    .unwrap();
    let maximum = Substitution::new(
        &source,
        &scalar,
        vec![Term::Literal(Value::Length(usize::MAX))],
    )
    .unwrap();
    let q = Quiv::new(
        [&source, &vectors, &scalar],
        [Incidence::new(0, 1), Incidence::new(0, 2)],
    )
    .unwrap();
    let interpretation = Telescope::new(&q, [&empty, &maximum]).unwrap();
    let input = Environment::new(&source, vec![]).unwrap();
    let empty_path = q.arrow(0).unwrap().path::<1>().unwrap();
    let scalar_path = q.arrow(1).unwrap().path::<1>().unwrap();
    let empty_image = interpretation.interpret(&empty_path, 0).unwrap();
    let scalar_image = interpretation.interpret(&scalar_path, 0).unwrap();
    assert_eq!(empty_image.copied_entries(), 0);
    assert_eq!(scalar_image.copied_entries(), 0);
    let captured = negate()
        .capture_view(empty_image.view(&input).unwrap(), 1)
        .unwrap();
    assert!(captured.apply(0).is_none());
    assert_eq!(
        value(scalar_image.view(&input).unwrap().get(0).unwrap()),
        Observed::Length(usize::MAX)
    );
}
