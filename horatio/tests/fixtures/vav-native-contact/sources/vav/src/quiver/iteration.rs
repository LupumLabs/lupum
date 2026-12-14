use crate::telescope::substitution::Substitution;

use super::{charging, composition, error::InterpretError};

// Retain the actual current map; composition preflight and debit share one allowance.
pub(super) fn advance<'c>(
    generator: &Substitution<'c, 'c>,
    accumulated: Substitution<'c, 'c>,
    entry_allowance: usize,
    position: usize,
    arrow_index: usize,
) -> (Substitution<'c, 'c>, Result<usize, InterpretError>) {
    let current = match composition::compose_owned(generator, accumulated, entry_allowance) {
        Ok(next) => next,
        Err((current, source)) => {
            return (
                current,
                Err(InterpretError::Composition {
                    position,
                    arrow: arrow_index,
                    source,
                }),
            );
        }
    };
    let checked = match charging::charge_literal_entries(current.terms(), entry_allowance) {
        Ok(remaining) => Ok(remaining),
        Err(source) => Err(InterpretError::Composition {
            position,
            arrow: arrow_index,
            source,
        }),
    };
    (current, checked)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::telescope::{
        Context, Field, Value,
        substitution::{ExpansionError, Term},
    };

    fn pair() -> Context {
        Context::new(vec![Field::Length, Field::Vector(0)]).unwrap()
    }

    fn literal<'c>(source: &'c Context, target: &'c Context) -> Substitution<'c, 'c> {
        Substitution::new(
            source,
            target,
            vec![
                Term::Literal(Value::Length(2)),
                Term::Literal(Value::Vector(vec![true, false])),
            ],
        )
        .unwrap()
    }

    fn entries<'a>(map: &'a Substitution<'_, '_>, field: usize) -> &'a [bool] {
        let Term::Literal(Value::Vector(entries)) = &map.terms()[field] else {
            panic!("the complete literal occurrence is retained")
        };
        entries
    }

    #[test]
    fn nonuniform_two_step_costs_use_actual_intermediate_map_and_residual() {
        let source = Context::new(vec![]).unwrap();
        let middle = pair();
        let target = Context::new(vec![Field::Length, Field::Vector(0), Field::Vector(0)]).unwrap();
        let first = literal(&source, &middle);
        let second = Substitution::new(
            &middle,
            &target,
            vec![Term::Parameter(0), Term::Parameter(1), Term::Parameter(1)],
        )
        .unwrap();
        let first_storage = entries(&first, 1).as_ptr();
        for allowance in [5, 6] {
            let (current, checked) =
                advance(&first, Substitution::identity(&source), allowance, 0, 7);
            assert_eq!(checked, Ok(allowance - 2));
            assert!(core::ptr::eq(current.source(), &source));
            assert!(core::ptr::eq(current.target(), &middle));
            assert_eq!(entries(&current, 1), &[true, false]);
            assert_ne!(entries(&current, 1).as_ptr(), first_storage);
            let terms_storage = current.terms().as_ptr();
            let vector_storage = entries(&current, 1).as_ptr();
            let (current, checked) = advance(&second, current, checked.unwrap(), 1, 11);
            assert!(core::ptr::eq(current.source(), &source));
            if allowance == 6 {
                assert_eq!(checked, Ok(0));
                assert!(core::ptr::eq(current.target(), &target));
                assert_eq!(current.terms().len(), 3);
                assert_eq!(entries(&current, 1), &[true, false]);
                assert_eq!(entries(&current, 2), &[true, false]);
                assert_ne!(entries(&current, 1).as_ptr(), entries(&current, 2).as_ptr());
            } else {
                assert_eq!(
                    checked,
                    Err(InterpretError::Composition {
                        position: 1,
                        arrow: 11,
                        source: ExpansionError::Entries {
                            field: 2,
                            required: 2,
                            remaining: 1,
                        },
                    })
                );
                assert!(core::ptr::eq(current.target(), &middle));
                assert_eq!(current.terms().as_ptr(), terms_storage);
                assert_eq!(entries(&current, 1).as_ptr(), vector_storage);
                assert_eq!(current.terms().len(), 2);
            }
        }
        assert_eq!(entries(&first, 1).as_ptr(), first_storage);
        assert!(matches!(first.terms()[0], Term::Literal(Value::Length(2))));
        assert!(matches!(second.terms()[2], Term::Parameter(1)));
    }

    #[test]
    fn context_refusal_precedes_budget_and_returns_complete_original_storage() {
        let context = pair();
        let foreign = Context::new(vec![Field::Boolean]).unwrap();
        let generator = literal(&foreign, &context);
        let accumulated = literal(&context, &context);
        let terms_storage = accumulated.terms().as_ptr();
        let vector_storage = entries(&accumulated, 1).as_ptr();
        let (current, checked) = advance(&generator, accumulated, 0, usize::MAX, 19);
        assert_eq!(
            checked,
            Err(InterpretError::Composition {
                position: usize::MAX,
                arrow: 19,
                source: ExpansionError::Context,
            })
        );
        assert!(core::ptr::eq(current.source(), &context));
        assert!(core::ptr::eq(current.target(), &context));
        assert_eq!(current.terms().as_ptr(), terms_storage);
        assert_eq!(entries(&current, 1).as_ptr(), vector_storage);
        assert_eq!(entries(&current, 1), &[true, false]);
        assert!(matches!(
            current.terms()[0],
            Term::Literal(Value::Length(2))
        ));
    }

    #[test]
    fn empty_and_scalar_outputs_have_zero_cost_at_machine_boundary() {
        let empty = Context::new(vec![]).unwrap();
        let scalars = Context::new(vec![Field::Boolean, Field::Length]).unwrap();
        let generator = Substitution::new(
            &empty,
            &scalars,
            vec![
                Term::Literal(Value::Boolean(false)),
                Term::Literal(Value::Length(usize::MAX)),
            ],
        )
        .unwrap();
        for allowance in [0, usize::MAX] {
            let identity = Substitution::identity(&empty);
            let (current, checked) =
                advance(&identity, Substitution::identity(&empty), allowance, 0, 0);
            assert_eq!(checked, Ok(allowance));
            assert!(current.terms().is_empty());
            let (current, checked) = advance(&generator, current, allowance, 0, 0);
            assert_eq!(checked, Ok(allowance));
            assert!(core::ptr::eq(current.source(), &empty));
            assert!(core::ptr::eq(current.target(), &scalars));
            assert!(matches!(
                current.terms()[0],
                Term::Literal(Value::Boolean(false))
            ));
            assert!(matches!(
                current.terms()[1],
                Term::Literal(Value::Length(usize::MAX))
            ));
        }
    }

    #[test]
    fn empty_vector_occurrence_preserves_zero_allowance() {
        let source = Context::new(vec![]).unwrap();
        let target = pair();
        let generator = Substitution::new(
            &source,
            &target,
            vec![
                Term::Literal(Value::Length(0)),
                Term::Literal(Value::Vector(vec![])),
            ],
        )
        .unwrap();
        let (current, checked) = advance(&generator, Substitution::identity(&source), 0, 0, 0);
        assert_eq!(checked, Ok(0));
        assert!(core::ptr::eq(current.target(), &target));
        assert!(entries(&current, 1).is_empty());
        assert!(matches!(
            current.terms()[0],
            Term::Literal(Value::Length(0))
        ));
    }

    #[test]
    fn maximum_allowance_is_debited_once_without_preflight_residual_reuse() {
        let source = Context::new(vec![]).unwrap();
        let target = pair();
        let generator = literal(&source, &target);
        for allowance in [2, usize::MAX] {
            let (current, checked) =
                advance(&generator, Substitution::identity(&source), allowance, 0, 0);
            assert_eq!(checked, Ok(allowance - 2));
            assert_eq!(entries(&current, 1), &[true, false]);
            assert!(core::ptr::eq(current.target(), &target));
        }
    }
}
