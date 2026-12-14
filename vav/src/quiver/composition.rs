use crate::telescope::substitution::{ExpansionError, Substitution};

// Return the complete original map on refusal; success releases it implicitly.
pub(super) fn compose_owned<'c>(
    generator: &Substitution<'c, 'c>,
    accumulated: Substitution<'c, 'c>,
    allowance: usize,
) -> Result<Substitution<'c, 'c>, (Substitution<'c, 'c>, ExpansionError)> {
    match generator.compose(&accumulated, allowance) {
        Ok(next) => Ok(next),
        Err(error) => Err((accumulated, error)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::telescope::{Context, Field, Value, substitution::Term};

    fn gamma() -> Context {
        Context::new(vec![Field::Length, Field::Vector(0)]).unwrap()
    }

    fn closed<'c>(context: &'c Context) -> Substitution<'c, 'c> {
        Substitution::new(
            context,
            context,
            vec![
                Term::Literal(Value::Length(2)),
                Term::Literal(Value::Vector(vec![true, false])),
            ],
        )
        .unwrap()
    }

    fn entries<'a>(map: &'a Substitution<'_, '_>, field: usize) -> &'a [bool] {
        let Term::Literal(Value::Vector(entries)) = &map.terms()[field] else {
            panic!("the complete literal vector is retained")
        };
        entries
    }

    #[test]
    fn refusal_retains_complete_map_and_both_allocations() {
        let source = gamma();
        let target = Context::new(vec![Field::Length, Field::Vector(0), Field::Vector(0)]).unwrap();
        let generator = Substitution::new(
            &source,
            &target,
            vec![Term::Parameter(0), Term::Parameter(1), Term::Parameter(1)],
        )
        .unwrap();
        let accumulated = closed(&source);
        let terms = accumulated.terms().as_ptr();
        let vector = entries(&accumulated, 1).as_ptr();
        let Err((retained, error)) = compose_owned(&generator, accumulated, 3) else {
            panic!("the repeated output exceeds the allowance")
        };
        assert_eq!(
            error,
            ExpansionError::Entries {
                field: 2,
                required: 2,
                remaining: 1,
            }
        );
        assert!(core::ptr::eq(retained.source(), &source));
        assert!(core::ptr::eq(retained.target(), &source));
        assert_eq!(retained.terms().as_ptr(), terms);
        assert_eq!(entries(&retained, 1).as_ptr(), vector);
        assert_eq!(entries(&retained, 1), &[true, false]);
        assert!(matches!(
            retained.terms()[0],
            Term::Literal(Value::Length(2))
        ));
    }

    #[test]
    fn context_refusal_precedes_copy_budget_and_retains_identity() {
        let context = gamma();
        let other = Context::new(vec![Field::Boolean]).unwrap();
        let generator = Substitution::new(
            &other,
            &context,
            vec![
                Term::Literal(Value::Length(2)),
                Term::Literal(Value::Vector(vec![true, false])),
            ],
        )
        .unwrap();
        let accumulated = Substitution::identity(&context);
        let terms = accumulated.terms().as_ptr();
        let Err((retained, error)) = compose_owned(&generator, accumulated, 0) else {
            panic!("the source context must be checked before the allowance")
        };
        assert_eq!(error, ExpansionError::Context);
        assert!(core::ptr::eq(retained.source(), &context));
        assert!(core::ptr::eq(retained.target(), &context));
        assert_eq!(retained.terms().as_ptr(), terms);
        assert_eq!(retained.terms().len(), 2);
        assert!(matches!(retained.terms()[0], Term::Parameter(0)));
        assert!(matches!(retained.terms()[1], Term::Parameter(1)));
    }

    #[test]
    fn success_returns_complete_output_for_one_debit() {
        let source = gamma();
        let target = Context::new(vec![Field::Length, Field::Vector(0), Field::Vector(0)]).unwrap();
        let generator = Substitution::new(
            &source,
            &target,
            vec![Term::Parameter(0), Term::Parameter(1), Term::Parameter(1)],
        )
        .unwrap();
        let accumulated = closed(&source);
        let Ok(current) = compose_owned(&generator, accumulated, 4) else {
            panic!("the complete repeated output fits the allowance")
        };
        assert!(core::ptr::eq(current.source(), &source));
        assert!(core::ptr::eq(current.target(), &target));
        assert_eq!(current.terms().len(), 3);
        assert!(matches!(
            current.terms()[0],
            Term::Literal(Value::Length(2))
        ));
        assert_eq!(entries(&current, 1), &[true, false]);
        assert_eq!(entries(&current, 2), &[true, false]);
        assert_ne!(entries(&current, 1).as_ptr(), entries(&current, 2).as_ptr());
        assert_eq!(
            super::super::charging::charge_literal_entries(current.terms(), 4),
            Ok(0)
        );
    }
}
