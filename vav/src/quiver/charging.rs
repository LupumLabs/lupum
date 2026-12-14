use crate::telescope::{
    Value,
    substitution::{ExpansionError, Term},
};

// Debit complete literal occurrences in declaration order without copying them.
pub(super) fn charge_literal_entries(
    terms: &[Term],
    copied_entries: usize,
) -> Result<usize, ExpansionError> {
    let mut field = 0;
    let mut checked = Ok(copied_entries);
    while field < terms.len() && checked.is_ok() {
        let required = match &terms[field] {
            Term::Literal(Value::Vector(entries)) => entries.len(),
            _ => 0,
        };
        checked = match checked {
            Ok(remaining) => match remaining.checked_sub(required) {
                Some(next) => Ok(next),
                None => Err(ExpansionError::Entries {
                    field,
                    required,
                    remaining,
                }),
            },
            Err(error) => Err(error),
        };
        field += 1;
    }
    checked
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mixed_terms() -> Vec<Term> {
        vec![
            Term::Literal(Value::Boolean(true)),
            Term::Literal(Value::Vector(vec![true, false])),
            Term::Parameter(usize::MAX),
            Term::Literal(Value::Vector(vec![])),
            Term::Literal(Value::Length(usize::MAX)),
            Term::Literal(Value::Vector(vec![false, true, false])),
            Term::Literal(Value::Vector(vec![true])),
        ]
    }

    #[test]
    fn multiple_literal_occurrences_share_one_allowance() {
        let terms = mixed_terms();
        assert_eq!(charge_literal_entries(&terms, 6), Ok(0));
        assert_eq!(charge_literal_entries(&terms, 9), Ok(3));
        assert_eq!(
            charge_literal_entries(&terms, usize::MAX),
            Ok(usize::MAX - 6)
        );
    }

    #[test]
    fn first_refusal_preserves_field_required_and_prefix_remainder() {
        let terms = mixed_terms();
        let cases = [
            (0, 1, 2, 0),
            (1, 1, 2, 1),
            (2, 5, 3, 0),
            (3, 5, 3, 1),
            (4, 5, 3, 2),
            (5, 6, 1, 0),
        ];
        for (allowance, field, required, remaining) in cases {
            assert_eq!(
                charge_literal_entries(&terms, allowance),
                Err(ExpansionError::Entries {
                    field,
                    required,
                    remaining,
                })
            );
        }
    }

    #[test]
    fn every_successful_prefix_conserves_the_allowance() {
        let terms = mixed_terms();
        let costs = [0, 2, 0, 0, 0, 3, 1];
        let mut spent = 0;
        for prefix in 0..=terms.len() {
            if prefix > 0 {
                spent += costs[prefix - 1];
            }
            for allowance in spent..=9 {
                let remaining = charge_literal_entries(&terms[..prefix], allowance).unwrap();
                assert_eq!(spent + remaining, allowance);
            }
        }
    }

    #[test]
    fn empty_vectors_and_scalar_fields_use_no_entries() {
        let terms = [
            Term::Literal(Value::Vector(vec![])),
            Term::Literal(Value::Boolean(false)),
            Term::Literal(Value::Length(usize::MAX)),
            Term::Parameter(usize::MAX),
        ];
        assert_eq!(charge_literal_entries(&[], 0), Ok(0));
        assert_eq!(charge_literal_entries(&terms, 0), Ok(0));
        assert_eq!(charge_literal_entries(&terms, usize::MAX), Ok(usize::MAX));
    }

    #[test]
    fn charging_retains_the_borrowed_literal_storage_on_both_outcomes() {
        let terms = mixed_terms();
        let pointers: Vec<_> = terms
            .iter()
            .filter_map(|term| match term {
                Term::Literal(Value::Vector(entries)) => Some(entries.as_ptr()),
                _ => None,
            })
            .collect();
        for allowance in [0, 4, 6, usize::MAX] {
            let _ = charge_literal_entries(&terms, allowance);
            let actual: Vec<_> = terms
                .iter()
                .filter_map(|term| match term {
                    Term::Literal(Value::Vector(entries)) => Some(entries.as_ptr()),
                    _ => None,
                })
                .collect();
            assert_eq!(actual, pointers);
            let Term::Literal(Value::Vector(entries)) = &terms[1] else {
                panic!()
            };
            assert_eq!(entries, &[true, false]);
        }
    }
}
