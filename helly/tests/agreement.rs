//! Agreement invariants and exact resource outcomes.

use helly::{Binding, Outcome, check};
use proptest::prelude::*;

#[test]
fn empty_and_singleton_need_no_work() {
    for bindings in [vec![], vec![Binding::new(7, 9)]] {
        let report = check(&bindings, 0);
        let Outcome::Agreement(evidence) = report.outcome else {
            panic!("vacuous agreement")
        };
        assert!(core::ptr::eq(evidence.bindings(), bindings.as_slice()));
        assert_eq!(report.remaining, 0);
    }
}

#[test]
fn conflict_is_subject_bound_and_spends_its_inspection() {
    let bindings = [Binding::new(7, "first"), Binding::new(7, "second")];
    assert!(matches!(check(&bindings, 0).outcome, Outcome::Exhausted));
    let report = check(&bindings, 3);
    let Outcome::Conflict(conflict) = report.outcome else {
        panic!("unequal overlap")
    };
    assert!(core::ptr::eq(conflict.bindings(), &bindings));
    assert_eq!(conflict.positions(), (0, 1));
    assert_eq!(report.remaining, 2);
}

#[test]
fn duplicates_and_disjoint_bindings_agree() {
    let bindings = [Binding::new(7, 9), Binding::new(7, 9), Binding::new(8, 12)];
    assert!(matches!(check(&bindings, 2).outcome, Outcome::Exhausted));
    let report = check(&bindings, usize::MAX);
    assert!(matches!(report.outcome, Outcome::Agreement(_)));
    assert_eq!(report.remaining, usize::MAX - 3);
}

proptest! {
    #[test]
    fn bounded_check_matches_pair_oracle(rows in prop::collection::vec((0u8..8, 0u8..8), 0..24), budget in 0usize..300) {
        let bindings: Vec<_> = rows.iter().map(|&(key, value)| Binding::new(key, value)).collect();
        let pairs: Vec<_> = (0..rows.len()).flat_map(|i| ((i + 1)..rows.len()).map(move |j| (i,j))).collect();
        let first_conflict = pairs.iter().position(|&(i,j)| rows[i].0 == rows[j].0 && rows[i].1 != rows[j].1);
        let report = check(&bindings, budget);
        match report.outcome {
            Outcome::Agreement(evidence) => {
                prop_assert!(first_conflict.is_none());
                prop_assert!(budget >= pairs.len());
                prop_assert_eq!(report.remaining, budget - pairs.len());
                prop_assert!(core::ptr::eq(evidence.bindings(), bindings.as_slice()));
                let mut joint = std::collections::BTreeMap::new();
                for binding in evidence.bindings() {
                    if let Some(previous) = joint.insert(binding.key(), binding.value()) {
                        prop_assert_eq!(previous, binding.value());
                    }
                }
            }
            Outcome::Conflict(conflict) => {
                let ordinal = first_conflict.unwrap();
                prop_assert!(ordinal < budget);
                prop_assert_eq!(conflict.positions(), pairs[ordinal]);
                prop_assert_eq!(report.remaining, budget - ordinal - 1);
                prop_assert!(core::ptr::eq(conflict.bindings(), bindings.as_slice()));
            }
            Outcome::Exhausted => {
                prop_assert_eq!(report.remaining, 0);
                prop_assert!(budget < pairs.len());
                prop_assert!(first_conflict.is_none_or(|ordinal| ordinal >= budget));
            }
        }
    }
}
