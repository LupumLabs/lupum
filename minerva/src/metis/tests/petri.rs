extern crate alloc;
extern crate std;

use alloc::vec::Vec;
use core::convert::Infallible;
use proptest::prelude::*;

use crate::metis::{
    PetriLimits, PetriNet, PetriSelectionError as Refused, PetriTransition,
    PetriValidationError as Invalid,
};

const LIMITS: PetriLimits = PetriLimits {
    places: 16,
    transitions: 16,
};

#[test]
fn dimensions_are_checked_before_execution() {
    assert_eq!(
        PetriNet::check(&[0; 17], &[], LIMITS).unwrap_err(),
        Invalid::Places
    );
    let row = PetriTransition {
        pre: &[],
        post: &[],
    };
    assert_eq!(
        PetriNet::check(&[], &[row; 17], LIMITS).unwrap_err(),
        Invalid::Transitions
    );
    assert_eq!(
        PetriNet::check(&[1], &[row], LIMITS).unwrap_err(),
        Invalid::Width { action: 0 }
    );
    let row = PetriTransition {
        pre: &[0],
        post: &[],
    };
    assert_eq!(
        PetriNet::check(&[1], &[row], LIMITS).unwrap_err(),
        Invalid::Width { action: 0 }
    );
}

#[test]
fn cancellation_and_provider_failure_preserve_the_complete_state() {
    let transitions = [PetriTransition {
        pre: &[1],
        post: &[0],
    }];
    let net = PetriNet::check(&[1], &transitions, LIMITS).unwrap();
    let mut execution = net.start(42, 1).unwrap();
    {
        let _cancelled = execution.prepare(0).unwrap();
    }
    assert_eq!(
        execution
            .prepare(0)
            .unwrap()
            .apply(|marking, local, action| {
                assert_eq!((marking, *local, action), (&[1][..], 42, 0));
                Err("provider refused")
            }),
        Err("provider refused")
    );
    assert_eq!(
        (
            execution.marking(),
            *execution.local(),
            execution.remaining()
        ),
        (&[1][..], 42, 1)
    );
    assert_eq!(
        execution
            .prepare(0)
            .unwrap()
            .apply(|_, local, _| Ok::<_, Infallible>(local + 1)),
        Ok(42)
    );
    assert_eq!(
        (
            execution.marking(),
            *execution.local(),
            execution.remaining()
        ),
        (&[0][..], 43, 0)
    );
    assert!(execution.is_terminal());
    assert_eq!(execution.prepare(0).unwrap_err(), Refused::Disabled);
}

#[test]
fn enabledness_is_independent_of_budget_and_token_representation() {
    let transitions = [PetriTransition {
        pre: &[0],
        post: &[1],
    }];
    let net = PetriNet::check(&[u64::MAX], &transitions, LIMITS).unwrap();
    let mut execution = net.start((), 1).unwrap();
    assert_eq!(execution.enabled(0), Ok(true));
    assert!(!execution.is_terminal());
    assert_eq!(
        execution.prepare(0).unwrap_err(),
        Refused::Overflow { place: 0 }
    );
    assert_eq!(execution.marking(), &[u64::MAX]);
    assert_eq!(execution.remaining(), 1);
    let mut exhausted = net.start((), 0).unwrap();
    assert_eq!(exhausted.enabled(0), Ok(true));
    assert!(!exhausted.is_terminal());
    assert_eq!(exhausted.prepare(0).unwrap_err(), Refused::Budget);
    assert_eq!(exhausted.prepare(1).unwrap_err(), Refused::Action);
}

#[test]
fn consumption_precedes_production_at_the_token_ceiling() {
    let transitions = [PetriTransition {
        pre: &[u64::MAX],
        post: &[u64::MAX],
    }];
    let net = PetriNet::check(&[u64::MAX], &transitions, LIMITS).unwrap();
    let mut execution = net.start(0, 1).unwrap();
    let retired = execution
        .prepare(0)
        .unwrap()
        .apply(|_, count, _| Ok::<_, Infallible>(count + 1))
        .unwrap();
    assert_eq!(retired, 0);
    assert_eq!(execution.marking(), &[u64::MAX]);
    assert_eq!(*execution.local(), 1);
    assert_eq!(execution.remaining(), 0);
    assert!(!execution.is_terminal());
}

#[test]
fn disabled_precedes_budget_and_earlier_output_overflow() {
    let transitions = [PetriTransition {
        pre: &[0, 1],
        post: &[1, 0],
    }];
    let initial = [u64::MAX, 0];
    let net = PetriNet::check(&initial, &transitions, LIMITS).unwrap();
    for budget in [0, 1] {
        let mut execution = net.start(42, budget).unwrap();
        assert_eq!(execution.prepare(0).unwrap_err(), Refused::Disabled);
        assert_eq!(execution.marking(), &initial);
        assert_eq!(*execution.local(), 42);
        assert_eq!(execution.remaining(), budget);
        assert!(execution.is_terminal());
    }
}

#[test]
fn empty_marking_self_loop_is_an_occurrence() {
    let transitions = [PetriTransition {
        pre: &[],
        post: &[],
    }];
    let net = PetriNet::check(&[], &transitions, LIMITS).unwrap();
    let mut execution = net.start(0, 2).unwrap();
    for expected in 0..2 {
        assert_eq!(
            execution
                .prepare(0)
                .unwrap()
                .apply(|_, count, _| Ok::<_, Infallible>(count + 1)),
            Ok(expected)
        );
    }
    assert_eq!(*execution.local(), 2);
    assert_eq!(execution.remaining(), 0);
    assert!(!execution.is_terminal());
    assert!(
        PetriNet::check(&[], &[], LIMITS)
            .unwrap()
            .start((), 0)
            .unwrap()
            .is_terminal()
    );
}

#[test]
fn failed_candidate_does_not_contaminate_a_later_firing() {
    let transitions = [
        PetriTransition {
            pre: &[0, 0, 0],
            post: &[1, 1, 1],
        },
        PetriTransition {
            pre: &[0, 1, 0],
            post: &[0, 0, 0],
        },
    ];
    let net = PetriNet::check(&[0, u64::MAX, u64::MAX], &transitions, LIMITS).unwrap();
    let mut execution = net.start((), 1).unwrap();
    assert_eq!(
        execution.prepare(0).unwrap_err(),
        Refused::Overflow { place: 1 }
    );
    execution
        .prepare(1)
        .unwrap()
        .apply(|_, (), _| Ok::<_, Infallible>(()))
        .unwrap();
    assert_eq!(execution.marking(), &[0, u64::MAX - 1, u64::MAX]);
}

#[test]
fn recurrent_transfer_preserves_occurrences_and_token_consumption() {
    let transitions = [
        PetriTransition {
            pre: &[1, 0],
            post: &[0, 1],
        },
        PetriTransition {
            pre: &[0, 1],
            post: &[1, 0],
        },
    ];
    let net = PetriNet::check(&[1, 0], &transitions, LIMITS).unwrap();
    let mut execution = net.start(Vec::new(), 4).unwrap();
    for action in [0, 1, 0, 1] {
        let _retired = execution
            .prepare(action)
            .unwrap()
            .apply(|_, history, event| {
                let mut extended = history.clone();
                extended.push(event);
                Ok::<_, Infallible>(extended)
            })
            .unwrap();
    }
    assert_eq!(execution.marking(), &[1, 0]);
    assert_eq!(execution.local(), &[0, 1, 0, 1]);
    assert_eq!(execution.prepare(0).unwrap_err(), Refused::Budget);
    assert!(!execution.is_terminal());
}

#[test]
fn provider_unwind_leaves_execution_reusable() {
    let transitions = [PetriTransition {
        pre: &[1],
        post: &[0],
    }];
    let net = PetriNet::check(&[1], &transitions, LIMITS).unwrap();
    let mut execution = net.start(41, 1).unwrap();
    let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        execution
            .prepare(0)
            .unwrap()
            .apply::<Infallible>(|_, _, _| panic!("provider panic"))
    }));
    assert!(panicked.is_err());
    assert_eq!(
        (
            execution.marking(),
            *execution.local(),
            execution.remaining()
        ),
        (&[1][..], 41, 1)
    );
    let _retired = execution
        .prepare(0)
        .unwrap()
        .apply(|_, old, _| Ok::<_, Infallible>(old + 1))
        .unwrap();
    assert_eq!(
        (
            execution.marking(),
            *execution.local(),
            execution.remaining()
        ),
        (&[0][..], 42, 0)
    );
}

#[test]
fn retired_state_destructor_runs_after_commit() {
    #[derive(Debug)]
    struct Local(bool);
    impl Drop for Local {
        fn drop(&mut self) {
            assert!(!self.0, "retired destructor panic");
        }
    }
    let transitions = [PetriTransition {
        pre: &[1],
        post: &[0],
    }];
    let net = PetriNet::check(&[1], &transitions, LIMITS).unwrap();
    let mut execution = net.start(Local(true), 1).unwrap();
    let retired = execution
        .prepare(0)
        .unwrap()
        .apply(|_, _, _| Ok::<_, Infallible>(Local(false)))
        .unwrap();
    assert_eq!(execution.marking(), &[0]);
    assert_eq!(execution.remaining(), 0);
    assert!(!execution.local().0);
    assert!(std::panic::catch_unwind(|| drop(retired)).is_err());
}

proptest! {
    #[test]
    fn checked_firing_agrees_with_integer_token_balance(
        rows in prop::collection::vec((any::<u64>(), any::<u64>(), any::<u64>()), 0..16),
        budget in 0..=1u64,
    ) {
        let initial: Vec<_> = rows.iter().map(|row| row.0).collect();
        let pre: Vec<_> = rows.iter().map(|row| row.1).collect();
        let post: Vec<_> = rows.iter().map(|row| row.2).collect();
        let transitions = [PetriTransition { pre: &pre, post: &post }];
        let net = PetriNet::check(&initial, &transitions, LIMITS).unwrap();
        let mut execution = net.start(0, budget).unwrap();
        let enabled = rows.iter().all(|(m, pre, _)| m >= pre);
        prop_assert_eq!(execution.enabled(0), Ok(enabled));
        prop_assert_eq!(execution.is_terminal(), !enabled);
        let balance: Vec<_> = rows.iter().map(|(m, pre, post)| i128::from(*m) - i128::from(*pre) + i128::from(*post)).collect();
        let overflow = balance.iter().position(|value| *value > i128::from(u64::MAX));
        if !enabled {
            prop_assert_eq!(execution.prepare(0).unwrap_err(), Refused::Disabled);
        } else if budget == 0 {
            prop_assert_eq!(execution.prepare(0).unwrap_err(), Refused::Budget);
        } else if let Some(place) = overflow {
            prop_assert_eq!(execution.prepare(0).unwrap_err(), Refused::Overflow { place });
        } else {
            let _retired = execution.prepare(0).unwrap().apply(|_, _, _| Ok::<_, Infallible>(1)).unwrap();
            prop_assert_eq!(execution.marking().iter().copied().map(i128::from).collect::<Vec<_>>(), balance);
            prop_assert_eq!(*execution.local(), 1);
            prop_assert_eq!(execution.remaining(), 0);
        }
        if *execution.local() == 0 {
            prop_assert_eq!(execution.marking(), initial.as_slice());
            prop_assert_eq!(execution.remaining(), budget);
        }
    }
}
