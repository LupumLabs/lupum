use super::*;
use crate::kripke::{Resource, Stop};
use crate::metis::{PetriLimits, PetriNet, PetriTransition};
use proptest::prelude::*;

const LIMITS: Limits = Limits {
    states: 3,
    edges: 3,
    work: 128,
    trace_links: 2,
};

#[test]
fn fixed_cycle_completes_and_preserves_resource_refusals() {
    assert!(matches!(check_cycle(LIMITS), Outcome::Complete(stats)
        if stats.states == 3 && stats.edges == 3 && stats.terminals == 0));
    for (limits, resource) in [
        (
            Limits {
                states: 2,
                ..LIMITS
            },
            Resource::States,
        ),
        (Limits { edges: 2, ..LIMITS }, Resource::Edges),
        (Limits { work: 0, ..LIMITS }, Resource::Work),
        (
            Limits {
                trace_links: 1,
                ..LIMITS
            },
            Resource::TraceLinks,
        ),
    ] {
        assert!(matches!(check_cycle(limits), Outcome::Incomplete {
            reason: Stop::Budget(found), ..
        } if found == resource));
    }
}

#[test]
fn roots_and_rows_have_addressable_end_markers() {
    assert_eq!(
        Cycle.initial(0),
        Ok(Some(Marking {
            available: 1,
            active: 0,
            obligation: 0
        }))
    );
    for index in [1, usize::MAX] {
        assert_eq!(Cycle.initial(index), Ok(None));
    }
    let empty = Marking {
        available: 0,
        active: 0,
        obligation: 0,
    };
    for index in 0..3 {
        assert_eq!(Cycle.successor(&empty, index), Ok(Successor::Disabled));
    }
    for index in [3, usize::MAX] {
        assert_eq!(Cycle.successor(&empty, index), Ok(Successor::End));
    }
}

#[test]
fn overflow_is_a_model_refusal_and_preserves_input() {
    let marking = Marking {
        available: 1,
        active: u64::MAX,
        obligation: 0,
    };
    assert_eq!(
        Cycle.successor(&marking, 0),
        Err(PetriSelectionError::Overflow { place: 1 })
    );
    assert_eq!(marking.available, 1);
    assert_eq!(marking.active, u64::MAX);
    assert_eq!(OneToken.holds(&marking), Err(CapacityViolation));
}

proptest! {
    #[test]
    fn invariant_matches_exact_token_sum(available: u64, active: u64, obligation: u64) {
        let marking = Marking { available, active, obligation };
        let sum = u128::from(available) + u128::from(active) + u128::from(obligation);
        prop_assert_eq!(OneToken.holds(&marking).is_ok(), sum == 1);
    }

    #[test]
    fn callback_matches_public_executor(available: u64, active: u64, obligation: u64, index in 0usize..3) {
        let source = [available, active, obligation];
        let transitions = [
            PetriTransition { pre: &[1, 0, 0], post: &[0, 1, 0] },
            PetriTransition { pre: &[0, 1, 0], post: &[0, 0, 1] },
            PetriTransition { pre: &[0, 0, 1], post: &[1, 0, 0] },
        ];
        let net = PetriNet::check(&source, &transitions, PetriLimits { places: 3, transitions: 3 }).unwrap();
        let mut execution = net.start((), 1).unwrap();
        let marking = Marking { available, active, obligation };
        let result = Cycle.successor(&marking, index);
        match execution.prepare(index) {
            Ok(firing) => {
                firing.apply(|_, (), _| Ok::<(), core::convert::Infallible>(())).unwrap();
                let Ok(Successor::Step { action, state }) = result else {
                    return Err(TestCaseError::fail("callback refused a successful firing"));
                };
                prop_assert_eq!(action, [Action::Acquire, Action::Finish, Action::Discharge][index]);
                prop_assert_eq!(execution.marking(), &[state.available, state.active, state.obligation]);
            }
            Err(PetriSelectionError::Disabled) => prop_assert_eq!(result, Ok(Successor::Disabled)),
            Err(error) => prop_assert_eq!(result, Err(error)),
        }
    }
}
