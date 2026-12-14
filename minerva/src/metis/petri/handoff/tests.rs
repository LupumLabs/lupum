use super::*;
use crate::metis::{PetriLimits, PetriNet, PetriTransition};
use proptest::prelude::*;

const TRANSITIONS: [PetriTransition<'static>; 2] = [
    PetriTransition {
        pre: &[1, 0],
        post: &[0, 1],
    },
    PetriTransition {
        pre: &[0, 1],
        post: &[1, 0],
    },
];

fn content(numerator: u64) -> AffineContent {
    AffineContent::new(numerator, 4).unwrap()
}

fn start(budget: u64) -> PetriExecution<'static, AffineContent> {
    PetriNet::check(
        &[1, 0],
        &TRANSITIONS,
        PetriLimits {
            places: 2,
            transitions: 2,
        },
    )
    .unwrap()
    .start(content(1), budget)
    .unwrap()
}

#[test]
fn commit_returns_retired_content_and_reusable_execution() {
    let (execution, handoff) = execute(start(2), 0, Decision::Apply(Ok(content(3))));
    assert_eq!(
        handoff,
        Handoff::Committed {
            retired: content(1)
        }
    );
    assert_eq!(execution.marking(), &[0, 1]);
    assert_eq!(*execution.local(), content(3));
    assert_eq!(execution.remaining(), 1);

    let (execution, handoff) = execute(execution, 1, Decision::Apply(Ok(content(2))));
    assert_eq!(
        handoff,
        Handoff::Committed {
            retired: content(3)
        }
    );
    assert_eq!(execution.marking(), &[1, 0]);
    assert_eq!(*execution.local(), content(2));
    assert_eq!(execution.remaining(), 0);
}

#[test]
fn cancellation_and_provider_failure_return_the_source() {
    let mut execution = start(1);
    for (decision, expected) in [
        (Decision::Cancel, Handoff::Cancelled),
        (Decision::Apply(Err(())), Handoff::ProviderFailed),
    ] {
        let handoff;
        (execution, handoff) = execute(execution, 0, decision);
        assert_eq!(handoff, expected);
        assert_eq!(execution.marking(), &[1, 0]);
        assert_eq!(*execution.local(), content(1));
        assert_eq!(execution.remaining(), 1);
    }
    let (execution, handoff) = execute(execution, 0, Decision::Apply(Ok(content(3))));
    assert_eq!(
        handoff,
        Handoff::Committed {
            retired: content(1)
        }
    );
    assert_eq!(execution.marking(), &[0, 1]);
    assert_eq!(*execution.local(), content(3));
    assert_eq!(execution.remaining(), 0);
}

#[test]
fn selection_precedes_provider_outcome_and_preserves_source() {
    for (action, error) in [
        (2, PetriSelectionError::Action),
        (1, PetriSelectionError::Disabled),
        (0, PetriSelectionError::Budget),
    ] {
        for decision in [
            Decision::Cancel,
            Decision::Apply(Err(())),
            Decision::Apply(Ok(content(3))),
        ] {
            let (execution, handoff) = execute(start(0), action, decision);
            assert_eq!(handoff, Handoff::Refused(error));
            assert_eq!(execution.marking(), &[1, 0]);
            assert_eq!(*execution.local(), content(1));
            assert_eq!(execution.remaining(), 0);
        }
    }
}

#[test]
fn partial_candidate_overflow_returns_a_reusable_source() {
    let transitions = [
        PetriTransition {
            pre: &[1, 0],
            post: &[0, 1],
        },
        PetriTransition {
            pre: &[1, 1],
            post: &[0, 0],
        },
    ];
    let net = PetriNet::check(
        &[1, u64::MAX],
        &transitions,
        PetriLimits {
            places: 2,
            transitions: 2,
        },
    )
    .unwrap();
    let (execution, handoff) = execute(
        net.start(content(1), 1).unwrap(),
        0,
        Decision::Apply(Ok(content(3))),
    );
    assert_eq!(
        handoff,
        Handoff::Refused(PetriSelectionError::Overflow { place: 1 })
    );
    assert_eq!(execution.marking(), &[1, u64::MAX]);
    assert_eq!(*execution.local(), content(1));
    assert_eq!(execution.remaining(), 1);

    let (execution, handoff) = execute(execution, 1, Decision::Apply(Ok(content(3))));
    assert_eq!(
        handoff,
        Handoff::Committed {
            retired: content(1)
        }
    );
    assert_eq!(execution.marking(), &[0, u64::MAX - 1]);
    assert_eq!(*execution.local(), content(3));
    assert_eq!(execution.remaining(), 0);
}

#[test]
fn disabled_preserves_distinct_scratch_and_equal_committed_observations() {
    let left_scratch = [7, u64::MAX];
    let right_scratch = [11, 0];
    let mut left = start(1);
    let mut right = start(1);
    left.state.candidate.copy_from_slice(&left_scratch);
    right.state.candidate.copy_from_slice(&right_scratch);

    for decision in [
        Decision::Cancel,
        Decision::Apply(Err(())),
        Decision::Apply(Ok(content(3))),
    ] {
        let left_handoff;
        let right_handoff;
        (left, left_handoff) = execute(left, 1, decision);
        (right, right_handoff) = execute(right, 1, decision);
        assert_eq!(
            left_handoff,
            Handoff::Refused(PetriSelectionError::Disabled)
        );
        assert_eq!(left_handoff, right_handoff);
        assert_eq!(left.marking(), &[1, 0]);
        assert_eq!(left.marking(), right.marking());
        assert_eq!(*left.local(), content(1));
        assert_eq!(left.local(), right.local());
        assert_eq!(left.remaining(), 1);
        assert_eq!(left.remaining(), right.remaining());
        assert_eq!(left.state.candidate, left_scratch);
        assert_eq!(right.state.candidate, right_scratch);
        assert_ne!(left.state.candidate, right.state.candidate);
    }
}

#[test]
fn cancellation_at_zero_and_one_allowance_agrees_across_scratch() {
    let left_scratch = [7, u64::MAX];
    let right_scratch = [11, 0];
    for (budget, expected) in [
        (0, Handoff::Refused(PetriSelectionError::Budget)),
        (1, Handoff::Cancelled),
    ] {
        let mut left = start(budget);
        let mut right = start(budget);
        left.state.candidate.copy_from_slice(&left_scratch);
        right.state.candidate.copy_from_slice(&right_scratch);

        let (left, left_handoff) = execute(left, 0, Decision::Cancel);
        let (right, right_handoff) = execute(right, 0, Decision::Cancel);
        assert_eq!(left_handoff, expected);
        assert_eq!(left_handoff, right_handoff);
        assert_eq!(left.marking(), &[1, 0]);
        assert_eq!(left.marking(), right.marking());
        assert_eq!(*left.local(), content(1));
        assert_eq!(left.local(), right.local());
        assert_eq!(left.remaining(), budget);
        assert_eq!(left.remaining(), right.remaining());
        if budget == 0 {
            assert_eq!(left.state.candidate, left_scratch);
            assert_eq!(right.state.candidate, right_scratch);
        } else {
            assert_eq!(left.state.candidate, [0, 1]);
            assert_eq!(right.state.candidate, [0, 1]);
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    #[test]
    fn actual_handoff_histories_agree_across_old_candidate_scratch(
        marking in prop::array::uniform2(prop_oneof![0_u64..=2, Just(u64::MAX), any::<u64>()]),
        left_scratch: [u64; 2],
        right_scratch: [u64; 2],
        numerator in 0_u64..=4,
        budget in 0_u64..=16,
        requests in prop::collection::vec((0_usize..4, 0_u8..3, 0_u64..=4), 0..64),
    ) {
        let net = PetriNet::check(
            &marking,
            &TRANSITIONS,
            PetriLimits { places: 2, transitions: 2 },
        ).unwrap();
        let mut left = net.start(content(numerator), budget).unwrap();
        let mut right = net.start(content(numerator), budget).unwrap();
        left.state.candidate.copy_from_slice(&left_scratch);
        right.state.candidate.copy_from_slice(&right_scratch);

        for (action, choice, replacement) in requests {
            let decision = match choice {
                0 => Decision::Cancel,
                1 => Decision::Apply(Err(())),
                _ => Decision::Apply(Ok(content(replacement))),
            };
            let (next_left, left_handoff) = execute(left, action, decision);
            let (next_right, right_handoff) = execute(right, action, decision);
            prop_assert_eq!(left_handoff, right_handoff);
            prop_assert_eq!(next_left.marking(), next_right.marking());
            prop_assert_eq!(next_left.local(), next_right.local());
            prop_assert_eq!(next_left.remaining(), next_right.remaining());
            left = next_left;
            right = next_right;
        }
    }
}
