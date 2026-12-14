use super::*;
use crate::metis::{PetriLimits, PetriNet, PetriSelectionError, PetriTransition};
use proptest::prelude::*;

fn execution(content: AffineContent, budget: u64) -> PetriExecution<'static, AffineContent> {
    let net = PetriNet::check(
        &[1, 0],
        &[PetriTransition {
            pre: &[1, 0],
            post: &[0, 1],
        }],
        PetriLimits {
            places: 2,
            transitions: 1,
        },
    )
    .unwrap();
    net.start(content, budget).unwrap()
}

fn content(numerator: u64, denominator: u64) -> AffineContent {
    AffineContent::new(numerator, denominator).unwrap()
}

fn delay(numerator: u64, denominator: u64) -> AffineRequest {
    AffineRequest::Delay(AffineDuration::new(numerator, denominator).unwrap())
}

#[test]
fn first_stop_retains_the_owner_without_selecting_a_delay() {
    let source = content(1, 2);
    let (state, record) = execute(execution(source, 1), AffineRequest::Reset(0), true, true);
    assert_eq!(
        record.outcome,
        Outcome::Refused(AffinePreparationError::Guard)
    );
    assert_eq!(*state.local(), source);
    assert_eq!(state.marking(), &[1, 0]);
    assert_eq!(state.state.candidate, [0, 1]);
    assert_eq!(state.remaining(), 1);

    let request = delay(1, 4);
    let (state, record) = execute(state, request, false, true);
    assert_eq!(
        record,
        Record {
            request,
            commit: false,
            next_commit: true,
            outcome: Outcome::Cancelled
        }
    );
    assert_eq!(*state.local(), source);
    assert_eq!(state.marking(), &[1, 0]);
    assert_eq!(state.state.candidate, [0, 1]);
    assert_eq!(state.remaining(), 1);
}

#[test]
fn first_contact_returns_the_retired_value_and_zero_duration_refusal() {
    let source = content(1, 4);
    let (state, record) = execute(execution(source, 0), delay(3, 4), true, true);
    assert_eq!(
        record.outcome,
        Outcome::SelectionRefused {
            retired: source,
            source: content(1, 1),
            error: AffineDurationError::Zero,
        }
    );
    assert_eq!(*state.local(), content(1, 1));
    assert_eq!(state.marking(), &[1, 0]);
    assert_eq!(state.remaining(), 0);
}

#[test]
fn reset_then_contact_spends_only_the_reset_budget() {
    let source = content(1, 1);
    let (state, record) = execute(execution(source, 1), AffineRequest::Reset(0), true, true);
    assert_eq!(
        record.outcome,
        Outcome::Selected {
            retired: source,
            source: content(0, 1),
            numerator: 1,
            duration: AffineDuration::new(1, 1).unwrap(),
            handoff: Handoff::Committed(content(0, 1)),
        }
    );
    assert_eq!(*state.local(), source);
    assert_eq!(state.marking(), &[0, 1]);
    assert_eq!(state.remaining(), 0);
    let (state, record) = execute(state, AffineRequest::Reset(0), true, true);
    assert_eq!(
        record.outcome,
        Outcome::Refused(AffinePreparationError::Selection(
            PetriSelectionError::Disabled
        ))
    );
    assert_eq!(*state.local(), source);
    assert_eq!(state.marking(), &[0, 1]);
}

proptest! {
    #[test]
    fn selected_contact_retains_the_dependent_record_and_actual_owner(
        denominator in 2_u64..=u64::MAX, raw_start: u64, raw_first: u64,
        budget: u64, next_commit: bool,
    ) {
        let start = raw_start % (denominator - 1);
        let first = 1 + raw_first % (denominator - start - 1);
        let source = content(start, denominator);
        let request = delay(first, denominator);
        let (state, record) = execute(execution(source, budget), request, true, next_commit);
        let middle = content(start + first, denominator);
        let duration = AffineDuration::new(denominator - start - first, denominator).unwrap();
        prop_assert_eq!(record, Record {
            request, commit: true, next_commit,
            outcome: Outcome::Selected {
                retired: source, source: middle,
                numerator: middle.denominator() - middle.numerator(), duration,
                handoff: if next_commit { Handoff::Committed(middle) } else { Handoff::Cancelled },
            },
        });
        prop_assert_eq!(*state.local(), if next_commit { content(1, 1) } else { middle });
        prop_assert_eq!(state.marking(), &[1, 0]);
        prop_assert_eq!(state.remaining(), budget);
    }
}
