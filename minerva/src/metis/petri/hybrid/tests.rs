use super::*;
use crate::metis::{PetriLimits, PetriNet, PetriTransition};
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
fn contact_reset_and_delay_share_the_live_state() {
    let mut state = execution(content(1, 4), 1);
    assert_eq!(
        state.prepare_affine(delay(3, 4)).unwrap().commit(),
        content(1, 4)
    );
    assert_eq!(*state.local(), content(1, 1));
    assert_eq!(state.marking(), &[1, 0]);
    assert_eq!(state.remaining(), 1);

    assert_eq!(
        state
            .prepare_affine(AffineRequest::Reset(0))
            .unwrap()
            .commit(),
        content(1, 1)
    );
    assert_eq!(*state.local(), content(0, 1));
    assert_eq!(state.marking(), &[0, 1]);
    assert_eq!(state.remaining(), 0);
    assert!(state.is_terminal());

    assert_eq!(
        state.prepare_affine(delay(1, 2)).unwrap().commit(),
        content(0, 1)
    );
    assert_eq!(*state.local(), content(1, 2));
    assert_eq!(state.marking(), &[0, 1]);
    assert_eq!(state.remaining(), 0);
}

#[test]
fn cancellation_preserves_committed_state_for_both_variants() {
    let mut state = execution(content(1, 2), 1);
    let _ = state.prepare_affine(delay(1, 2)).unwrap();
    assert_eq!(*state.local(), content(1, 2));
    assert_eq!(state.marking(), &[1, 0]);
    assert_eq!(state.remaining(), 1);

    let _ = state.prepare_affine(delay(1, 2)).unwrap().commit();
    let _ = state.prepare_affine(AffineRequest::Reset(0)).unwrap();
    assert_eq!(*state.local(), content(1, 1));
    assert_eq!(state.marking(), &[1, 0]);
    assert_eq!(state.remaining(), 1);
    let _ = state
        .prepare_affine(AffineRequest::Reset(0))
        .unwrap()
        .commit();
    assert_eq!(*state.local(), content(0, 1));
}

#[test]
fn selection_precedes_guard_and_guard_refusal_keeps_the_owner() {
    let mut state = execution(content(0, 1), 0);
    assert_eq!(
        state.prepare_affine(AffineRequest::Reset(1)).unwrap_err(),
        AffinePreparationError::Selection(PetriSelectionError::Action)
    );
    assert_eq!(
        state.prepare_affine(AffineRequest::Reset(0)).unwrap_err(),
        AffinePreparationError::Selection(PetriSelectionError::Budget)
    );

    let mut state = execution(content(1, 2), 1);
    assert_eq!(
        state.prepare_affine(AffineRequest::Reset(0)).unwrap_err(),
        AffinePreparationError::Guard
    );
    assert_eq!(state.marking(), &[1, 0]);
    assert_eq!(*state.local(), content(1, 2));
    assert_eq!(state.remaining(), 1);
    let _ = state.prepare_affine(delay(1, 2)).unwrap().commit();
    let _ = state
        .prepare_affine(AffineRequest::Reset(0))
        .unwrap()
        .commit();
    assert_eq!(
        state.prepare_affine(AffineRequest::Reset(0)).unwrap_err(),
        AffinePreparationError::Selection(PetriSelectionError::Disabled)
    );
}

#[test]
fn interrupted_second_delay_retains_the_first_endpoint() {
    let mut state = execution(content(1, 4), 0);
    let _ = state.prepare_affine(delay(1, 2)).unwrap().commit();
    let first = *state.local();
    let request = delay(first.numerator(), first.denominator());
    assert_eq!(
        state.prepare_affine(request).unwrap_err(),
        AffinePreparationError::Delay(AffineDelayError::OutsideDomain)
    );
    assert_eq!(*state.local(), first);
    assert_eq!(state.marking(), &[1, 0]);
    assert_eq!(state.remaining(), 0);
}

#[test]
fn representation_refusal_preserves_state_for_an_exact_retry() {
    let source = content(1, u64::MAX - 1);
    let mut state = execution(source, 0);
    assert_eq!(
        state.prepare_affine(delay(1, u64::MAX)).unwrap_err(),
        AffinePreparationError::Delay(AffineDelayError::Representation)
    );
    assert_eq!(*state.local(), source);
    assert_eq!(state.marking(), &[1, 0]);
    assert_eq!(state.remaining(), 0);
    let _ = state
        .prepare_affine(delay(u64::MAX - 2, u64::MAX - 1))
        .unwrap()
        .commit();
    assert_eq!(*state.local(), content(1, 1));
}

#[test]
fn a_reused_duration_is_checked_against_its_current_source() {
    let source = content(1, 4);
    let duration = AffineDuration::new(1, 4).unwrap();
    let historical = source.advance(duration).unwrap();
    let mut state = execution(source, 0);
    let _ = state
        .prepare_affine(AffineRequest::Delay(duration))
        .unwrap()
        .commit();
    assert_eq!(*state.local(), historical.target());
    let retired = state
        .prepare_affine(AffineRequest::Delay(duration))
        .unwrap()
        .commit();
    assert_eq!(retired, historical.target());
    assert_eq!(*state.local(), content(3, 4));
}

#[test]
fn owned_handoff_preserves_refusal_and_cancellation() {
    let source = content(1, 2);
    let (state, outcome) = execute(execution(source, 1), AffineRequest::Reset(0), true);
    assert_eq!(outcome, Handoff::Refused(AffinePreparationError::Guard));
    assert_eq!(*state.local(), source);
    let (state, outcome) = execute(state, delay(1, 2), false);
    assert_eq!(outcome, Handoff::Cancelled);
    assert_eq!(*state.local(), source);
    assert_eq!(state.marking(), &[1, 0]);
    assert_eq!(state.remaining(), 1);
    let (state, outcome) = execute(state, delay(1, 2), true);
    assert_eq!(outcome, Handoff::Committed(source));
    assert_eq!(*state.local(), content(1, 1));
    let (state, outcome) = execute(state, AffineRequest::Reset(0), false);
    assert_eq!(outcome, Handoff::Cancelled);
    assert_eq!(*state.local(), content(1, 1));
    assert_eq!(state.marking(), &[1, 0]);
    assert_eq!(state.remaining(), 1);
}

#[test]
fn token_overflow_precedes_guard_and_preserves_committed_state() {
    let net = PetriNet::check(
        &[2, u64::MAX],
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
    let source = content(0, 1);
    let (state, outcome) = execute(net.start(source, 1).unwrap(), AffineRequest::Reset(0), true);
    assert_eq!(
        outcome,
        Handoff::Refused(AffinePreparationError::Selection(
            PetriSelectionError::Overflow { place: 1 }
        ))
    );
    assert_eq!(state.marking(), &[2, u64::MAX]);
    assert_eq!(*state.local(), source);
    assert_eq!(state.remaining(), 1);
}

proptest! {
    #[test]
    fn a_selected_contact_delay_uses_the_actual_first_return(
        denominator in 2_u64..=u64::MAX, raw_start: u64, raw_first: u64, budget: u64,
    ) {
        let start = raw_start % (denominator - 1);
        let first = 1 + raw_first % (denominator - start - 1);
        let source = content(start, denominator);
        let (state, outcome) = execute(execution(source, budget), delay(first, denominator), true);
        prop_assert_eq!(outcome, Handoff::Committed(source));
        let middle = *state.local();
        let next = delay(middle.denominator() - middle.numerator(), middle.denominator());
        let (state, outcome) = execute(state, next, true);
        prop_assert_eq!(outcome, Handoff::Committed(middle));
        prop_assert_eq!(*state.local(), content(1, 1));
        prop_assert_eq!(state.marking(), &[1, 0]);
        prop_assert_eq!(state.remaining(), budget);
    }
}
