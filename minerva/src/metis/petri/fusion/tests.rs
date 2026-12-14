use super::*;
use crate::metis::{AffineDelayError, PetriSelectionError};
use proptest::prelude::*;

const GRANT: Request = Request::Controller(ControllerAction::Grant);
const ACKNOWLEDGE: Request = Request::Controller(ControllerAction::Acknowledge);

fn content(numerator: u64, denominator: u64) -> AffineContent {
    AffineContent::new(numerator, denominator).unwrap()
}

fn delay(numerator: u64, denominator: u64) -> Request {
    Request::Delay(AffineDuration::new(numerator, denominator).unwrap())
}

fn committed(execution: Execution<'_>, request: Request) -> Execution<'_> {
    let retired = *execution.inner.local();
    let (execution, record) = execution.execute(request, true);
    assert_eq!(
        record,
        Record {
            request,
            commit: true,
            outcome: Handoff::Committed(retired),
        }
    );
    execution
}

#[test]
fn complete_cycle_returns_availability_and_spends_three_firings() {
    let execution = Execution::start(3).unwrap();
    assert_eq!(execution.inner.marking(), &[1, 0, 0]);
    let execution = committed(execution, GRANT);
    assert_eq!(execution.inner.marking(), &[0, 1, 0]);
    let execution = committed(execution, delay(1, 1));
    assert_eq!(*execution.inner.local(), content(1, 1));
    assert_eq!(execution.inner.remaining(), 2);
    let execution = committed(execution, Request::Reset);
    assert_eq!(execution.inner.marking(), &[0, 0, 1]);
    assert_eq!(*execution.inner.local(), content(0, 1));
    let execution = committed(execution, ACKNOWLEDGE);
    assert_eq!(execution.inner.marking(), &[1, 0, 0]);
    assert_eq!(execution.inner.remaining(), 0);
    assert!(!execution.inner.is_terminal());
}

#[test]
fn cancellation_and_guard_refusal_retain_the_prepared_owner() {
    let (execution, record) = Execution::start(3).unwrap().execute(GRANT, false);
    assert_eq!(record.outcome, Handoff::Cancelled);
    assert_eq!(execution.inner.marking(), &[1, 0, 0]);
    assert_eq!(execution.inner.state.candidate, [0, 1, 0]);
    assert_eq!(execution.inner.remaining(), 3);

    let execution = committed(execution, GRANT);
    let (execution, record) = execution.execute(Request::Reset, true);
    assert_eq!(
        record.outcome,
        Handoff::Refused(AffinePreparationError::Guard)
    );
    assert_eq!(execution.inner.marking(), &[0, 1, 0]);
    assert_eq!(execution.inner.state.candidate, [0, 0, 1]);
    assert_eq!(*execution.inner.local(), content(0, 1));
    assert_eq!(execution.inner.remaining(), 2);

    let (execution, record) = execution.execute(delay(1, 1), false);
    assert_eq!(record.outcome, Handoff::Cancelled);
    assert_eq!(execution.inner.state.candidate, [0, 0, 1]);
    assert_eq!(*execution.inner.local(), content(0, 1));
    let execution = committed(execution, delay(1, 1));
    let (execution, record) = execution.execute(Request::Reset, false);
    assert_eq!(record.outcome, Handoff::Cancelled);
    assert_eq!(execution.inner.marking(), &[0, 1, 0]);
    assert_eq!(execution.inner.state.candidate, [0, 0, 1]);
    assert_eq!(*execution.inner.local(), content(1, 1));
    assert_eq!(execution.inner.remaining(), 2);

    let execution = committed(execution, Request::Reset);
    let (execution, record) = execution.execute(ACKNOWLEDGE, false);
    assert_eq!(record.outcome, Handoff::Cancelled);
    assert_eq!(execution.inner.marking(), &[0, 0, 1]);
    assert_eq!(execution.inner.state.candidate, [1, 0, 0]);
    assert_eq!(execution.inner.remaining(), 1);
    let execution = committed(execution, ACKNOWLEDGE);
    assert_eq!(execution.inner.marking(), &[1, 0, 0]);
}

#[test]
fn structural_refusal_precedes_contact_and_commit_choice() {
    let execution = Execution::start(0).unwrap();
    let (execution, record) = execution.execute(Request::Reset, false);
    assert_eq!(
        record.outcome,
        Handoff::Refused(AffinePreparationError::Selection(
            PetriSelectionError::Disabled
        ))
    );
    let (execution, record) = execution.execute(GRANT, false);
    assert_eq!(
        record.outcome,
        Handoff::Refused(AffinePreparationError::Selection(
            PetriSelectionError::Budget
        ))
    );
    assert_eq!(execution.inner.marking(), &[1, 0, 0]);
    assert_eq!(*execution.inner.local(), content(0, 1));
}

proptest! {
    #[test]
    fn controls_preserve_full_width_content(denominator in 1_u64..=u64::MAX, raw: u64) {
        let numerator = raw.min(denominator);
        let expected = content(numerator, denominator);
        let mut grant = Execution::start(3).unwrap();
        let mut acknowledge = committed(committed(committed(
            Execution::start(3).unwrap(), GRANT), delay(1, 1)), Request::Reset);
        if numerator != 0 {
            grant = committed(grant, delay(numerator, denominator));
            acknowledge = committed(acknowledge, delay(numerator, denominator));
        }
        grant = committed(grant, GRANT);
        acknowledge = committed(acknowledge, ACKNOWLEDGE);
        prop_assert_eq!(*grant.inner.local(), expected);
        prop_assert_eq!(*acknowledge.inner.local(), expected);
    }

    #[test]
    fn request_sequences_agree_with_the_phase_and_time_model(
        budget: u64,
        requests in prop::collection::vec((0_u8..4, 1_u64..=32, any::<bool>()), 0..64),
    ) {
        let mut execution = Execution::start(budget).unwrap();
        let mut phase = 0;
        let mut time = 0_u64;
        let mut remaining = budget;
        for (action, duration, commit) in requests {
            let request = match action {
                0 => GRANT,
                1 => Request::Reset,
                2 => ACKNOWLEDGE,
                _ => delay(duration, 16),
            };
            let retired = content(time, 16);
            let refusal = if action == 3 {
                (time + duration > 16).then_some(AffinePreparationError::Delay(
                    AffineDelayError::OutsideDomain))
            } else if action != phase {
                Some(AffinePreparationError::Selection(PetriSelectionError::Disabled))
            } else if remaining == 0 {
                Some(AffinePreparationError::Selection(PetriSelectionError::Budget))
            } else if action == 1 && time != 16 {
                Some(AffinePreparationError::Guard)
            } else {
                None
            };
            let expected = refusal.map_or_else(|| {
                if commit {
                    if action == 3 {
                        time += duration;
                    } else {
                        phase = (phase + 1) % 3;
                        remaining -= 1;
                        if action == 1 {
                            time = 0;
                        }
                    }
                    Handoff::Committed(retired)
                } else {
                    Handoff::Cancelled
                }
            }, Handoff::Refused);
            let (next, record) = execution.execute(request, commit);
            execution = next;
            prop_assert_eq!(record, Record { request, commit, outcome: expected });
            let marking = match phase {
                0 => [1, 0, 0],
                1 => [0, 1, 0],
                _ => [0, 0, 1],
            };
            prop_assert_eq!(execution.inner.marking(), &marking);
            prop_assert_eq!(*execution.inner.local(), content(time, 16));
            prop_assert_eq!(execution.inner.remaining(), remaining);
        }
    }
}
