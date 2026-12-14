//! A complete owning client of the fixed controller/plant API.

use minerva::metis::{
    AffineContent, AffineDuration, AffineDurationError, PetriAllocationError,
    petri_fusion::{Execution, Outcome, Record, Request},
};

#[derive(Debug)]
enum Tail {
    Stopped,
    SelectionRefused {
        source: AffineContent,
        numerator: u64,
        error: AffineDurationError,
    },
    Returned {
        source: AffineContent,
        numerator: u64,
        duration: AffineDuration,
        record: Record,
    },
}

#[derive(Debug)]
struct Report {
    first: Record,
    tail: Tail,
}

fn run<'net>(
    request: Request,
    commit: bool,
    next_commit: bool,
    budget: u64,
) -> Result<(Execution<'net>, Report), PetriAllocationError> {
    let execution = Execution::start(budget)?;
    Ok(continue_to_contact(execution, request, commit, next_commit))
}

// Selection uses the actual returned owner. Records never replace that owner.
fn continue_to_contact<'net>(
    execution: Execution<'net>,
    request: Request,
    commit: bool,
    next_commit: bool,
) -> (Execution<'net>, Report) {
    let (execution, first) = execution.execute(request, commit);
    if first.retired().is_none() {
        return (
            execution,
            Report {
                first,
                tail: Tail::Stopped,
            },
        );
    }
    let source = *execution.local();
    let numerator = source.denominator() - source.numerator();
    let (execution, tail) = match AffineDuration::new(numerator, source.denominator()) {
        Err(error) => (
            execution,
            Tail::SelectionRefused {
                source,
                numerator,
                error,
            },
        ),
        Ok(duration) => {
            let (execution, record) = execution.execute(Request::Delay(duration), next_commit);
            (
                execution,
                Tail::Returned {
                    source,
                    numerator,
                    duration,
                    record,
                },
            )
        }
    };
    (execution, Report { first, tail })
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let quarter = AffineDuration::new(1, 4)?;
    let (execution, report) = run(Request::Delay(quarter), true, true, 0)?;
    assert!(matches!(report.first.outcome(), Outcome::Committed(_)));
    let (source, numerator, duration, record) = match report.tail {
        Tail::Returned {
            source,
            numerator,
            duration,
            record,
        } => (source, numerator, duration, record),
        Tail::Stopped => return Err("the committed quarter must select a continuation".into()),
        Tail::SelectionRefused {
            source,
            numerator,
            error,
        } => {
            return Err(format!(
                "remaining duration {numerator}/{} from {source:?}: {error}",
                source.denominator()
            )
            .into());
        }
    };
    assert_eq!(source, AffineContent::new(1, 4)?);
    assert_eq!(numerator, 3);
    assert_eq!(duration, AffineDuration::new(3, 4)?);
    assert!(matches!(record.outcome(), Outcome::Committed(_)));
    assert_eq!(*execution.local(), AffineContent::new(1, 1)?);
    assert_eq!(execution.remaining(), 0);
    println!(
        "contact: {:?}; records: {:?}, {:?}",
        execution.local(),
        report.first,
        record
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use minerva::metis::{
        AffineDelayError, AffinePreparationError, PetriSelectionError,
        petri_fusion::ControllerAction,
    };
    use proptest::prelude::*;

    fn delay(numerator: u64, denominator: u64) -> Request {
        Request::Delay(AffineDuration::new(numerator, denominator).unwrap())
    }

    #[test]
    fn first_cancellation_returns_a_reusable_owner_without_selecting() {
        let (execution, report) = run(delay(1, 4), false, true, 0).unwrap();
        assert_eq!(report.first.outcome(), &Outcome::Cancelled);
        assert!(matches!(report.tail, Tail::Stopped));
        assert_eq!(execution.marking(), &[1, 0, 0]);
        assert_eq!(*execution.local(), AffineContent::new(0, 1).unwrap());
        let (execution, retry) = execution.execute(delay(1, 4), true);
        assert!(matches!(retry.outcome(), Outcome::Committed(_)));
        assert_eq!(*execution.local(), AffineContent::new(1, 4).unwrap());
    }

    #[test]
    fn first_refusal_preserves_its_error_and_owner_without_selecting() {
        let (execution, report) =
            run(Request::Controller(ControllerAction::Grant), true, true, 0).unwrap();
        assert_eq!(
            report.first.outcome(),
            &Outcome::Refused(AffinePreparationError::Selection(
                PetriSelectionError::Budget
            ))
        );
        assert!(matches!(report.tail, Tail::Stopped));
        assert_eq!(execution.marking(), &[1, 0, 0]);
        assert_eq!(*execution.local(), AffineContent::new(0, 1).unwrap());
        assert_eq!(execution.remaining(), 0);
    }

    #[test]
    fn physical_refusal_returns_the_constructed_owner() {
        let (execution, report) = run(delay(2, 1), true, true, 3).unwrap();
        assert_eq!(
            report.first.outcome(),
            &Outcome::Refused(AffinePreparationError::Delay(
                AffineDelayError::OutsideDomain
            ))
        );
        assert!(matches!(report.tail, Tail::Stopped));
        assert_eq!(*execution.local(), AffineContent::new(0, 1).unwrap());
        assert_eq!(execution.remaining(), 3);
    }

    #[test]
    fn contact_stops_at_the_actual_zero_duration_selection() {
        let (execution, report) = run(delay(1, 1), true, true, 0).unwrap();
        assert!(matches!(report.first.outcome(), Outcome::Committed(_)));
        let Tail::SelectionRefused {
            source,
            numerator,
            error,
        } = report.tail
        else {
            panic!("contact must refuse a zero duration");
        };
        assert_eq!(source, *execution.local());
        assert_eq!(numerator, 0);
        assert_eq!(error, AffineDurationError::Zero);
    }

    #[test]
    fn second_cancellation_retains_the_first_commit_and_can_resume() {
        let (execution, report) = run(delay(1, 4), true, false, 2).unwrap();
        let Tail::Returned {
            source,
            numerator,
            duration,
            record,
        } = report.tail
        else {
            panic!("a quarter must select a second call");
        };
        assert_eq!(
            report.first.retired(),
            Some(AffineContent::new(0, 1).unwrap())
        );
        assert_eq!(record.outcome(), &Outcome::Cancelled);
        assert_eq!(source, *execution.local());
        assert_eq!(numerator, 3);
        assert_eq!(execution.remaining(), 2);
        let (execution, retry) = execution.execute(Request::Delay(duration), true);
        assert_eq!(retry.retired(), Some(source));
        assert_eq!(*execution.local(), AffineContent::new(1, 1).unwrap());
        assert_eq!(execution.remaining(), 2);
    }

    #[test]
    fn cancelled_reset_returns_a_reusable_owner_and_preserves_firing_allowance() {
        let execution = Execution::start(3).unwrap();
        let (execution, _) = execution.execute(Request::Controller(ControllerAction::Grant), true);
        let (execution, _) = execution.execute(delay(1, 1), true);
        let (execution, report) = continue_to_contact(execution, Request::Reset, false, true);
        assert_eq!(report.first.outcome(), &Outcome::Cancelled);
        assert!(matches!(report.tail, Tail::Stopped));
        assert_eq!(execution.marking(), &[0, 1, 0]);
        assert_eq!(*execution.local(), AffineContent::new(1, 1).unwrap());
        assert_eq!(execution.remaining(), 2);
        let (execution, retry) = execution.execute(Request::Reset, true);
        assert_eq!(retry.retired(), Some(AffineContent::new(1, 1).unwrap()));
        assert_eq!(execution.marking(), &[0, 0, 1]);
        assert_eq!(*execution.local(), AffineContent::new(0, 1).unwrap());
        assert_eq!(execution.remaining(), 1);
    }

    #[test]
    fn committed_reset_selects_from_the_reset_owner_before_the_second_choice() {
        for next_commit in [false, true] {
            let execution = Execution::start(2).unwrap();
            let (execution, _) =
                execution.execute(Request::Controller(ControllerAction::Grant), true);
            let (execution, _) = execution.execute(delay(1, 1), true);
            let (execution, report) =
                continue_to_contact(execution, Request::Reset, true, next_commit);
            let Tail::Returned {
                source,
                numerator,
                duration,
                record,
            } = report.tail
            else {
                panic!("a committed reset must select from zero content");
            };
            assert_eq!(report.first.request(), Request::Reset);
            assert_eq!(
                report.first.retired(),
                Some(AffineContent::new(1, 1).unwrap())
            );
            assert_eq!(source, AffineContent::new(0, 1).unwrap());
            assert_eq!(numerator, 1);
            assert_eq!(duration, AffineDuration::new(1, 1).unwrap());
            assert_eq!(record.request(), Request::Delay(duration));
            assert_eq!(record.commit(), next_commit);
            assert_eq!(execution.marking(), &[0, 0, 1]);
            assert_eq!(execution.remaining(), 0);
            if next_commit {
                assert_eq!(record.retired(), Some(source));
                assert_eq!(*execution.local(), AffineContent::new(1, 1).unwrap());
            } else {
                assert_eq!(record.outcome(), &Outcome::Cancelled);
                assert_eq!(*execution.local(), source);
            }
        }
    }

    #[test]
    fn controller_commit_spends_one_firing_and_selects_from_unchanged_content() {
        let (execution, report) =
            run(Request::Controller(ControllerAction::Grant), true, true, 1).unwrap();
        let Tail::Returned {
            source,
            numerator,
            duration,
            record,
        } = report.tail
        else {
            panic!("a controller commit must continue from its returned owner");
        };
        assert_eq!(
            report.first.retired(),
            Some(AffineContent::new(0, 1).unwrap())
        );
        assert_eq!(source, AffineContent::new(0, 1).unwrap());
        assert_eq!(numerator, 1);
        assert_eq!(duration, AffineDuration::new(1, 1).unwrap());
        assert_eq!(record.retired(), Some(source));
        assert_eq!(*execution.local(), AffineContent::new(1, 1).unwrap());
        assert_eq!(execution.marking(), &[0, 1, 0]);
        assert_eq!(execution.remaining(), 0);
    }

    proptest! {
        #[test]
        fn continuation_uses_normalized_middle_content_across_full_width(
            raw in any::<u64>(), denominator in 1..=u64::MAX,
            next_commit in any::<bool>(), budget in any::<u64>(),
        ) {
            let numerator = 1 + raw % denominator;
            let (execution, report) =
                run(delay(numerator, denominator), true, next_commit, budget).unwrap();
            prop_assert_eq!(report.first.retired(), Some(AffineContent::new(0, 1).unwrap()));
            prop_assert_eq!(execution.marking(), &[1, 0, 0]);
            prop_assert_eq!(execution.remaining(), budget);
            match report.tail {
                Tail::Stopped => prop_assert!(false, "an admitted delay must commit"),
                Tail::SelectionRefused { source, numerator, error } => {
                    prop_assert_eq!(source, AffineContent::new(1, 1).unwrap());
                    prop_assert_eq!(*execution.local(), source);
                    prop_assert_eq!(numerator, 0);
                    prop_assert_eq!(error, AffineDurationError::Zero);
                }
                Tail::Returned { source, numerator: remaining, duration, record } => {
                    prop_assert_eq!(source, AffineContent::new(numerator, denominator).unwrap());
                    prop_assert_eq!(remaining + source.numerator(), source.denominator());
                    prop_assert_eq!(duration, AffineDuration::new(remaining, source.denominator()).unwrap());
                    if next_commit {
                        prop_assert_eq!(record.retired(), Some(source));
                        prop_assert_eq!(*execution.local(), AffineContent::new(1, 1).unwrap());
                    } else {
                        prop_assert_eq!(record.outcome(), &Outcome::Cancelled);
                        prop_assert_eq!(*execution.local(), source);
                    }
                }
            }
        }
    }
}
