//! A bounded dependent caller over the actual returned execution.

use super::{Handoff, execute as execute_request};
use crate::metis::petri::{
    AffineContent, AffineDuration, AffineDurationError, AffinePreparationError, AffineRequest,
    PetriExecution,
};

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Outcome {
    Refused(AffinePreparationError),
    Cancelled,
    SelectionRefused {
        retired: AffineContent,
        source: AffineContent,
        error: AffineDurationError,
    },
    Selected {
        retired: AffineContent,
        source: AffineContent,
        numerator: u64,
        duration: AffineDuration,
        handoff: Handoff,
    },
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Record {
    pub(super) request: AffineRequest,
    pub(super) commit: bool,
    pub(super) next_commit: bool,
    pub(super) outcome: Outcome,
}

/// Only a first commit admits selection; zero remaining duration stops at contact.
pub(super) fn execute(
    execution: PetriExecution<'_, AffineContent>,
    request: AffineRequest,
    commit: bool,
    next_commit: bool,
) -> (PetriExecution<'_, AffineContent>, Record) {
    let (execution, first) = execute_request(execution, request, commit);
    let (execution, outcome) = match first {
        Handoff::Refused(error) => (execution, Outcome::Refused(error)),
        Handoff::Cancelled => (execution, Outcome::Cancelled),
        Handoff::Committed(retired) => {
            let source = *execution.local();
            let numerator = source.denominator() - source.numerator();
            match AffineDuration::new(numerator, source.denominator()) {
                Err(error) => (
                    execution,
                    Outcome::SelectionRefused {
                        retired,
                        source,
                        error,
                    },
                ),
                Ok(duration) => {
                    let (execution, handoff) =
                        execute_request(execution, AffineRequest::Delay(duration), next_commit);
                    (
                        execution,
                        Outcome::Selected {
                            retired,
                            source,
                            numerator,
                            duration,
                            handoff,
                        },
                    )
                }
            }
        }
    };
    (
        execution,
        Record {
            request,
            commit,
            next_commit,
            outcome,
        },
    )
}

#[cfg(test)]
mod tests;
