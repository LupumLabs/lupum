//! One execution owner for the fixed controller/plant interface.

use super::{
    AffineContent, AffineDuration, AffinePreparationError, AffineRequest, PetriAllocationError,
    PetriExecution, PetriNet, PetriTransition,
    hybrid::{self, Handoff},
};

pub use super::hybrid::Handoff as Outcome;

const AVAILABLE: [u64; 3] = [1, 0, 0];
const PERMIT: [u64; 3] = [0, 1, 0];
const ACKNOWLEDGEMENT: [u64; 3] = [0, 0, 1];
const TRANSITIONS: [PetriTransition<'static>; 3] =
    transitions(&AVAILABLE, &PERMIT, &ACKNOWLEDGEMENT);

const fn transitions<'a>(
    available: &'a [u64; 3],
    permit: &'a [u64; 3],
    acknowledgement: &'a [u64; 3],
) -> [PetriTransition<'a>; 3] {
    [
        PetriTransition {
            pre: available,
            post: permit,
        },
        PetriTransition {
            pre: permit,
            post: acknowledgement,
        },
        PetriTransition {
            pre: acknowledgement,
            post: available,
        },
    ]
}

const fn net<'a>(initial: &'a [u64; 3], transitions: &'a [PetriTransition<'a>; 3]) -> PetriNet<'a> {
    PetriNet {
        initial,
        transitions,
    }
}

/// Controller actions preserve physical content.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ControllerAction {
    /// Exchange availability for a plant permit.
    Grant,
    /// Exchange the plant acknowledgement for availability.
    Acknowledge,
}

impl ControllerAction {
    const fn index(self) -> usize {
        match self {
            Self::Grant => 0,
            Self::Acknowledge => 2,
        }
    }
}

/// A request admitted against the same fixed table and execution owner.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Request {
    /// Move the controller token without changing physical content.
    Controller(ControllerAction),
    /// Consume the permit at contact and reset content to zero.
    Reset,
    /// Advance at unit velocity within the closed unit interval.
    Delay(AffineDuration),
}

/// An actual completed request. Historical records carry no execution authority.
#[derive(Debug, PartialEq, Eq)]
pub struct Record {
    request: Request,
    commit: bool,
    outcome: Handoff,
}

impl Record {
    /// The request submitted to this execution.
    #[must_use]
    pub const fn request(&self) -> Request {
        self.request
    }

    /// The choice applied after successful admission.
    #[must_use]
    pub const fn commit(&self) -> bool {
        self.commit
    }

    /// Refusal, cancellation, or the content retired by commitment.
    #[must_use]
    pub const fn outcome(&self) -> &Outcome {
        &self.outcome
    }

    /// Retired content exists exactly when this request committed.
    #[must_use]
    pub const fn retired(&self) -> Option<AffineContent> {
        match self.outcome {
            Handoff::Committed(retired) => Some(retired),
            _ => None,
        }
    }
}

/// Construction binds requests to the fixed table and starts with one available token.
#[derive(Debug)]
pub struct Execution<'a> {
    inner: PetriExecution<'a, AffineContent>,
}

impl Execution<'_> {
    /// Start with one available token, zero content, and a firing budget.
    ///
    /// # Errors
    /// Returns [`PetriAllocationError`] if execution storage cannot be reserved.
    pub fn start(budget: u64) -> Result<Self, PetriAllocationError> {
        net(&AVAILABLE, &TRANSITIONS)
            .start(AffineContent::zero(), budget)
            .map(|inner| Self { inner })
    }

    /// Tokens in availability, permit, acknowledgement order.
    #[must_use]
    pub fn marking(&self) -> &[u64] {
        self.inner.marking()
    }

    /// The current committed physical content.
    #[must_use]
    pub const fn local(&self) -> &AffineContent {
        self.inner.local()
    }

    /// Remaining successful discrete firings; delays do not spend this budget.
    #[must_use]
    pub const fn remaining(&self) -> u64 {
        self.inner.remaining()
    }

    /// Refusal and cancellation return the actual owner, including preparation scratch.
    #[must_use]
    pub fn execute(self, request: Request, commit: bool) -> (Self, Record) {
        let (inner, outcome) = match request {
            Request::Controller(command) => controller(self.inner, command, commit),
            Request::Reset => hybrid::execute(self.inner, AffineRequest::Reset(1), commit),
            Request::Delay(duration) => {
                hybrid::execute(self.inner, AffineRequest::Delay(duration), commit)
            }
        };
        (
            Self { inner },
            Record {
                request,
                commit,
                outcome,
            },
        )
    }
}

fn controller(
    mut execution: PetriExecution<'_, AffineContent>,
    command: ControllerAction,
    commit: bool,
) -> (PetriExecution<'_, AffineContent>, Handoff) {
    let outcome = match execution.prepare(command.index()) {
        Err(error) => Handoff::Refused(AffinePreparationError::Selection(error)),
        Ok(firing) => {
            if commit {
                Handoff::Committed(firing.preserve())
            } else {
                Handoff::Cancelled
            }
        }
    };
    (execution, outcome)
}

#[cfg(test)]
mod tests;
