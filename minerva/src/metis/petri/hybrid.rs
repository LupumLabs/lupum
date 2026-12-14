//! Exclusive commitment for exact unit flow and contact resets.

use core::mem;

#[allow(dead_code)]
mod contact;

use super::{
    AffineContent, AffineDelayError, AffineDuration, AffineSegment, PetriExecution,
    PetriSelectionError, execution::ExecutionState,
};

/// A physical request under the fixed affine profile.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AffineRequest {
    /// Fire the indexed token transition and reset content from one to zero.
    Reset(usize),
    /// Evolve at unit velocity without changing tokens or firing budget.
    Delay(AffineDuration),
}

/// A structural, physical, or representation refusal before commitment.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum AffinePreparationError {
    /// Structural firing admission failed before checking the physical guard.
    #[error(transparent)]
    Selection(PetriSelectionError),
    /// Reset is only permitted at exact upper-boundary contact.
    #[error("affine reset requires content at one")]
    Guard,
    /// The positive flow could not produce an admitted representable endpoint.
    #[error(transparent)]
    Delay(AffineDelayError),
}

#[derive(Debug)]
enum PreparedChange {
    Reset { replacement: AffineContent },
    Delay { segment: AffineSegment },
}

/// A checked replacement bound to one exclusively borrowed execution.
///
/// Dropping the handle cancels. Commit takes no replacement or receipt, and
/// the execution cannot change between checking and consuming this handle.
///
/// ```compile_fail,E0499
/// use minerva::metis::{AffineContent, AffineDuration, AffineRequest, PetriLimits, PetriNet};
/// let net = PetriNet::check(&[], &[], PetriLimits { places: 0, transitions: 0 }).unwrap();
/// let mut execution = net.start(AffineContent::new(0, 1).unwrap(), 0).unwrap();
/// let request = AffineRequest::Delay(AffineDuration::new(1, 4).unwrap());
/// let first = execution.prepare_affine(request).unwrap();
/// let second = execution.prepare_affine(request).unwrap();
/// first.commit();
/// second.commit();
/// ```
#[derive(Debug)]
pub struct AffineStep<'e> {
    state: &'e mut ExecutionState<AffineContent>,
    change: PreparedChange,
}

#[allow(
    clippy::question_mark,
    reason = "Explicit refusals keep the pinned Aeneas borrow translation well typed."
)]
impl PetriExecution<'_, AffineContent> {
    /// Checks a delay or contact reset against the current committed state.
    ///
    /// Reset checks structural firing admission before its contact guard.
    /// Delays preserve the marking and do not require or spend firing budget.
    /// All refusals preserve committed state; reset preparation may use scratch.
    /// The physical contract applies to this prepared step. Generic provider
    /// firings retain their separate local-state contract.
    ///
    /// # Errors
    /// Returns the first structural, guard, domain, or representation refusal.
    pub fn prepare_affine(
        &mut self,
        request: AffineRequest,
    ) -> Result<AffineStep<'_>, AffinePreparationError> {
        let change = match request {
            AffineRequest::Reset(action) => {
                let replacement = AffineContent::zero();
                let at_contact = self.state.local.numerator() == self.state.local.denominator();
                match self.prepare(action) {
                    Ok(_) => {} // The checked marking stays in candidate until commit.
                    Err(error) => return Err(AffinePreparationError::Selection(error)),
                }
                if !at_contact {
                    return Err(AffinePreparationError::Guard);
                }
                PreparedChange::Reset { replacement }
            }
            AffineRequest::Delay(duration) => {
                let segment = match self.state.local.advance(duration) {
                    Ok(segment) => segment,
                    Err(error) => return Err(AffinePreparationError::Delay(error)),
                };
                PreparedChange::Delay { segment }
            }
        };
        Ok(AffineStep {
            state: &mut self.state,
            change,
        })
    }
}

impl AffineStep<'_> {
    /// Installs the checked target and returns the retired content.
    ///
    /// Reset commits the prepared marking and spends one firing. Delay changes
    /// only local content. Neither branch allocates or invokes external code.
    #[must_use]
    pub const fn commit(self) -> AffineContent {
        match self.change {
            PreparedChange::Reset { replacement } => self.state.commit_firing(replacement),
            PreparedChange::Delay { segment } => {
                mem::replace(&mut self.state.local, segment.target())
            }
        }
    }
}

/// The result of checked admission and the caller's commit choice.
#[derive(Debug, PartialEq, Eq)]
pub enum Handoff {
    /// Admission refused before commitment.
    Refused(AffinePreparationError),
    /// An admitted change was cancelled.
    Cancelled,
    /// Commitment returns the retired physical content.
    Committed(AffineContent),
}

#[allow(dead_code)]
pub(super) fn execute(
    mut execution: PetriExecution<'_, AffineContent>,
    request: AffineRequest,
    commit: bool,
) -> (PetriExecution<'_, AffineContent>, Handoff) {
    let handoff = match execution.prepare_affine(request) {
        Err(error) => Handoff::Refused(error),
        Ok(step) => {
            if commit {
                Handoff::Committed(step.commit())
            } else {
                Handoff::Cancelled
            }
        }
    };
    (execution, handoff)
}

#[cfg(test)]
mod tests;
