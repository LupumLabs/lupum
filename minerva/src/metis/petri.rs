//! Ordinary weighted P/T execution with opaque local state.

extern crate alloc;

use alloc::vec::Vec;

mod affine;
mod assembly;
mod crossing;
mod execution;
mod expression;
mod firing;
mod hybrid;
mod invariant;
mod tokens;

#[allow(dead_code)]
mod cycle;

pub mod fusion;

#[allow(dead_code)]
pub mod handoff;

pub use affine::{
    AffineCheckError, AffineContent, AffineContentError, AffineDelayError, AffineDuration,
    AffineDurationError, AffineSegment,
};
pub use assembly::{
    PetriArcSide, PetriAssembly, PetriAssemblyError, PetriAssemblyLimits, PetriComponent,
    PetriEvent,
};
pub use crossing::{
    CROSSING_MAX_GUARDS, CrossingBracket, CrossingClear, CrossingError, CrossingFlow,
    CrossingOutcome, CrossingSearch,
};
pub use execution::{PetriExecution, PetriFiring, PetriSelectionError};
pub use expression::{
    PetriActionRef, PetriCompiledExpression, PetriExpression, PetriExpressionBound,
    PetriExpressionError, PetriExpressionLimits, PetriLink, PetriNamedComponent, PetriNamedEvent,
    PetriPort, PetriScope,
};
pub use hybrid::{AffinePreparationError, AffineRequest, AffineStep};
pub use invariant::{PetriInvariant, PetriInvariantError};

/// Dense arc weights in the net's place order.
#[derive(Clone, Copy, Debug)]
pub struct PetriTransition<'a> {
    /// Tokens required and consumed by firing.
    pub pre: &'a [u64],
    /// Tokens produced after consumption.
    pub post: &'a [u64],
}

/// Caller-selected bounds on dense net dimensions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PetriLimits {
    /// Maximum marking width.
    pub places: usize,
    /// Maximum number of transitions.
    pub transitions: usize,
}

/// Invalid shape or a refused net dimension.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum PetriValidationError {
    /// The initial marking exceeds the place limit.
    #[error("Petri place count exceeds the limit")]
    Places,
    /// The transition table exceeds its limit.
    #[error("Petri transition count exceeds the limit")]
    Transitions,
    /// Both arc rows must match the initial marking width.
    #[error("Petri transition {action} has an invalid arc-row width")]
    Width {
        /// Index in the supplied transition table.
        action: usize,
    },
}

/// Execution storage could not be reserved.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[error("could not allocate Petri execution storage")]
pub struct PetriAllocationError;

/// Immutable checked net; transition indices are local to this table.
///
/// Empty place and transition domains are admitted. Limits bound dimensions,
/// not token capacity: enabledness depends only on the pre-arcs.
/// Local-state validity and physical guards remain provider responsibilities.
///
/// ```
/// use minerva::metis::{PetriLimits, PetriNet, PetriTransition};
/// # fn main() -> Result<(), Box<dyn std::error::Error>> {
/// let transitions = [PetriTransition { pre: &[1], post: &[0] }];
/// let net = PetriNet::check(&[1], &transitions, PetriLimits { places: 1, transitions: 1 })?;
/// let mut execution = net.start(0, 1)?;
/// let retired = execution.prepare(0)?.apply(|_, state, _| Ok::<_, std::convert::Infallible>(state + 1))?;
/// assert_eq!(retired, 0);
/// assert_eq!(execution.marking(), &[0]);
/// assert_eq!(*execution.local(), 1);
/// assert!(execution.is_terminal());
/// # Ok(())
/// # }
/// ```
#[derive(Clone, Copy, Debug)]
pub struct PetriNet<'a> {
    initial: &'a [u64],
    transitions: &'a [PetriTransition<'a>],
}

impl<'a> PetriNet<'a> {
    // Copy the descriptor so preparation need not retain a borrow into the table.
    const fn transition(self, action: usize) -> Result<PetriTransition<'a>, PetriSelectionError> {
        if action >= self.transitions.len() {
            Err(PetriSelectionError::Action)
        } else {
            Ok(self.transitions[action])
        }
    }

    /// Checks dimensions and arc-row shapes without allocating.
    ///
    /// # Errors
    /// Returns the first exceeded dimension or malformed row.
    pub fn check(
        initial: &'a [u64],
        transitions: &'a [PetriTransition<'a>],
        limits: PetriLimits,
    ) -> Result<Self, PetriValidationError> {
        if initial.len() > limits.places {
            return Err(PetriValidationError::Places);
        }
        if transitions.len() > limits.transitions {
            return Err(PetriValidationError::Transitions);
        }
        for (action, transition) in transitions.iter().enumerate() {
            if transition.pre.len() != initial.len() || transition.post.len() != initial.len() {
                return Err(PetriValidationError::Width { action });
            }
        }
        Ok(Self {
            initial,
            transitions,
        })
    }

    /// Starts at the net's initial marking with a successful-firing budget.
    ///
    /// Zero budget is valid. It does not make an enabled net terminal.
    /// Storage is two marking-width buffers; firing performs no allocation.
    ///
    /// # Errors
    /// Returns [`PetriAllocationError`] if either buffer cannot be reserved.
    pub fn start<X>(
        self,
        local: X,
        budget: u64,
    ) -> Result<PetriExecution<'a, X>, PetriAllocationError> {
        Ok(PetriExecution {
            net: self,
            state: execution::ExecutionState {
                marking: copy_marking(self.initial)?,
                candidate: copy_marking(self.initial)?,
                local,
                remaining: budget,
            },
        })
    }
}

fn copy_marking(source: &[u64]) -> Result<Vec<u64>, PetriAllocationError> {
    let mut target = Vec::new();
    target
        .try_reserve_exact(source.len())
        .map_err(|_| PetriAllocationError)?;
    target.extend_from_slice(source);
    Ok(target)
}
