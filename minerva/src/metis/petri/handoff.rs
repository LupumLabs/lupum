//! Owned caller selected by the extraction lane.

use super::{AffineContent, PetriExecution, PetriSelectionError};

#[derive(Clone, Copy)]
pub enum Decision {
    Cancel,
    Apply(Result<AffineContent, ()>),
}

#[derive(Debug, PartialEq, Eq)]
pub enum Handoff {
    Refused(PetriSelectionError),
    Cancelled,
    ProviderFailed,
    Committed { retired: AffineContent },
}

// Replacement agreement with physical evolution remains a separate premise.
pub fn execute(
    mut execution: PetriExecution<'_, AffineContent>,
    action: usize,
    decision: Decision,
) -> (PetriExecution<'_, AffineContent>, Handoff) {
    let handoff = match execution.prepare(action) {
        Err(error) => Handoff::Refused(error),
        Ok(firing) => match decision {
            Decision::Cancel => Handoff::Cancelled,
            Decision::Apply(result) => match firing.apply(|_, _, _| result) {
                Ok(retired) => Handoff::Committed { retired },
                Err(()) => Handoff::ProviderFailed,
            },
        },
    };
    (execution, handoff)
}

#[cfg(test)]
mod tests;
