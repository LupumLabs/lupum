use metis::petri::handoff::{self, Decision, Handoff};
use metis::{AffineContent, PetriExecution};

fn probe(
    execution: PetriExecution<'_, AffineContent>,
    action: usize,
    decision: Decision,
) -> (PetriExecution<'_, AffineContent>, Handoff) {
    handoff::execute(execution, action, decision)
}
