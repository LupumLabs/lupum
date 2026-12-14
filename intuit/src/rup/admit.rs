use super::{RupBuffer, RupError, RupProof, RupRejection, RupStep, RupTable};
use crate::{Budget, Cnf, LimitKind, Limits, Literal, Refusal, bound};

fn dimensions(
    encoding: Cnf<'_, '_>,
    steps: usize,
    literals: usize,
    hints: usize,
    limits: Limits,
) -> Result<(), Refusal> {
    bound(encoding.formula().atoms(), limits.atoms, LimitKind::Atoms)?;
    bound(
        encoding.formula().nodes().len(),
        limits.nodes,
        LimitKind::Nodes,
    )?;
    bound(encoding.variables(), limits.cells, LimitKind::Cells)?;
    bound(encoding.ends().len(), limits.cells, LimitKind::Cells)?;
    bound(encoding.literals().len(), limits.cells, LimitKind::Cells)?;
    bound(steps, limits.cells, LimitKind::Cells)?;
    bound(literals, limits.cells, LimitKind::Cells)?;
    bound(hints, limits.cells, LimitKind::Cells)?;
    let Some(clauses) = encoding.ends().len().checked_add(steps) else {
        return Err(Refusal::Overflow);
    };
    bound(clauses, limits.cells, LimitKind::Cells)
}

const fn end(
    step: usize,
    table: RupTable,
    start: usize,
    end: usize,
    length: usize,
) -> Result<(), RupRejection> {
    if end < start || end > length {
        return Err(RupRejection::End {
            step,
            table,
            start,
            end,
            length,
        });
    }
    Ok(())
}

const fn tail(table: RupTable, end: usize, length: usize) -> Result<(), RupRejection> {
    if end != length {
        return Err(RupRejection::Tail { table, end, length });
    }
    Ok(())
}

fn candidate(
    variables: usize,
    step: usize,
    literals: &[Literal],
    start: usize,
    end: usize,
    mut budget: Budget,
) -> Result<Budget, RupError> {
    let mut position = start;
    while position < end {
        budget = budget.spend()?;
        let variable = literals[position].variable();
        if variable >= variables {
            return Err(RupRejection::Literal {
                step,
                position,
                variable,
            }
            .into());
        }
        if position > start && literals[position - 1].variable() >= variable {
            return Err(RupRejection::LiteralOrder { step, position }.into());
        }
        position += 1;
    }
    Ok(budget)
}

fn hints_available(
    step: usize,
    hints: &[usize],
    start: usize,
    end: usize,
    available: usize,
    mut budget: Budget,
) -> Result<Budget, RupError> {
    let mut position = start;
    while position < end {
        budget = budget.spend()?;
        let id = hints[position];
        if id == 0 || id > available {
            return Err(RupRejection::Hint {
                step,
                position,
                id,
                available,
            }
            .into());
        }
        position += 1;
    }
    Ok(budget)
}

pub(super) fn proof(
    encoding: Cnf<'_, '_>,
    steps: &[RupStep],
    literals: &[Literal],
    hints: &[usize],
    limits: Limits,
) -> Result<Budget, RupError> {
    dimensions(encoding, steps.len(), literals.len(), hints.len(), limits)?;
    if steps.is_empty() {
        return Err(RupRejection::EmptyProof.into());
    }
    let mut budget = Budget {
        remaining: limits.work,
    };
    let mut position = 0;
    let mut literal_start = 0;
    let mut hint_start = 0;
    while position < steps.len() {
        budget = budget.spend()?;
        let step = steps[position];
        end(
            position,
            RupTable::Literals,
            literal_start,
            step.literal_end,
            literals.len(),
        )?;
        end(
            position,
            RupTable::Hints,
            hint_start,
            step.hint_end,
            hints.len(),
        )?;
        if literal_start == step.literal_end {
            if position + 1 != steps.len() {
                return Err(RupRejection::EarlyEmpty { step: position }.into());
            }
        } else if position + 1 == steps.len() {
            return Err(RupRejection::MissingEmpty.into());
        }
        budget = candidate(
            encoding.variables(),
            position,
            literals,
            literal_start,
            step.literal_end,
            budget,
        )?;
        budget = hints_available(
            position,
            hints,
            hint_start,
            step.hint_end,
            encoding.ends().len() + position,
            budget,
        )?;
        literal_start = step.literal_end;
        hint_start = step.hint_end;
        position += 1;
    }
    tail(RupTable::Literals, literal_start, literals.len())?;
    tail(RupTable::Hints, hint_start, hints.len())?;
    Ok(budget)
}

const fn storage(buffer: RupBuffer, required: usize, available: usize) -> Result<(), RupError> {
    if available < required {
        return Err(RupError::Storage {
            buffer,
            required,
            available,
        });
    }
    Ok(())
}

pub(super) fn replay(
    proof: RupProof<'_, '_, '_>,
    assumptions: usize,
    assignments: usize,
    trail: usize,
    limits: Limits,
) -> Result<(), RupError> {
    dimensions(
        proof.encoding,
        proof.steps.len(),
        proof.literals.len(),
        proof.hints.len(),
        limits,
    )?;
    if assumptions != proof.encoding.formula().atoms() {
        return Err(RupRejection::Assumptions {
            expected: proof.encoding.formula().atoms(),
            actual: assumptions,
        }
        .into());
    }
    storage(
        RupBuffer::Assignments,
        proof.encoding.variables(),
        assignments,
    )?;
    storage(RupBuffer::Trail, proof.encoding.variables(), trail)
}
