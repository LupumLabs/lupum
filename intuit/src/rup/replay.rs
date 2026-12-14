use super::{RupError, RupProof, RupRejection};
use crate::{Budget, Literal, Refusal};

struct State {
    budget: Budget,
    used: usize,
}

#[derive(Clone, Copy)]
enum Source {
    Base,
    Learned,
}

#[derive(Clone, Copy)]
struct Span {
    source: Source,
    start: usize,
    end: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Residual {
    Conflict,
    Unit(Literal),
    Multiple,
    Satisfied,
}

const fn polarity(literal: Literal) -> bool {
    match literal {
        Literal::Positive(_) => true,
        Literal::Negative(_) => false,
    }
}

const fn opposite(literal: Literal) -> Literal {
    match literal {
        Literal::Positive(index) => Literal::Negative(index),
        Literal::Negative(index) => Literal::Positive(index),
    }
}

// The pinned lowering needs an explicit Option value at mutable slice writes.
const fn unassigned() -> Option<bool> {
    None
}

fn clear(
    variables: usize,
    assignments: &mut [Option<bool>],
    mut budget: Budget,
) -> Result<Budget, Refusal> {
    let mut position = 0;
    while position < variables {
        budget = budget.spend()?;
        assignments[position] = unassigned();
        position += 1;
    }
    Ok(budget)
}

fn initialize(
    variables: usize,
    assumptions: &[bool],
    assignments: &mut [Option<bool>],
    budget: Budget,
) -> Result<State, Refusal> {
    let mut budget = clear(variables, assignments, budget)?;
    let mut atom = 0;
    loop {
        if atom == assumptions.len() {
            return Ok(State { budget, used: 0 });
        }
        budget = budget.spend()?;
        if assumptions[atom] {
            budget = budget.spend()?;
            assignments[atom] = Some(true);
        }
        atom += 1;
    }
}

// Baseline cells never enter the trail; every live entry is distinct.
fn assign_unset(
    mut state: State,
    literal: Literal,
    assignments: &mut [Option<bool>],
    trail: &mut [usize],
) -> Result<State, Refusal> {
    state.budget = state.budget.spend()?;
    let variable = literal.variable();
    trail[state.used] = variable;
    assignments[variable] = Some(polarity(literal));
    state.used += 1;
    Ok(state)
}

fn rollback(
    mut state: State,
    assignments: &mut [Option<bool>],
    trail: &[usize],
) -> Result<State, Refusal> {
    while state.used > 0 {
        state.budget = state.budget.spend()?;
        state.used -= 1;
        assignments[trail[state.used]] = unassigned();
    }
    Ok(state)
}

const fn clause(proof: RupProof<'_, '_, '_>, id: usize) -> Span {
    let index = id - 1;
    if index < proof.encoding.ends().len() {
        Span {
            source: Source::Base,
            start: if index == 0 {
                0
            } else {
                proof.encoding.ends()[index - 1]
            },
            end: proof.encoding.ends()[index],
        }
    } else {
        let index = index - proof.encoding.ends().len();
        Span {
            source: Source::Learned,
            start: if index == 0 {
                0
            } else {
                proof.steps[index - 1].literal_end
            },
            end: proof.steps[index].literal_end,
        }
    }
}

const fn literal(proof: RupProof<'_, '_, '_>, source: Source, position: usize) -> Literal {
    match source {
        Source::Base => proof.encoding.literals()[position],
        Source::Learned => proof.literals[position],
    }
}

fn scan(
    proof: RupProof<'_, '_, '_>,
    span: Span,
    assignments: &[Option<bool>],
    mut budget: Budget,
) -> Result<(Budget, Residual), Refusal> {
    let mut position = span.start;
    let mut residual = Residual::Conflict;
    while position < span.end {
        budget = budget.spend()?;
        let current = literal(proof, span.source, position);
        let stored = assignments[current.variable()];
        match stored {
            Some(value) => {
                if value == polarity(current) {
                    return Ok((budget, Residual::Satisfied));
                }
            }
            None => match residual {
                Residual::Conflict => residual = Residual::Unit(current),
                Residual::Unit(previous) => {
                    if current != previous {
                        residual = Residual::Multiple;
                    }
                }
                Residual::Multiple | Residual::Satisfied => {}
            },
        }
        position += 1;
    }
    Ok((budget, residual))
}

enum Negated {
    Conflict(State),
    Consistent(State),
}

fn negate(
    literals: &[Literal],
    start: usize,
    end: usize,
    mut state: State,
    assignments: &mut [Option<bool>],
    trail: &mut [usize],
) -> Result<Negated, Refusal> {
    let mut position = start;
    while position < end {
        state.budget = state.budget.spend()?;
        let current = opposite(literals[position]);
        let stored = assignments[current.variable()];
        match stored {
            Some(value) => {
                if value != polarity(current) {
                    return Ok(Negated::Conflict(state));
                }
            }
            None => state = assign_unset(state, current, assignments, trail)?,
        }
        position += 1;
    }
    Ok(Negated::Consistent(state))
}

fn addition(
    proof: RupProof<'_, '_, '_>,
    step: usize,
    state: State,
    assignments: &mut [Option<bool>],
    trail: &mut [usize],
) -> Result<State, RupError> {
    let header = proof.steps[step];
    let hint_start = if step == 0 {
        0
    } else {
        proof.steps[step - 1].hint_end
    };
    let literal_start = if step == 0 {
        0
    } else {
        proof.steps[step - 1].literal_end
    };
    let mut state = match negate(
        proof.literals,
        literal_start,
        header.literal_end,
        state,
        assignments,
        trail,
    )? {
        Negated::Conflict(state) => {
            if hint_start != header.hint_end {
                return Err(RupRejection::HintSuffix {
                    step,
                    hint: hint_start,
                }
                .into());
            }
            return Ok(state);
        }
        Negated::Consistent(state) => state,
    };
    let mut hint = hint_start;
    loop {
        if hint == header.hint_end {
            return Err(RupRejection::MissingConflict { step }.into());
        }
        state.budget = state.budget.spend()?;
        let span = clause(proof, proof.hints[hint]);
        let (budget, residual) = scan(proof, span, assignments, state.budget)?;
        state.budget = budget;
        match residual {
            Residual::Conflict => {
                if hint + 1 != header.hint_end {
                    return Err(RupRejection::HintSuffix {
                        step,
                        hint: hint + 1,
                    }
                    .into());
                }
                return Ok(state);
            }
            Residual::Unit(literal) => state = assign_unset(state, literal, assignments, trail)?,
            Residual::Multiple => return Err(RupRejection::NonUnitHint { step, hint }.into()),
            Residual::Satisfied => return Err(RupRejection::SatisfiedHint { step, hint }.into()),
        }
        hint += 1;
    }
}

pub(super) fn check(
    proof: RupProof<'_, '_, '_>,
    assumptions: &[bool],
    assignments: &mut [Option<bool>],
    trail: &mut [usize],
    work: usize,
) -> Result<Budget, RupError> {
    let mut state = initialize(
        proof.encoding.variables(),
        assumptions,
        assignments,
        Budget { remaining: work },
    )?;
    let mut committed = 0;
    loop {
        if committed == proof.steps.len() {
            return Ok(state.budget);
        }
        state.budget = state.budget.spend()?;
        state = addition(proof, committed, state, assignments, trail)?;
        state = rollback(state, assignments, trail)?;
        committed += 1;
    }
}
