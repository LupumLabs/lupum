//! Dimension and phase checks preserve one consuming constructor allowance.

use super::arithmetic;
use super::{SymbolicCandidate, SymbolicError, SymbolicPhase, SymbolicRejection, SymbolicTable};
use crate::{Budget, Formula, LimitKind, Limits, Refusal, bound, product};

#[derive(Clone, Copy, Debug)]
pub(super) struct Layout<'w, 'd, 'f> {
    pub(super) formula: Formula<'f>,
    pub(super) weights: &'w [usize],
    pub(super) demands: &'d [usize],
    pub(super) phase: SymbolicPhase,
    pub(super) modulus: usize,
    pub(super) delta: usize,
    pub(super) masks: usize,
    pub(super) cells: usize,
}

pub(super) fn limits(
    program: Formula<'_>,
    weights: &[usize],
    demands: &[usize],
    evidence: SymbolicCandidate<'_>,
    limits: Limits,
) -> Result<(), Refusal> {
    bound(program.atoms(), limits.atoms, LimitKind::Atoms)?;
    bound(program.nodes().len(), limits.nodes, LimitKind::Nodes)?;
    bound(weights.len(), limits.cells, LimitKind::Cells)?;
    bound(demands.len(), limits.cells, LimitKind::Cells)?;
    bound(evidence.minima.len(), limits.cells, LimitKind::Cells)?;
    bound(evidence.parents.len(), limits.cells, LimitKind::Cells)?;
    bound(evidence.cutoffs.len(), limits.cells, LimitKind::Cells)?;
    Ok(())
}

pub(super) const fn length(
    table: SymbolicTable,
    expected: usize,
    actual: usize,
) -> Result<(), SymbolicError> {
    if expected != actual {
        return Err(SymbolicError::Rejected(SymbolicRejection::Length {
            table,
            expected,
            actual,
        }));
    }
    Ok(())
}

fn weights(weights: &[usize], mut budget: Budget) -> Result<Budget, SymbolicError> {
    let mut sum = 0;
    let mut atom = 0;
    while atom < weights.len() {
        budget = budget.spend()?;
        if weights[atom] == 0 {
            return Err(SymbolicError::Rejected(SymbolicRejection::ZeroWeight {
                atom,
            }));
        }
        sum = arithmetic::add(sum, weights[atom])?;
        atom += 1;
    }
    Ok(budget)
}

fn demands(demands: &[usize], mut budget: Budget) -> Result<(usize, Budget), SymbolicError> {
    let mut modulus = 0;
    let mut demand = 0;
    while demand < demands.len() {
        budget = budget.spend()?;
        let value = demands[demand];
        if value == 0 {
            return Err(SymbolicError::Rejected(SymbolicRejection::ZeroDemand {
                demand,
            }));
        }
        if demand > 0 && demands[demand - 1] >= value {
            return Err(SymbolicError::Rejected(SymbolicRejection::DemandOrder {
                demand,
            }));
        }
        let (divisor, remaining) = arithmetic::gcd(modulus, value, budget)?;
        modulus = divisor;
        budget = remaining;
        demand += 1;
    }
    Ok((modulus, budget))
}

pub(super) fn prepare<'w, 'd, 'f>(
    program: Formula<'f>,
    weight_values: &'w [usize],
    demand_values: &'d [usize],
    evidence: SymbolicCandidate<'_>,
    limits_value: Limits,
    budget: Budget,
) -> Result<(Layout<'w, 'd, 'f>, Budget), SymbolicError> {
    limits(
        program,
        weight_values,
        demand_values,
        evidence,
        limits_value,
    )?;
    length(SymbolicTable::Weights, program.atoms(), weight_values.len())?;
    if demand_values.is_empty() {
        return Err(SymbolicError::Rejected(SymbolicRejection::EmptyMenu));
    }
    let budget = weights(weight_values, budget)?;
    let (modulus, budget) = demands(demand_values, budget)?;
    let delta = demand_values[0] / modulus;
    let (masks, budget) = arithmetic::masks(program.atoms(), limits_value.cells, budget)?;
    let width = product(masks, delta, limits_value.cells)?;
    let cells = product(program.nodes().len(), width, limits_value.cells)?;
    length(SymbolicTable::Minima, delta, evidence.minima.len())?;
    length(SymbolicTable::Parents, delta, evidence.parents.len())?;
    length(SymbolicTable::Cutoffs, cells, evidence.cutoffs.len())?;
    Ok((
        Layout {
            formula: program,
            weights: weight_values,
            demands: demand_values,
            phase: evidence.phase,
            modulus,
            delta,
            masks,
            cells,
        },
        budget,
    ))
}

pub(super) fn phase(layout: Layout<'_, '_, '_>, budget: Budget) -> Result<Budget, SymbolicError> {
    let phase = layout.phase;
    let modulus = layout.modulus;
    if phase.lo >= phase.hi || phase.hi > modulus {
        return Err(SymbolicError::Rejected(SymbolicRejection::PhaseInterval {
            lo: phase.lo,
            hi: phase.hi,
            modulus: layout.modulus,
        }));
    }
    phase_masks(layout, budget)
}

fn phase_masks(layout: Layout<'_, '_, '_>, mut budget: Budget) -> Result<Budget, SymbolicError> {
    let mut mask = 0;
    while mask < layout.masks {
        budget = budget.spend()?;
        let (weight, remaining) = arithmetic::weight(layout.weights, mask, budget)?;
        budget = remaining;
        let lower = arithmetic::level(weight, layout.phase.lo, layout.modulus)?;
        let upper = arithmetic::level(weight, layout.phase.hi - 1, layout.modulus)?;
        if lower != upper {
            return Err(SymbolicError::Rejected(SymbolicRejection::PhaseLevel {
                mask,
                lower,
                upper,
            }));
        }
        mask += 1;
    }
    Ok(budget)
}

pub(super) fn index(
    layout: Layout<'_, '_, '_>,
    node: usize,
    mask: usize,
    residue: usize,
) -> Result<usize, Refusal> {
    let Some(row) = node.checked_mul(layout.masks) else {
        return Err(Refusal::Overflow);
    };
    let row = arithmetic::add(row, mask)?;
    let Some(offset) = row.checked_mul(layout.delta) else {
        return Err(Refusal::Overflow);
    };
    arithmetic::add(offset, residue)
}
