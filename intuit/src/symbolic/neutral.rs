//! Finite neutral attainability and minimum equations, without a search oracle.

use super::{SymbolicCandidate, SymbolicError, SymbolicRejection, arithmetic, check::Layout};
use crate::Budget;

pub(super) fn check(
    layout: Layout<'_, '_, '_>,
    evidence: SymbolicCandidate<'_>,
    budget: Budget,
) -> Result<Budget, SymbolicError> {
    if evidence.minima[0] != 0 {
        return Err(SymbolicError::Rejected(SymbolicRejection::ZeroMinimum {
            value: evidence.minima[0],
        }));
    }
    if evidence.parents[0].is_some() {
        return Err(SymbolicError::Rejected(SymbolicRejection::RootParent));
    }
    let budget = minima(layout, evidence.minima, budget)?;
    let budget = parents(layout, evidence, budget)?;
    edges(layout, evidence.minima, budget)
}

fn minima(
    layout: Layout<'_, '_, '_>,
    values: &[usize],
    mut budget: Budget,
) -> Result<Budget, SymbolicError> {
    let mut residue = 0;
    while residue < layout.delta {
        budget = budget.spend()?;
        let value = values[residue];
        if value % layout.delta != residue {
            return Err(SymbolicError::Rejected(SymbolicRejection::MinimumResidue {
                residue,
                value,
            }));
        }
        residue += 1;
    }
    Ok(budget)
}

fn parents(
    layout: Layout<'_, '_, '_>,
    evidence: SymbolicCandidate<'_>,
    mut budget: Budget,
) -> Result<Budget, SymbolicError> {
    let mut residue = 0;
    while residue < layout.delta {
        budget = budget.spend()?;
        if residue != 0 {
            parent(layout, evidence, residue)?;
        }
        residue += 1;
    }
    Ok(budget)
}

fn parent(
    layout: Layout<'_, '_, '_>,
    evidence: SymbolicCandidate<'_>,
    residue: usize,
) -> Result<(), SymbolicError> {
    let selected = evidence.parents[residue];
    let Some(parent) = selected else {
        return Err(SymbolicError::Rejected(SymbolicRejection::MissingParent {
            residue,
        }));
    };
    if parent.previous >= layout.delta || parent.demand >= layout.demands.len() {
        return Err(SymbolicError::Rejected(
            SymbolicRejection::ParentCoordinate {
                residue,
                previous: parent.previous,
                demand: parent.demand,
            },
        ));
    }
    let demand = layout.demands[parent.demand] / layout.modulus;
    let actual = arithmetic::residue_add(parent.previous, demand % layout.delta, layout.delta);
    if actual != residue {
        return Err(SymbolicError::Rejected(SymbolicRejection::ParentResidue {
            residue,
            actual,
        }));
    }
    let expected = arithmetic::add(evidence.minima[parent.previous], demand)?;
    if evidence.minima[residue] != expected {
        return Err(SymbolicError::Rejected(SymbolicRejection::ParentDistance {
            residue,
            expected,
            actual: evidence.minima[residue],
        }));
    }
    Ok(())
}

fn edges(
    layout: Layout<'_, '_, '_>,
    values: &[usize],
    mut budget: Budget,
) -> Result<Budget, SymbolicError> {
    let mut residue = 0;
    while residue < layout.delta {
        budget = budget.spend()?;
        budget = edge_row(layout, values, residue, budget)?;
        residue += 1;
    }
    Ok(budget)
}

fn edge_row(
    layout: Layout<'_, '_, '_>,
    values: &[usize],
    residue: usize,
    mut budget: Budget,
) -> Result<Budget, SymbolicError> {
    let mut demand = 0;
    while demand < layout.demands.len() {
        budget = budget.spend()?;
        let normalized = layout.demands[demand] / layout.modulus;
        let target = arithmetic::residue_add(residue, normalized % layout.delta, layout.delta);
        let available = arithmetic::add(values[residue], normalized)?;
        if values[target] > available {
            return Err(SymbolicError::Rejected(SymbolicRejection::NeutralEdge {
                residue,
                demand,
                target,
            }));
        }
        demand += 1;
    }
    Ok(budget)
}
