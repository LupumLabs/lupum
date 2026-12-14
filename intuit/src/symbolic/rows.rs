//! Every stored DAG row checks the exact first-nonforcing cutoff equations.

use super::{
    SymbolicCandidate, SymbolicCutoff, SymbolicError, SymbolicRejection, arithmetic, check,
};
use crate::{Budget, Node, Refusal};
use check::Layout;

pub(super) fn payloads(
    layout: Layout<'_, '_, '_>,
    cutoffs: &[SymbolicCutoff],
    mut budget: Budget,
) -> Result<Budget, SymbolicError> {
    let mut position = 0;
    while position < layout.cells {
        budget = budget.spend()?;
        let selected = cutoffs[position];
        if let SymbolicCutoff::Finite(value) = selected {
            let residue = position % layout.delta;
            if value % layout.delta != residue {
                return Err(SymbolicError::Rejected(SymbolicRejection::CutoffResidue {
                    node: position / layout.delta / layout.masks,
                    mask: (position / layout.delta) % layout.masks,
                    residue,
                    value,
                }));
            }
        }
        position += 1;
    }
    Ok(budget)
}

pub(super) fn check(
    layout: Layout<'_, '_, '_>,
    evidence: SymbolicCandidate<'_>,
    mut budget: Budget,
) -> Result<Budget, SymbolicError> {
    let mut node = 0;
    while node < layout.formula.nodes().len() {
        budget = budget.spend()?;
        budget = node_masks(layout, evidence, node, budget)?;
        node += 1;
    }
    Ok(budget)
}

fn node_masks(
    layout: Layout<'_, '_, '_>,
    evidence: SymbolicCandidate<'_>,
    node: usize,
    mut budget: Budget,
) -> Result<Budget, SymbolicError> {
    let mut mask = 0;
    while mask < layout.masks {
        budget = budget.spend()?;
        let (weight, remaining) = arithmetic::weight(layout.weights, mask, budget)?;
        budget = mask_residues(layout, evidence, node, mask, weight, remaining)?;
        mask += 1;
    }
    Ok(budget)
}

fn mask_residues(
    layout: Layout<'_, '_, '_>,
    evidence: SymbolicCandidate<'_>,
    node: usize,
    mask: usize,
    weight: usize,
    mut budget: Budget,
) -> Result<Budget, SymbolicError> {
    let mut residue = 0;
    while residue < layout.delta {
        budget = budget.spend()?;
        let (expected, remaining) =
            equation(layout, evidence, node, mask, weight, residue, budget)?;
        budget = remaining;
        let actual = evidence.cutoffs[check::index(layout, node, mask, residue)?];
        if actual != expected {
            return Err(SymbolicError::Rejected(SymbolicRejection::Equation {
                node,
                mask,
                residue,
                expected,
                actual,
            }));
        }
        residue += 1;
    }
    Ok(budget)
}

fn equation(
    layout: Layout<'_, '_, '_>,
    evidence: SymbolicCandidate<'_>,
    node: usize,
    mask: usize,
    weight: usize,
    residue: usize,
    budget: Budget,
) -> Result<(SymbolicCutoff, Budget), Refusal> {
    let cutoffs = evidence.cutoffs;
    let instruction = layout.formula.nodes()[node];
    let expected = match instruction {
        Node::Atom(atom) => {
            if arithmetic::contains(mask, atom) {
                SymbolicCutoff::Infinity
            } else {
                SymbolicCutoff::Finite(residue)
            }
        }
        Node::Bottom => SymbolicCutoff::Finite(residue),
        Node::Top => SymbolicCutoff::Infinity,
        Node::And(left, right) => arithmetic::minimum(
            cutoffs[check::index(layout, left, mask, residue)?],
            cutoffs[check::index(layout, right, mask, residue)?],
        ),
        Node::Or(left, right) => arithmetic::maximum(
            cutoffs[check::index(layout, left, mask, residue)?],
            cutoffs[check::index(layout, right, mask, residue)?],
        ),
        Node::Imp(left, right) => {
            return implication(
                layout,
                evidence,
                (left, right, node),
                mask,
                weight,
                residue,
                budget,
            );
        }
    };
    Ok((expected, budget))
}

fn implication(
    layout: Layout<'_, '_, '_>,
    evidence: SymbolicCandidate<'_>,
    nodes: (usize, usize, usize),
    mask: usize,
    weight: usize,
    residue: usize,
    budget: Budget,
) -> Result<(SymbolicCutoff, Budget), Refusal> {
    let (neutral, budget) =
        neutral_predecessor(layout, evidence, (nodes.0, nodes.1), mask, residue, budget)?;
    let (acquisition, budget) = acquisition_predecessor(
        layout,
        evidence.cutoffs,
        nodes.2,
        mask,
        weight,
        residue,
        budget,
    )?;
    Ok((arithmetic::minimum(neutral, acquisition), budget))
}

fn neutral_predecessor(
    layout: Layout<'_, '_, '_>,
    evidence: SymbolicCandidate<'_>,
    nodes: (usize, usize),
    mask: usize,
    residue: usize,
    mut budget: Budget,
) -> Result<(SymbolicCutoff, Budget), Refusal> {
    let mut result = SymbolicCutoff::Infinity;
    let mut seed = 0;
    while seed < layout.delta {
        budget = budget.spend()?;
        let left = evidence.cutoffs[check::index(layout, nodes.0, mask, seed)?];
        let right = evidence.cutoffs[check::index(layout, nodes.1, mask, seed)?];
        if arithmetic::less(right, left) {
            let candidate = seed_lift(layout, evidence.minima, residue, right)?;
            result = arithmetic::minimum(result, candidate);
        }
        seed += 1;
    }
    Ok((result, budget))
}

fn seed_lift(
    layout: Layout<'_, '_, '_>,
    minima: &[usize],
    residue: usize,
    seed: SymbolicCutoff,
) -> Result<SymbolicCutoff, Refusal> {
    match seed {
        SymbolicCutoff::Finite(value) => {
            let shifted = arithmetic::shift(residue, value, layout.delta);
            arithmetic::increase(seed, minima[shifted])
        }
        SymbolicCutoff::Infinity => Ok(SymbolicCutoff::Infinity),
    }
}

fn acquisition_predecessor(
    layout: Layout<'_, '_, '_>,
    cutoffs: &[SymbolicCutoff],
    node: usize,
    mask: usize,
    weight: usize,
    residue: usize,
    budget: Budget,
) -> Result<(SymbolicCutoff, Budget), Refusal> {
    let source_level = arithmetic::level(weight, layout.phase.lo, layout.modulus)?;
    acquisition_loop(
        layout,
        cutoffs,
        node,
        mask,
        (weight, source_level),
        residue,
        budget,
    )
}

fn acquisition_loop(
    layout: Layout<'_, '_, '_>,
    cutoffs: &[SymbolicCutoff],
    node: usize,
    mask: usize,
    weight_and_level: (usize, usize),
    residue: usize,
    mut budget: Budget,
) -> Result<(SymbolicCutoff, Budget), Refusal> {
    let (weight, source_level) = weight_and_level;
    let mut result = SymbolicCutoff::Infinity;
    let mut atom = 0;
    while atom < layout.weights.len() {
        budget = budget.spend()?;
        if !arithmetic::contains(mask, atom) {
            let next_mask = mask | (1 << atom);
            let next_weight = arithmetic::add(weight, layout.weights[atom])?;
            let next_level = arithmetic::level(next_weight, layout.phase.lo, layout.modulus)?;
            let Some(cost) = next_level.checked_sub(source_level) else {
                return Err(Refusal::Overflow);
            };
            let shifted = arithmetic::shift(residue, cost, layout.delta);
            let next = cutoffs[check::index(layout, node, next_mask, shifted)?];
            let candidate = arithmetic::increase(next, cost)?;
            result = arithmetic::minimum(result, candidate);
        }
        atom += 1;
    }
    Ok((result, budget))
}
