//! Exact word arithmetic with explicit infinity and charged decreasing scans.

use super::SymbolicCutoff;
use crate::{Budget, LimitKind, Refusal, bound};

pub(super) const fn add(left: usize, right: usize) -> Result<usize, Refusal> {
    let Some(value) = left.checked_add(right) else {
        return Err(Refusal::Overflow);
    };
    Ok(value)
}

pub(super) fn gcd(
    mut left: usize,
    mut right: usize,
    mut budget: Budget,
) -> Result<(usize, Budget), Refusal> {
    while right != 0 {
        budget = budget.spend()?;
        let remainder = left % right;
        left = right;
        right = remainder;
    }
    Ok((left, budget))
}

pub(super) fn masks(
    atoms: usize,
    maximum: usize,
    budget: Budget,
) -> Result<(usize, Budget), Refusal> {
    bound(1, maximum, LimitKind::Cells)?;
    masks_loop(atoms, maximum, budget)
}

fn masks_loop(
    atoms: usize,
    maximum: usize,
    mut budget: Budget,
) -> Result<(usize, Budget), Refusal> {
    let mut value: usize = 1;
    let mut atom = 0;
    while atom < atoms {
        budget = budget.spend()?;
        let Some(next) = value.checked_mul(2) else {
            return Err(Refusal::Overflow);
        };
        value = next;
        bound(value, maximum, LimitKind::Cells)?;
        atom += 1;
    }
    Ok((value, budget))
}

pub(super) const fn contains(mask: usize, atom: usize) -> bool {
    (mask >> atom) & 1 != 0
}

pub(super) fn weight(
    weights: &[usize],
    mask: usize,
    mut budget: Budget,
) -> Result<(usize, Budget), Refusal> {
    let mut sum = 0;
    let mut atom = 0;
    while atom < weights.len() {
        budget = budget.spend()?;
        if contains(mask, atom) {
            sum = add(sum, weights[atom])?;
        }
        atom += 1;
    }
    Ok((sum, budget))
}

// Private callers establish modulus > 0 and both residues < modulus.
pub(super) const fn residue_add(left: usize, right: usize, modulus: usize) -> usize {
    let gap = modulus - right;
    if left >= gap {
        left - gap
    } else {
        left + right
    }
}

pub(super) const fn shift(residue: usize, cost: usize, modulus: usize) -> usize {
    let cost_residue = cost % modulus;
    if residue >= cost_residue {
        residue - cost_residue
    } else {
        modulus - (cost_residue - residue)
    }
}

#[allow(clippy::implicit_saturating_sub)]
pub(super) const fn level(weight: usize, phase: usize, modulus: usize) -> Result<usize, Refusal> {
    // This truncation is the mathematical Nat subtraction in the level,
    // not a saturation policy for overflowing finite certificate arithmetic.
    let gap = if weight > phase { weight - phase } else { 0 };
    let quotient = gap / modulus;
    if gap % modulus == 0 {
        Ok(quotient)
    } else {
        add(quotient, 1)
    }
}

pub(super) const fn less(left: SymbolicCutoff, right: SymbolicCutoff) -> bool {
    match (left, right) {
        (SymbolicCutoff::Finite(left), SymbolicCutoff::Finite(right)) => left < right,
        (SymbolicCutoff::Finite(_), SymbolicCutoff::Infinity) => true,
        (SymbolicCutoff::Infinity, _) => false,
    }
}

pub(super) const fn minimum(left: SymbolicCutoff, right: SymbolicCutoff) -> SymbolicCutoff {
    if less(left, right) { left } else { right }
}

pub(super) const fn maximum(left: SymbolicCutoff, right: SymbolicCutoff) -> SymbolicCutoff {
    if less(left, right) { right } else { left }
}

pub(super) fn increase(value: SymbolicCutoff, cost: usize) -> Result<SymbolicCutoff, Refusal> {
    match value {
        SymbolicCutoff::Finite(value) => Ok(SymbolicCutoff::Finite(add(value, cost)?)),
        SymbolicCutoff::Infinity => Ok(SymbolicCutoff::Infinity),
    }
}
