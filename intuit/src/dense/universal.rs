//! Every dense assignment must justify the retained root claim or its own impossibility.

use super::{
    DenseAssignment, DenseExclusion, DenseExclusions, DenseLayout, DenseReason, DenseRows,
    DenseSignature, locality, preflight,
};
use crate::{Budget, Claim, LimitKind, Limits, Refusal, Rows, bound};

/// Claims supported by complete dense boundary certificates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DenseClaim {
    /// Every compatible completion forces the selected formula.
    Forced,
    /// Every compatible completion does not force the selected formula.
    NotForced,
}

impl DenseClaim {
    /// The corresponding claim accepted by finite-completion refutation.
    #[must_use]
    pub const fn claim(self) -> Claim {
        match self {
            Self::Forced => Claim::Forced,
            Self::NotForced => Claim::NotForced,
        }
    }
}

/// A universal root claim backed by every assignment of the retained certificate.
///
/// The observation, formula, world and evidence remain borrowed and immutable.
/// No realization is inferred from an absent exclusion record.
#[derive(Clone, Copy, Debug)]
pub struct DenseConclusion<'r, 'm, 'f, 'p> {
    exclusions: DenseExclusions<'r, 'm, 'f, 'p>,
    claim: DenseClaim,
    work: usize,
}

impl<'r, 'm, 'f, 'p> DenseConclusion<'r, 'm, 'f, 'p> {
    /// Validated exclusions and the exact borrowed certificate.
    #[must_use]
    pub const fn exclusions(&self) -> DenseExclusions<'r, 'm, 'f, 'p> {
        self.exclusions
    }

    /// Nonforcing is distinct from forcing intuitionistic negation.
    #[must_use]
    pub const fn claim(&self) -> DenseClaim {
        self.claim
    }

    /// Charged case, reconstruction, profile, decode, local-law and slot visits.
    #[must_use]
    pub const fn work(&self) -> usize {
        self.work
    }
}

impl<'r, 'm, 'f, 'p> DenseExclusions<'r, 'm, 'f, 'p> {
    /// Validate every numbered assignment before granting a universal claim.
    ///
    /// Each case slot is charged before reconstruction. Profile, decode,
    /// local-law and immediate-edge scans consume the same work allowance.
    /// `None` rejects the proposed reasons and grants no opposite claim.
    /// Admission and exclusion work belong to their earlier validation calls.
    ///
    /// # Errors
    /// Input limits precede exclusion, reason and reconstructed-table cells.
    /// Both scratch capacities are checked before writes: reconstructed cells
    /// first, then one decoded node column. Work refusal may overwrite prefixes
    /// but returns no conclusion. Excess tails are always untouched.
    pub fn validate_cases(
        &self,
        claim: DenseClaim,
        reconstruction: &mut [bool],
        scratch: &mut [bool],
        limits: Limits,
    ) -> Result<Option<DenseConclusion<'r, 'm, 'f, 'p>>, Refusal> {
        let certificate = self.certificate();
        let subject = certificate.layout().subject();
        preflight(subject, limits)?;
        bound(
            certificate.exclusions().len(),
            limits.cells,
            LimitKind::Cells,
        )?;
        bound(certificate.reasons().len(), limits.cells, LimitKind::Cells)?;
        let required = subject.query().required_cells();
        bound(required, limits.cells, LimitKind::Cells)?;
        storage(required, reconstruction.len())?;
        storage(subject.query().formula().nodes().len(), scratch.len())?;
        let (valid, budget) = scan(
            certificate.layout(),
            certificate.exclusions(),
            certificate.reasons(),
            claim,
            reconstruction,
            scratch,
            Budget {
                remaining: limits.work,
            },
        )?;
        Ok(if valid {
            Some(DenseConclusion {
                exclusions: *self,
                claim,
                work: limits.work - budget.remaining,
            })
        } else {
            None
        })
    }
}

const fn storage(required: usize, available: usize) -> Result<(), Refusal> {
    if available < required {
        Err(Refusal::Storage {
            required,
            available,
        })
    } else {
        Ok(())
    }
}

pub(super) fn edge(
    recorded: Rows<'_>,
    source: usize,
    target: usize,
    mut budget: Budget,
) -> Result<(bool, Budget), Refusal> {
    let Some(slots) = recorded.row(source) else {
        return Ok((false, budget));
    };
    let mut position = 0;
    while position < slots.len() {
        budget = budget.spend()?;
        let entry = slots[position];
        if matches!(entry, Some(value) if value == target) {
            return Ok((true, budget));
        }
        position += 1;
    }
    Ok((false, budget))
}

pub(super) fn local_profile<'r, 'm, 'f>(
    rows: DenseRows<'r, 'm, 'f, '_>,
    world: usize,
    scratch: &mut [bool],
    budget: Budget,
) -> Result<(Option<(DenseSignature<'r, 'm, 'f>, bool)>, Budget), Refusal> {
    let (signature, budget) = rows.profile_with_budget(world, budget)?;
    let Some(signature) = signature else {
        return Ok((None, budget));
    };
    let (decoded, budget) = signature.decode_with_budget(scratch, budget)?;
    let (local, budget) = locality::scan(decoded, budget)?;
    Ok((Some((signature, local)), budget))
}

fn reason(
    rows: DenseRows<'_, '_, '_, '_>,
    exclusions: &[Option<DenseExclusion>],
    proposed: DenseReason,
    claim: DenseClaim,
    scratch: &mut [bool],
    budget: Budget,
) -> Result<(bool, Budget), Refusal> {
    match proposed {
        DenseReason::Conclusion => {
            let point = rows.assignment().layout().subject().query();
            let value = rows.value(point.world(), point.formula().nodes().len() - 1);
            let valid = matches!(
                (claim, value),
                (DenseClaim::Forced, Some(true)) | (DenseClaim::NotForced, Some(false))
            );
            Ok((valid, budget))
        }
        DenseReason::InvalidLocal { world } => {
            let (profile, budget) = local_profile(rows, world, scratch, budget)?;
            Ok((matches!(profile, Some((_, false))), budget))
        }
        DenseReason::Nonpersistent { source, target } => {
            let recorded = rows
                .assignment()
                .layout()
                .subject()
                .observation()
                .reachability()
                .rows();
            let (present, budget) = edge(recorded, source, target, budget)?;
            if !present {
                return Ok((false, budget));
            }
            let (first, budget) = rows.profile_with_budget(source, budget)?;
            let (second, budget) = rows.profile_with_budget(target, budget)?;
            let valid = match (first, second) {
                (Some(first), Some(second)) => first.index() & second.index() != first.index(),
                _ => false,
            };
            Ok((valid, budget))
        }
        DenseReason::Excluded { world } => {
            let (profile, budget) = local_profile(rows, world, scratch, budget)?;
            let valid = match profile {
                Some((signature, true)) => exclusions[signature.index()].is_some(),
                _ => false,
            };
            Ok((valid, budget))
        }
    }
}

fn case(
    assignment: DenseAssignment<'_, '_, '_>,
    exclusions: &[Option<DenseExclusion>],
    proposed: DenseReason,
    claim: DenseClaim,
    reconstruction: &mut [bool],
    scratch: &mut [bool],
    budget: Budget,
) -> Result<(bool, Budget), Refusal> {
    let (rows, budget) = assignment.reconstruct_with_budget(reconstruction, budget)?;
    reason(rows, exclusions, proposed, claim, scratch, budget)
}

fn scan(
    layout: DenseLayout<'_, '_, '_>,
    exclusions: &[Option<DenseExclusion>],
    reasons: &[DenseReason],
    claim: DenseClaim,
    reconstruction: &mut [bool],
    scratch: &mut [bool],
    mut budget: Budget,
) -> Result<(bool, Budget), Refusal> {
    let mut position = 0;
    while let Some(assignment) = layout.assignment(position) {
        budget = budget.spend()?;
        let proposed = reasons[position];
        let (valid, rest) = case(
            assignment,
            exclusions,
            proposed,
            claim,
            reconstruction,
            scratch,
            budget,
        )?;
        budget = rest;
        if !valid {
            return Ok((false, budget));
        }
        position += 1;
    }
    Ok((true, budget))
}
