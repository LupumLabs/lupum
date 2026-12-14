//! Complete exclusions turn exhaustive case search into a two-sided decision.

use super::{
    DenseAssignment, DenseClaim, DenseExclusion, DenseLayout, DenseReason, DenseRows,
    DenseSaturation, DenseSignature, preflight, universal,
};
use crate::{Budget, LimitKind, Limits, Refusal, bound};

/// Complete root evidence or the first realizable assignment refuting the claim.
#[derive(Clone, Copy, Debug)]
#[allow(
    clippy::large_enum_variant,
    reason = "Typed receipts remain inline and allocation-free."
)]
pub enum DenseCaseOutcome<'r, 'm, 'f, 'e, 'p> {
    /// Every numbered assignment justifies the retained universal claim.
    Covered(DenseCoverage<'r, 'm, 'f, 'e, 'p>),
    /// At least one compatible completion refutes the retained universal claim.
    Counterassignment(DenseCounterassignment<'r, 'm, 'f, 'e>),
}

/// A universal claim with complete exclusions and one reason per assignment.
///
/// Exclusion and reason storage remain independently borrowed and immutable.
/// Scratch can be reused immediately after production.
///
/// ```compile_fail
/// use intuit::{DenseCaseOutcome, DenseClaim, DenseReason, DenseSaturation, Limits};
/// fn overwrite(settled: DenseSaturation<'_, '_, '_, '_>, reasons: &mut [DenseReason],
///     reconstruction: &mut [bool], scratch: &mut [bool], limits: Limits) {
///     let result = settled.produce_cases(DenseClaim::Forced, reasons, reconstruction, scratch, limits).unwrap();
///     if let DenseCaseOutcome::Covered(covered) = result {
///         reasons[0] = DenseReason::Conclusion;
///         let _ = covered.reasons();
///     }
/// }
/// ```
#[derive(Clone, Copy, Debug)]
pub struct DenseCoverage<'r, 'm, 'f, 'e, 'p> {
    saturation: DenseSaturation<'r, 'm, 'f, 'e>,
    reasons: &'p [DenseReason],
    claim: DenseClaim,
    work: usize,
}

impl<'r, 'm, 'f, 'e, 'p> DenseCoverage<'r, 'm, 'f, 'e, 'p> {
    /// Complete exclusions for the exact observation, formula and selected world.
    #[must_use]
    pub const fn saturation(&self) -> DenseSaturation<'r, 'm, 'f, 'e> {
        self.saturation
    }

    /// The initialized active prefix in the layout's assignment numbering.
    #[must_use]
    pub const fn reasons(&self) -> &'p [DenseReason] {
        self.reasons
    }

    /// Nonforcing remains distinct from forcing intuitionistic negation.
    #[must_use]
    pub const fn claim(&self) -> DenseClaim {
        self.claim
    }

    /// Charged case-production work, excluding earlier sizing and saturation.
    #[must_use]
    pub const fn work(&self) -> usize {
        self.work
    }
}

/// The first numbered assignment realized by a countercompletion.
///
/// Completeness comes from the retained saturation receipt. The assignment
/// preserves every reconstructed row in some finite compatible completion and
/// refutes the requested universal claim. This does not materialize that model
/// or establish the opposite universal claim. No reason or scratch storage is
/// retained.
#[derive(Clone, Copy, Debug)]
pub struct DenseCounterassignment<'r, 'm, 'f, 'e> {
    saturation: DenseSaturation<'r, 'm, 'f, 'e>,
    assignment: DenseAssignment<'r, 'm, 'f>,
    claim: DenseClaim,
    work: usize,
}

impl<'r, 'm, 'f, 'e> DenseCounterassignment<'r, 'm, 'f, 'e> {
    /// Complete exclusions supplying realizability of the pending profiles.
    #[must_use]
    pub const fn saturation(&self) -> DenseSaturation<'r, 'm, 'f, 'e> {
        self.saturation
    }

    /// Reconstructible independently of the producer's scratch buffers.
    #[must_use]
    pub const fn assignment(&self) -> DenseAssignment<'r, 'm, 'f> {
        self.assignment
    }

    /// The universal claim refuted by this assignment's compatible completion.
    #[must_use]
    pub const fn claim(&self) -> DenseClaim {
        self.claim
    }

    /// Charged production work through the first uncovered assignment.
    #[must_use]
    pub const fn work(&self) -> usize {
        self.work
    }
}

impl<'r, 'm, 'f, 'e> DenseSaturation<'r, 'm, 'f, 'e> {
    /// Produce complete case reasons or the first uncovered assignment.
    ///
    /// Assignments and worlds follow increasing stored indices. Conclusion
    /// precedes each world's locality, exclusion and recorded target checks.
    /// Closed worlds participate; disabled slots are visited and charged.
    /// Each world profile is reused for its local checks and outgoing edges.
    ///
    /// One allowance charges assignments, reconstruction, worlds, profiles,
    /// decoding, local-law checks and recorded slots before work. The assignment
    /// charge includes its completed reason write. Earlier reasons are never
    /// read; retries start at assignment zero and overwrite the completed prefix.
    /// Both outcomes retain the exact claim and saturation receipt.
    ///
    /// # Errors
    /// Input limits precede exclusion, reason and reconstruction cell limits,
    /// then reason, reconstruction and decode capacities, all before writes.
    /// Work refusal may modify active prefixes but grants neither outcome.
    /// Excess tails are always untouched. Neither outcome borrows scratch.
    pub fn produce_cases<'p>(
        self,
        claim: DenseClaim,
        reasons: &'p mut [DenseReason],
        reconstruction: &mut [bool],
        scratch: &mut [bool],
        limits: Limits,
    ) -> Result<DenseCaseOutcome<'r, 'm, 'f, 'e, 'p>, Refusal> {
        let layout = self.layout();
        let subject = layout.subject();
        preflight(subject, limits)?;
        bound(layout.signatures(), limits.cells, LimitKind::Cells)?;
        bound(layout.cases(), limits.cells, LimitKind::Cells)?;
        let required = subject.query().required_cells();
        bound(required, limits.cells, LimitKind::Cells)?;
        capacity(layout.cases(), reasons.len())?;
        capacity(required, reconstruction.len())?;
        capacity(subject.query().formula().nodes().len(), scratch.len())?;
        let (covered, budget) = scan(
            layout,
            self.exclusions(),
            claim,
            reasons,
            reconstruction,
            scratch,
            Budget {
                remaining: limits.work,
            },
        )?;
        let work = limits.work - budget.remaining;
        if let Some(assignment) = layout.assignment(covered) {
            return Ok(DenseCaseOutcome::Counterassignment(
                DenseCounterassignment {
                    saturation: self,
                    assignment,
                    claim,
                    work,
                },
            ));
        }
        Ok(DenseCaseOutcome::Covered(DenseCoverage {
            saturation: self,
            reasons: &reasons[..layout.cases()],
            claim,
            work,
        }))
    }
}

const fn capacity(required: usize, available: usize) -> Result<(), Refusal> {
    if available < required {
        Err(Refusal::Storage {
            required,
            available,
        })
    } else {
        Ok(())
    }
}

fn targets(
    rows: DenseRows<'_, '_, '_, '_>,
    source: DenseSignature<'_, '_, '_>,
    slots: &[Option<usize>],
    mut budget: Budget,
) -> Result<(Option<usize>, Budget), Refusal> {
    let mut position = 0;
    while position < slots.len() {
        budget = budget.spend()?;
        let entry = slots[position];
        if let Some(target) = entry {
            let (profile, rest) = rows.profile_with_budget(target, budget)?;
            budget = rest;
            if let Some(profile) = profile
                && source.index() & profile.index() != source.index()
            {
                return Ok((Some(target), budget));
            }
        }
        position += 1;
    }
    Ok((None, budget))
}

fn world(
    reconstructed: DenseRows<'_, '_, '_, '_>,
    source: usize,
    exclusions: &[Option<DenseExclusion>],
    scratch: &mut [bool],
    budget: Budget,
) -> Result<(Option<DenseReason>, Budget), Refusal> {
    let (profile, budget) = universal::local_profile(reconstructed, source, scratch, budget)?;
    let Some((profile, local)) = profile else {
        return Ok((None, budget));
    };
    if !local {
        return Ok((Some(DenseReason::InvalidLocal { world: source }), budget));
    }
    if exclusions[profile.index()].is_some() {
        return Ok((Some(DenseReason::Excluded { world: source }), budget));
    }
    let recorded = reconstructed
        .assignment()
        .layout()
        .subject()
        .observation()
        .reachability()
        .rows();
    let Some(slots) = recorded.row(source) else {
        return Ok((None, budget));
    };
    let (target, budget) = targets(reconstructed, profile, slots, budget)?;
    if let Some(target) = target {
        return Ok((Some(DenseReason::Nonpersistent { source, target }), budget));
    }
    Ok((None, budget))
}

fn worlds(
    rows: DenseRows<'_, '_, '_, '_>,
    exclusions: &[Option<DenseExclusion>],
    scratch: &mut [bool],
    mut budget: Budget,
) -> Result<(Option<DenseReason>, Budget), Refusal> {
    let count = rows
        .assignment()
        .layout()
        .subject()
        .query()
        .model()
        .frame()
        .worlds();
    let mut source = 0;
    while source < count {
        budget = budget.spend()?;
        let (reason, rest) = world(rows, source, exclusions, scratch, budget)?;
        budget = rest;
        if reason.is_some() {
            return Ok((reason, budget));
        }
        source += 1;
    }
    Ok((None, budget))
}

fn select(
    rows: DenseRows<'_, '_, '_, '_>,
    exclusions: &[Option<DenseExclusion>],
    claim: DenseClaim,
    scratch: &mut [bool],
    budget: Budget,
) -> Result<(Option<DenseReason>, Budget), Refusal> {
    let point = rows.assignment().layout().subject().query();
    let value = rows.value(point.world(), point.formula().nodes().len() - 1);
    if matches!(
        (claim, value),
        (DenseClaim::Forced, Some(true)) | (DenseClaim::NotForced, Some(false))
    ) {
        Ok((Some(DenseReason::Conclusion), budget))
    } else {
        worlds(rows, exclusions, scratch, budget)
    }
}

fn case(
    assignment: DenseAssignment<'_, '_, '_>,
    exclusions: &[Option<DenseExclusion>],
    claim: DenseClaim,
    reconstruction: &mut [bool],
    scratch: &mut [bool],
    budget: Budget,
) -> Result<(Option<DenseReason>, Budget), Refusal> {
    let (rows, budget) = assignment.reconstruct_with_budget(reconstruction, budget)?;
    select(rows, exclusions, claim, scratch, budget)
}

fn scan(
    layout: DenseLayout<'_, '_, '_>,
    exclusions: &[Option<DenseExclusion>],
    claim: DenseClaim,
    reasons: &mut [DenseReason],
    reconstruction: &mut [bool],
    scratch: &mut [bool],
    mut budget: Budget,
) -> Result<(usize, Budget), Refusal> {
    let mut position = 0;
    while let Some(assignment) = layout.assignment(position) {
        budget = budget.spend()?;
        let (reason, rest) = case(
            assignment,
            exclusions,
            claim,
            reconstruction,
            scratch,
            budget,
        )?;
        budget = rest;
        let Some(reason) = reason else {
            return Ok((position, budget));
        };
        reasons[position] = reason;
        position += 1;
    }
    Ok((position, budget))
}
