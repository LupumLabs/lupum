//! Ranked exclusions retain their admitted table and require every local witness.

use super::{DenseCertificate, DenseExclusion, DenseLayout, DenseSignature, locality, preflight};
use crate::{Budget, LimitKind, Limits, Node, Refusal, bound};

/// Logically valid ranked exclusions for the retained certificate.
///
/// A missing record supplies no realization evidence. Case reasons remain
/// unchecked, so this receipt grants no universal root conclusion.
///
/// ```compile_fail
/// use intuit::{DenseExclusion, DenseLayout, DenseReason, Limits};
/// fn overwrite(layout: DenseLayout<'_, '_, '_>, entries: &mut [Option<DenseExclusion>],
///     reasons: &[DenseReason], scratch: &mut [bool], limits: Limits) {
///     let certificate = layout.certificate(entries, reasons, limits).unwrap();
///     let checked = certificate.validate_exclusions(scratch, limits).unwrap().unwrap();
///     entries[0] = None;
///     let _ = checked.certificate();
/// }
/// ```
#[derive(Clone, Copy, Debug)]
pub struct DenseExclusions<'r, 'm, 'f, 'p> {
    certificate: DenseCertificate<'r, 'm, 'f, 'p>,
    work: usize,
}

impl<'r, 'm, 'f, 'p> DenseExclusions<'r, 'm, 'f, 'p> {
    /// The exact admitted subject and borrowed evidence tables.
    #[must_use]
    pub const fn certificate(&self) -> DenseCertificate<'r, 'm, 'f, 'p> {
        self.certificate
    }

    /// Charged source, target, decode and local-law visits in this check.
    #[must_use]
    pub const fn work(&self) -> usize {
        self.work
    }
}

impl<'r, 'm, 'f, 'p> DenseCertificate<'r, 'm, 'f, 'p> {
    /// Validate every ranked exclusion using one caller-owned decode buffer.
    ///
    /// A local source must have a false reason implication. Every containing
    /// local target with a true antecedent and false consequent must have a
    /// record of strictly lower rank. Nonlocal sources are ignored.
    ///
    /// Source slots and candidate targets are charged before inspection. Each
    /// decode and local-law visit uses the same work allowance. Missing source
    /// records need no decoding; noncontaining targets need no decoding either.
    /// `None` means the proposed exclusions fail these laws, never realizability.
    ///
    /// # Errors
    /// Input and exclusion-table cell limits precede scanning. Each decode checks
    /// storage before writes and charges every node before writing it. Refusal
    /// returns no verdict and can leave a partially decoded prefix. Excess
    /// scratch remains untouched; no scratch borrow survives this call.
    pub fn validate_exclusions(
        &self,
        scratch: &mut [bool],
        limits: Limits,
    ) -> Result<Option<DenseExclusions<'r, 'm, 'f, 'p>>, Refusal> {
        preflight(self.layout().subject(), limits)?;
        bound(self.exclusions().len(), limits.cells, LimitKind::Cells)?;
        let (valid, budget) = scan(
            self.layout(),
            self.exclusions(),
            scratch,
            Budget {
                remaining: limits.work,
            },
        )?;
        Ok(if valid {
            Some(DenseExclusions {
                certificate: *self,
                work: limits.work - budget.remaining,
            })
        } else {
            None
        })
    }
}

const fn precedes(entry: DenseExclusion, predecessor: Option<DenseExclusion>) -> bool {
    match predecessor {
        Some(predecessor) => predecessor.rank < entry.rank,
        None => false,
    }
}

fn targets(
    source: DenseSignature<'_, '_, '_>,
    entry: DenseExclusion,
    left: usize,
    right: usize,
    exclusions: &[Option<DenseExclusion>],
    scratch: &mut [bool],
    mut budget: Budget,
) -> Result<(bool, Budget), Refusal> {
    let layout = source.layout();
    let word = source.index();
    let mut position = 0;
    while let Some(target) = layout.signature(position) {
        budget = budget.spend()?;
        if word & position == word {
            let (decoded, rest) = target.decode_with_budget(scratch, budget)?;
            let (local, rest) = locality::scan(decoded, rest)?;
            budget = rest;
            let values = decoded.values();
            if local && values[left] && !values[right] && !precedes(entry, exclusions[position]) {
                return Ok((false, budget));
            }
        }
        position += 1;
    }
    Ok((true, budget))
}

enum Source {
    Ignored,
    Invalid,
    Witnesses { left: usize, right: usize },
}

fn classify(
    source: DenseSignature<'_, '_, '_>,
    entry: DenseExclusion,
    scratch: &mut [bool],
    budget: Budget,
) -> Result<(Source, Budget), Refusal> {
    let (decoded, budget) = source.decode_with_budget(scratch, budget)?;
    let (local, budget) = locality::scan(decoded, budget)?;
    if !local {
        return Ok((Source::Ignored, budget));
    }
    if decoded.values()[entry.implication] {
        return Ok((Source::Invalid, budget));
    }
    let node = source.layout().subject().query().formula().nodes()[entry.implication];
    let state = match node {
        Node::Imp(left, right) => Source::Witnesses { left, right },
        _ => Source::Invalid,
    };
    Ok((state, budget))
}

fn row(
    layout: DenseLayout<'_, '_, '_>,
    position: usize,
    entry: Option<DenseExclusion>,
    exclusions: &[Option<DenseExclusion>],
    scratch: &mut [bool],
    budget: Budget,
) -> Result<(bool, Budget), Refusal> {
    let Some(entry) = entry else {
        return Ok((true, budget));
    };
    let Some(source) = layout.signature(position) else {
        return Ok((false, budget));
    };
    let (state, budget) = classify(source, entry, scratch, budget)?;
    match state {
        Source::Ignored => Ok((true, budget)),
        Source::Invalid => Ok((false, budget)),
        Source::Witnesses { left, right } => {
            targets(source, entry, left, right, exclusions, scratch, budget)
        }
    }
}

pub(super) fn scan(
    layout: DenseLayout<'_, '_, '_>,
    exclusions: &[Option<DenseExclusion>],
    scratch: &mut [bool],
    mut budget: Budget,
) -> Result<(bool, Budget), Refusal> {
    let mut position = 0;
    while position < exclusions.len() {
        budget = budget.spend()?;
        let entry = exclusions[position];
        let (valid, rest) = row(layout, position, entry, exclusions, scratch, budget)?;
        budget = rest;
        if !valid {
            return Ok((false, budget));
        }
        position += 1;
    }
    Ok((true, budget))
}
