//! Serial exclusion production reaches a supported remainder before returning.

use super::{DenseExclusion, DenseLayout, DenseSignature, access::bit, locality, preflight};
use crate::{Budget, LimitKind, Limits, Node, Refusal, bound};

/// Complete ranked exclusions for every local signature of the retained layout.
///
/// Among local signatures, exactly those without a record are realizable.
/// Nonlocal slots also remain empty and supply no realization evidence.
/// No claim about the observed boundary or selected root follows from this alone.
///
/// ```compile_fail
/// use intuit::{DenseExclusion, DenseLayout, Limits};
/// fn overwrite(layout: DenseLayout<'_, '_, '_>, storage: &mut [Option<DenseExclusion>],
///     scratch: &mut [bool], limits: Limits) {
///     let settled = layout.saturate(storage, scratch, limits).unwrap();
///     storage[0] = None;
///     let _ = settled.exclusions();
/// }
/// ```
#[derive(Clone, Copy, Debug)]
pub struct DenseSaturation<'r, 'm, 'f, 'p> {
    layout: DenseLayout<'r, 'm, 'f>,
    exclusions: &'p [Option<DenseExclusion>],
    removed: usize,
    work: usize,
}

impl<'r, 'm, 'f, 'p> DenseSaturation<'r, 'm, 'f, 'p> {
    /// The exact observation, vocabulary, formula and selected world.
    #[must_use]
    pub const fn layout(&self) -> DenseLayout<'r, 'm, 'f> {
        self.layout
    }

    /// The initialized prefix, suitable for structural certificate admission.
    #[must_use]
    pub const fn exclusions(&self) -> &'p [Option<DenseExclusion>] {
        self.exclusions
    }

    /// Removed local signatures; present records have distinct ranks `1..=removed`.
    #[must_use]
    pub const fn removed(&self) -> usize {
        self.removed
    }

    /// Charged initialization, sweep, source, node, target and insertion visits.
    #[must_use]
    pub const fn work(&self) -> usize {
        self.work
    }
}

impl<'r, 'm, 'f> DenseLayout<'r, 'm, 'f> {
    /// Produce complete ranked exclusions without allocation.
    ///
    /// Every call clears the active exclusion prefix before scanning signatures
    /// and implication nodes in increasing order. A false implication permits
    /// removal only if all its local witnesses already have records. The source
    /// remains available during that test, preserving self-witnesses. New ranks
    /// follow insertion order. Earlier records remain unchanged within a call.
    /// A complete sweep without an insertion establishes saturation.
    ///
    /// One allowance charges each initialized cell, sweep, source, visited node,
    /// witness candidate and insertion before work. Decode and local-law scans
    /// share that allowance. The final unchanged sweep is included. Constant-time
    /// dimension checks and arithmetic have no separate charge.
    ///
    /// # Errors
    /// Input limits and active exclusion cells precede both storage checks:
    /// exclusions first, then decoded nodes. These refusals preserve both buffers.
    /// Work refusal may modify their prefixes and returns no receipt. Every retry
    /// reinitializes the active table; excess tails are always untouched. The
    /// receipt borrows no decode scratch. Admitted dimensions bound every new rank.
    pub fn saturate<'p>(
        self,
        storage: &'p mut [Option<DenseExclusion>],
        scratch: &mut [bool],
        limits: Limits,
    ) -> Result<DenseSaturation<'r, 'm, 'f, 'p>, Refusal> {
        preflight(self.subject(), limits)?;
        bound(self.signatures(), limits.cells, LimitKind::Cells)?;
        capacity(self.signatures(), storage.len())?;
        capacity(
            self.subject().query().formula().nodes().len(),
            scratch.len(),
        )?;
        let budget = initialize(
            self.signatures(),
            storage,
            Budget {
                remaining: limits.work,
            },
        )?;
        let (removed, budget) = close(self, storage, scratch, budget)?;
        Ok(DenseSaturation {
            layout: self,
            exclusions: &storage[..self.signatures()],
            removed,
            work: limits.work - budget.remaining,
        })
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

fn initialize(
    required: usize,
    storage: &mut [Option<DenseExclusion>],
    mut budget: Budget,
) -> Result<Budget, Refusal> {
    let mut position = 0;
    while position < required {
        budget = budget.spend()?;
        storage[position] = empty_exclusion();
        position += 1;
    }
    Ok(budget)
}

// Pinned Aeneas erases a nullary enum constructed directly inside this loop.
const fn empty_exclusion() -> Option<DenseExclusion> {
    None
}

fn supported(
    source: DenseSignature<'_, '_, '_>,
    left: usize,
    right: usize,
    exclusions: &[Option<DenseExclusion>],
    scratch: &mut [bool],
    mut budget: Budget,
) -> Result<(bool, Budget), Refusal> {
    let mut position = 0;
    while let Some(target) = source.layout().signature(position) {
        budget = budget.spend()?;
        let entry = exclusions[position];
        if entry.is_none() && source.index() & position == source.index() {
            let (decoded, rest) = target.decode_with_budget(scratch, budget)?;
            let (local, rest) = locality::scan(decoded, rest)?;
            budget = rest;
            if local && decoded.values()[left] && !decoded.values()[right] {
                return Ok((true, budget));
            }
        }
        position += 1;
    }
    Ok((false, budget))
}

fn reason(
    source: DenseSignature<'_, '_, '_>,
    exclusions: &[Option<DenseExclusion>],
    scratch: &mut [bool],
    mut budget: Budget,
) -> Result<(Option<usize>, Budget), Refusal> {
    let graph = source.layout().subject().query().formula();
    let mut coordinate = graph.atoms();
    let mut position = 0;
    while position < graph.nodes().len() {
        budget = budget.spend()?;
        let node = graph.nodes()[position];
        if let Node::Imp(left, right) = node {
            if !bit(source.index(), coordinate) {
                let (found, rest) = supported(source, left, right, exclusions, scratch, budget)?;
                budget = rest;
                if !found {
                    return Ok((Some(position), budget));
                }
            }
            coordinate += 1;
        }
        position += 1;
    }
    Ok((None, budget))
}

fn is_local(
    source: DenseSignature<'_, '_, '_>,
    scratch: &mut [bool],
    budget: Budget,
) -> Result<(bool, Budget), Refusal> {
    let (decoded, budget) = source.decode_with_budget(scratch, budget)?;
    locality::scan(decoded, budget)
}

fn select(
    source: DenseSignature<'_, '_, '_>,
    exclusions: &[Option<DenseExclusion>],
    scratch: &mut [bool],
    budget: Budget,
) -> Result<(Option<usize>, Budget), Refusal> {
    let (local, budget) = is_local(source, scratch, budget)?;
    if local {
        reason(source, exclusions, scratch, budget)
    } else {
        Ok((None, budget))
    }
}

fn sweep(
    layout: DenseLayout<'_, '_, '_>,
    storage: &mut [Option<DenseExclusion>],
    scratch: &mut [bool],
    mut removed: usize,
    mut budget: Budget,
) -> Result<(usize, Budget), Refusal> {
    let mut position = 0;
    while let Some(source) = layout.signature(position) {
        budget = budget.spend()?;
        let entry = storage[position];
        if entry.is_none() {
            let (implication, rest) = select(source, storage, scratch, budget)?;
            budget = rest;
            if let Some(implication) = implication {
                let Some(rank) = removed.checked_add(1) else {
                    return Err(Refusal::Overflow);
                };
                budget = budget.spend()?;
                storage[position] = Some(DenseExclusion { implication, rank });
                removed = rank;
            }
        }
        position += 1;
    }
    Ok((removed, budget))
}

fn close(
    layout: DenseLayout<'_, '_, '_>,
    storage: &mut [Option<DenseExclusion>],
    scratch: &mut [bool],
    mut budget: Budget,
) -> Result<(usize, Budget), Refusal> {
    let mut removed = 0;
    loop {
        budget = budget.spend()?;
        let (next, rest) = sweep(layout, storage, scratch, removed, budget)?;
        budget = rest;
        if next == removed {
            return Ok((removed, budget));
        }
        removed = next;
    }
}
