//! Consuming caller-order search under one conservative work envelope.

use intuit::{FrontierWitness, LimitKind, Limits, Refusal};

use crate::{Catalog, Probe, SelectionError};

/// Cumulative work reserved by one search, including unsuccessful attempts.
///
/// This is a resource report. It grants no logical or execution authority.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SearchUsage {
    attempts: usize,
    reserved_work: usize,
}

impl SearchUsage {
    /// Number of entries whose Intuit checker was invoked.
    #[must_use]
    pub const fn attempts(self) -> usize {
        self.attempts
    }

    /// Step overhead plus full per-check allowances reserved before calls.
    ///
    /// This may exceed the work actually charged by Intuit.
    #[must_use]
    pub const fn reserved_work(self) -> usize {
        self.reserved_work
    }
}

/// The first offered entry yielding an actual Intuit frontier witness.
///
/// The exact entry and witness are retained independently of evaluation scratch.
/// The proposal is not an execution receipt or forcing at the observed root.
#[derive(Clone, Copy, Debug)]
pub struct Selection<'r, 'm, 'f, 'c, 'v> {
    pub(crate) catalog: Catalog<'r, 'm, 'f, 'c, 'v>,
    pub(crate) index: usize,
    pub(crate) witness: FrontierWitness<'r, 'm, 'f, 'v>,
    pub(crate) usage: SearchUsage,
}

impl<'r, 'm, 'f, 'c, 'v> Selection<'r, 'm, 'f, 'c, 'v> {
    /// The original subject and offered entries.
    #[must_use]
    pub const fn catalog(&self) -> Catalog<'r, 'm, 'f, 'c, 'v> {
        self.catalog
    }

    /// Position of the selected entry in the original catalog.
    #[must_use]
    pub const fn index(&self) -> usize {
        self.index
    }

    /// The exact selected entry in caller storage.
    #[must_use]
    pub const fn probe(&self) -> &'c Probe {
        &self.catalog.probes[self.index]
    }

    /// The actual successful result from this entry's Intuit check.
    #[must_use]
    pub const fn witness(&self) -> FrontierWitness<'r, 'm, 'f, 'v> {
        self.witness
    }

    /// All attempted-entry reservations through the selected entry.
    #[must_use]
    pub const fn usage(&self) -> SearchUsage {
        self.usage
    }
}

/// The result of one bounded search step, distinct from any resource refusal.
#[derive(Debug)]
#[allow(
    clippy::large_enum_variant,
    reason = "Subject-bound evidence remains inline and allocation-free."
)]
pub enum StepOutcome<'r, 'm, 'f, 'c, 'v> {
    /// This entry supplied no witness; the next entry remains to be checked.
    Continue(Search<'r, 'm, 'f, 'c, 'v>),
    /// The first witness in caller order.
    Selected(Selection<'r, 'm, 'f, 'c, 'v>),
    /// Every offered entry was checked and none supplied a witness.
    ///
    /// This establishes no negation, external row exhaustion, or completeness
    /// beyond the offered catalog.
    NoMatch(SearchUsage),
}

/// An owned search continuation retaining its exact catalog and allowances.
///
/// Each [`Self::step`] consumes the continuation. Its next entry and cumulative
/// reservations cannot be reset or changed. A caller may stop at any boundary
/// or start a fresh search explicitly with [`Catalog::search`].
///
/// ```compile_fail,E0382
/// use intuitif::Search;
///
/// fn replay(search: Search<'_, '_, '_, '_, '_>, scratch: &mut [bool]) {
///     let _ = search.step(scratch);
///     let _ = search.step(scratch);
/// }
/// ```
#[derive(Debug)]
pub struct Search<'r, 'm, 'f, 'c, 'v> {
    catalog: Catalog<'r, 'm, 'f, 'c, 'v>,
    check_limits: Limits,
    work: usize,
    usage: SearchUsage,
}

impl<'r, 'm, 'f, 'c, 'v> Catalog<'r, 'm, 'f, 'c, 'v> {
    /// Start a caller-order search with fixed checker and total allowances.
    ///
    /// Starting performs no checks or scratch writes. Admission's independent
    /// work is excluded from this search's [`SearchUsage`].
    #[must_use]
    pub const fn search(self, check_limits: Limits, work: usize) -> Search<'r, 'm, 'f, 'c, 'v> {
        Search {
            catalog: self,
            check_limits,
            work,
            usage: SearchUsage {
                attempts: 0,
                reserved_work: 0,
            },
        }
    }
}

impl<'r, 'm, 'f, 'c, 'v> Search<'r, 'm, 'f, 'c, 'v> {
    /// The unchanged subject and offered entries for this search.
    #[must_use]
    pub const fn catalog(&self) -> Catalog<'r, 'm, 'f, 'c, 'v> {
        self.catalog
    }

    /// Cumulative reservations before the next step.
    ///
    /// The number of attempts is also the next entry's index.
    #[must_use]
    pub const fn usage(&self) -> SearchUsage {
        self.usage
    }

    /// Total work still available for attempted-entry reservations.
    #[must_use]
    pub const fn remaining_work(&self) -> usize {
        self.work - self.usage.reserved_work
    }

    /// Consume this continuation and check at most one offered entry.
    ///
    /// Before the checker call, reserve `check_limits.work + 1` units: one step
    /// unit and the full fixed Intuit work allowance. The checker receives those
    /// limits unchanged. Rejected profiles, unreachable sources, and checker
    /// errors retain their full reservation. An empty catalog or the final
    /// no-witness attempt returns [`StepOutcome::NoMatch`] immediately.
    ///
    /// Intuit owns evaluation and scratch writes. Excess scratch is untouched;
    /// a checker refusal can leave partial active scratch and no selection.
    /// No outcome borrows scratch. Retry starts a fresh search and may
    /// intentionally reuse the actual buffers left by the refused step.
    ///
    /// # Errors
    /// Refuses an overflowing reservation or an insufficient total allowance
    /// before invoking the next checker. Propagates an indexed Intuit error
    /// after reserving that attempt. Neither error supplies a logical answer.
    pub fn step(
        self,
        scratch: &mut [bool],
    ) -> Result<StepOutcome<'r, 'm, 'f, 'c, 'v>, SelectionError> {
        let Self {
            catalog,
            check_limits,
            work,
            usage: prior,
        } = self;
        let index = prior.attempts;
        if index == catalog.probes.len() {
            return Ok(StepOutcome::NoMatch(prior));
        }
        let Some(reservation) = check_limits.work.checked_add(1) else {
            return Err(SelectionError::Refused {
                next: index,
                cause: Refusal::Overflow,
                usage: prior,
            });
        };
        if reservation > work - prior.reserved_work {
            return Err(SelectionError::Refused {
                next: index,
                cause: Refusal::Budget(LimitKind::Work),
                usage: prior,
            });
        }
        let usage = SearchUsage {
            attempts: index + 1,
            reserved_work: prior.reserved_work + reservation,
        };
        let probe = catalog.probes[index];
        let atoms = catalog.subject.query().model().atoms();
        // Admission checked this exact width and immutable storage range.
        let values = &catalog.profiles[probe.offset..probe.offset + atoms];
        let checked = catalog
            .subject
            .check(probe.source, values, scratch, check_limits);
        match checked {
            Ok(Some(witness)) => Ok(StepOutcome::Selected(Selection {
                catalog,
                index,
                witness,
                usage,
            })),
            Ok(None) => {
                if usage.attempts == catalog.probes.len() {
                    Ok(StepOutcome::NoMatch(usage))
                } else {
                    Ok(StepOutcome::Continue(Self {
                        catalog,
                        check_limits,
                        work,
                        usage,
                    }))
                }
            }
            Err(error) => Err(SelectionError::Checker {
                index,
                error,
                usage,
            }),
        }
    }
}
