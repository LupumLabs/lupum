//! Checked positive inclusion over the complete observed pending frontier.

use super::atoms;
use crate::{Budget, LimitKind, Limits, Presentation, Refusal, bound};

/// An invalid source-to-representative proposal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoverRejection {
    /// The selected root is outside the observation.
    World {
        /// Invalid root index.
        world: usize,
    },
    /// The map must contain exactly one cell per observed world.
    Length {
        /// Observed carrier size.
        expected: usize,
        /// Supplied map length.
        actual: usize,
    },
    /// A reachable pending source has no representative.
    Missing {
        /// Uncovered source.
        source: usize,
    },
    /// An unreachable or exhausted source has a representative.
    Unexpected {
        /// Source that must contain `None`.
        source: usize,
    },
    /// A representative is outside the reachable pending frontier.
    Representative {
        /// Source selecting the representative.
        source: usize,
        /// Invalid representative index.
        representative: usize,
    },
    /// A representative does not map to itself.
    NotFixed {
        /// Source selecting the representative.
        source: usize,
        /// Representative whose own entry must name itself.
        representative: usize,
    },
    /// The representative has a positive atom absent at the source.
    Positives {
        /// Source whose extensions must remain covered.
        source: usize,
        /// Representative with stronger positive assumptions.
        representative: usize,
    },
}

/// Failed admission grants neither a cover nor a logical result.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum CoverError {
    /// The root or mapping violates the cover contract.
    #[error("frontier cover rejected: {0:?}")]
    Rejected(CoverRejection),
    /// An execution limit is insufficient.
    #[error("frontier cover refused: {0}")]
    Refused(Refusal),
}

impl From<Refusal> for CoverError {
    fn from(refusal: Refusal) -> Self {
        Self::Refused(refusal)
    }
}

/// A complete, immutable mapping to weaker pending representatives.
///
/// Each reachable pending source names a reachable pending representative whose
/// original positive atoms are a subset of the source's. Representatives map to
/// themselves; other sources contain `None`. No formula, proof, or refutation is
/// asserted. The exact observation, root, and caller-owned map remain borrowed.
#[derive(Clone, Copy, Debug)]
pub struct FrontierCover<'r, 'm, 'c> {
    observation: Presentation<'r, 'm>,
    world: usize,
    mapping: &'c [Option<usize>],
    work: usize,
}

impl<'r, 'm, 'c> FrontierCover<'r, 'm, 'c> {
    /// The exact rows, exhaustion declarations, and full positional vocabulary.
    #[must_use]
    pub const fn observation(self) -> Presentation<'r, 'm> {
        self.observation
    }

    /// The root whose reachable pending frontier is covered.
    #[must_use]
    pub const fn world(self) -> usize {
        self.world
    }

    /// One checked entry per observed world; fixed points are representatives.
    #[must_use]
    pub const fn mapping(self) -> &'c [Option<usize>] {
        self.mapping
    }

    /// Charged source visits and full-vocabulary comparisons during admission.
    #[must_use]
    pub const fn work(self) -> usize {
        self.work
    }
}

impl<'r, 'm> Presentation<'r, 'm> {
    /// Admit a producer-supplied cover without allocating or mutating storage.
    ///
    /// The map has exactly one entry per observed world. Use `Some(source)` at
    /// every reachable pending source and `None` elsewhere for identity coverage.
    /// A representative may have a larger world index than a source it covers.
    /// Fixed points exclude chains and cycles, so lookup needs no graph search.
    ///
    /// Each world visit costs one work unit. Every pending source also pays one
    /// unit per atom, including self-mappings and atoms unused by any formula.
    /// A successful call costs `worlds + pending_sources * atoms`. Failure grants
    /// no work receipt; callers may debit the entire allowance for a failed call.
    /// This admission budget is separate from subsequent proof checking.
    ///
    /// # Errors
    /// Rejects an invalid root, map length, eligibility, fixed point, or positive
    /// inclusion. Refuses exceeded observation dimensions or exhausted work.
    pub fn check_cover<'c>(
        self,
        world: usize,
        mapping: &'c [Option<usize>],
        limits: Limits,
    ) -> Result<FrontierCover<'r, 'm, 'c>, CoverError> {
        preflight(self, world, mapping, limits)?;
        let work = check_mapping(self, world, mapping, limits)?;
        Ok(FrontierCover {
            observation: self,
            world,
            mapping,
            work,
        })
    }
}

fn check_mapping(
    observation: Presentation<'_, '_>,
    world: usize,
    mapping: &[Option<usize>],
    limits: Limits,
) -> Result<usize, CoverError> {
    let mut budget = Budget {
        remaining: limits.work,
    };
    let mut source = 0;
    while source < mapping.len() {
        budget = check_source(observation, world, mapping, source, budget)?;
        source += 1;
    }
    Ok(limits.work - budget.remaining)
}

const fn pending(observation: Presentation<'_, '_>, world: usize, source: usize) -> bool {
    observation.model().frame.relates(world, source)
        && !observation.reachability().rows().prefixes()[source].exhausted
}

fn check_source(
    observation: Presentation<'_, '_>,
    world: usize,
    mapping: &[Option<usize>],
    source: usize,
    budget: Budget,
) -> Result<Budget, CoverError> {
    let budget = budget.spend()?;
    let selected = mapping[source];
    if !pending(observation, world, source) {
        return match selected {
            None => Ok(budget),
            Some(_) => Err(CoverError::Rejected(CoverRejection::Unexpected { source })),
        };
    }
    let Some(representative) = selected else {
        return Err(CoverError::Rejected(CoverRejection::Missing { source }));
    };
    if representative >= mapping.len() || !pending(observation, world, representative) {
        return Err(CoverError::Rejected(CoverRejection::Representative {
            source,
            representative,
        }));
    }
    let target = mapping[representative];
    let fixed = matches!(target, Some(target) if target == representative);
    if !fixed {
        return Err(CoverError::Rejected(CoverRejection::NotFixed {
            source,
            representative,
        }));
    }
    let model = observation.model();
    let start = source * model.atoms;
    let values = &model.values[start..start + model.atoms];
    let (compatible, remaining) = atoms(model, representative, values, true, budget)?;
    if !compatible {
        return Err(CoverError::Rejected(CoverRejection::Positives {
            source,
            representative,
        }));
    }
    Ok(remaining)
}

fn preflight(
    observation: Presentation<'_, '_>,
    world: usize,
    mapping: &[Option<usize>],
    limits: Limits,
) -> Result<(), CoverError> {
    let model = observation.model();
    if world >= model.frame.worlds {
        return Err(CoverError::Rejected(CoverRejection::World { world }));
    }
    if mapping.len() != model.frame.worlds {
        return Err(CoverError::Rejected(CoverRejection::Length {
            expected: model.frame.worlds,
            actual: mapping.len(),
        }));
    }
    bound(model.frame.worlds, limits.worlds, LimitKind::Worlds)?;
    bound(model.atoms, limits.atoms, LimitKind::Atoms)?;
    bound(model.frame.access.len(), limits.cells, LimitKind::Cells)?;
    bound(model.values.len(), limits.cells, LimitKind::Cells)?;
    bound(
        observation.reachability().rows().entries().len(),
        limits.cells,
        LimitKind::Cells,
    )?;
    bound(mapping.len(), limits.cells, LimitKind::Cells)?;
    Ok(())
}

#[cfg(test)]
mod tests;
