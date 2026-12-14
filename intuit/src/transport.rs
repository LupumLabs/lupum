//! Static classification transport between immutable finite presentations.

use crate::{
    Budget, Error, Judgement, LimitKind, Limits, Model, Query, Refusal, Rejection, Truth, bound,
};

/// A failed pointed model-map condition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TransportRejection {
    /// The actual target query constructor rejected its subject.
    Query(Rejection),
    /// A total map needs one target for each source world.
    Length {
        /// Source carrier size.
        expected: usize,
        /// Supplied map length.
        actual: usize,
    },
    /// A mapped world lies outside the target carrier.
    Target {
        /// Source world.
        world: usize,
        /// Invalid target world.
        target: usize,
    },
    /// The selected source world does not map to the selected target world.
    Root {
        /// Selected source world.
        source: usize,
        /// Requested target world.
        target: usize,
        /// Actual image of the source world.
        image: usize,
    },
    /// A positional atom differs at a source world and its image.
    AtomAgreement {
        /// Source world.
        world: usize,
        /// Atom in the complete shared vocabulary.
        atom: usize,
    },
    /// An accessible source pair has inaccessible images.
    Monotonicity {
        /// Source world.
        source: usize,
        /// Accessible source future.
        future: usize,
    },
    /// A target future has no accessible source world mapping to it.
    FutureLift {
        /// Source world whose future cone lacks the lift.
        source: usize,
        /// Uncovered target future of that world's image.
        target: usize,
    },
}

/// Rejection and resource refusal grant no transported classification.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum TransportError {
    /// The target subject or map violates the static contract.
    #[error("classification transport rejected: {0}")]
    Rejected(TransportRejection),
    /// The execution envelope is insufficient.
    #[error("classification transport refused: {0}")]
    Refused(Refusal),
}

impl From<Refusal> for TransportError {
    fn from(refusal: Refusal) -> Self {
        Self::Refused(refusal)
    }
}

impl From<Error> for TransportError {
    fn from(failure: Error) -> Self {
        match failure {
            Error::Rejected(rejection) => Self::Rejected(TransportRejection::Query(rejection)),
            Error::Refused(refusal) => Self::Refused(refusal),
        }
    }
}

/// A historical answer and its classification at an actually constructed query.
///
/// Atomic agreement, monotonicity and exact future lifting are checked over the
/// whole source carrier, including unreachable worlds. Maps may be noninjective.
/// The exact formula and both models remain borrowed immutably. This is fixed
/// model evidence; owner updates and external atom meanings need separate contact.
/// It is not another evaluation judgement or permission to execute an action.
#[derive(Clone, Copy, Debug)]
pub struct TransportedClassification<'s, 'f, 't, 'p> {
    origin: Judgement<'s, 'f>,
    target: Query<'t, 'f>,
    mapping: &'p [usize],
    work: usize,
}

impl<'s, 'f, 't, 'p> TransportedClassification<'s, 'f, 't, 'p> {
    /// The unchanged historical judgement, including its query and paid work.
    #[must_use]
    pub const fn origin(self) -> Judgement<'s, 'f> {
        self.origin
    }

    /// The actual target query with the origin's exact formula.
    #[must_use]
    pub const fn target(self) -> Query<'t, 'f> {
        self.target
    }

    /// The complete admitted source-to-target map.
    #[must_use]
    pub const fn mapping(self) -> &'p [usize] {
        self.mapping
    }

    /// The origin's classification, transported to the target query.
    #[must_use]
    pub const fn truth(self) -> Truth {
        self.origin.truth()
    }

    /// Work charged by this transport call, separate from origin evaluation.
    #[must_use]
    pub const fn work(self) -> usize {
        self.work
    }
}

impl<'s, 'f> Judgement<'s, 'f> {
    /// Check a pointed map and transport this exact formula's classification.
    ///
    /// The target query is constructed first through [`Model::query`], then both
    /// models, the formula and map are bounded. No target evaluation or scratch
    /// is needed. Each range visit and source visit costs one unit; each source
    /// then pays for every atom, source order partner and target world. Every
    /// target world also pays a full source-candidate scan, even if it is not a
    /// future or a lift has already been found. With source size `s`, target size
    /// `t` and atom count `a`, success costs `s + s * (1 + a + s + t * (1 + s))`.
    /// Failed calls retain no work receipt; callers may debit their full allowance.
    ///
    /// # Errors
    /// Rejects target query, map length/range, root, atomic, order or lift errors.
    /// Refuses exceeded dimensions, query-size overflow or exhausted work.
    pub fn check_transport<'t, 'p>(
        self,
        target: Model<'t>,
        target_world: usize,
        mapping: &'p [usize],
        limits: Limits,
    ) -> Result<TransportedClassification<'s, 'f, 't, 'p>, TransportError> {
        let origin = self.query();
        let target_query = target.query(origin.formula(), target_world)?;
        preflight(origin, target, mapping, limits)?;
        let checked = ModelMap {
            source: origin.model(),
            target,
            mapping,
        };
        let budget = checked.check_ranges(Budget {
            remaining: limits.work,
        })?;
        let image = mapping[origin.world()];
        if image != target_world {
            return Err(TransportError::Rejected(TransportRejection::Root {
                source: origin.world(),
                target: target_world,
                image,
            }));
        }
        let remaining = checked.check(budget)?;
        Ok(TransportedClassification {
            origin: self,
            target: target_query,
            mapping,
            work: limits.work - remaining.remaining,
        })
    }
}

#[derive(Clone, Copy)]
struct ModelMap<'s, 't, 'p> {
    source: Model<'s>,
    target: Model<'t>,
    mapping: &'p [usize],
}

impl ModelMap<'_, '_, '_> {
    fn check_ranges(self, mut budget: Budget) -> Result<Budget, TransportError> {
        let mut world = 0;
        while world < self.mapping.len() {
            budget = budget.spend()?;
            let target = self.mapping[world];
            if target >= self.target.frame.worlds {
                return Err(TransportError::Rejected(TransportRejection::Target {
                    world,
                    target,
                }));
            }
            world += 1;
        }
        Ok(budget)
    }

    fn check(self, mut budget: Budget) -> Result<Budget, TransportError> {
        let mut source = 0;
        while source < self.source.frame.worlds {
            budget = budget.spend()?;
            budget = self.check_atoms(source, budget)?;
            budget = self.check_order(source, budget)?;
            budget = self.check_futures(source, budget)?;
            source += 1;
        }
        Ok(budget)
    }

    fn check_atoms(self, source: usize, mut budget: Budget) -> Result<Budget, TransportError> {
        let mut atom = 0;
        while atom < self.source.atoms {
            budget = budget.spend()?;
            if self.source.value(source, atom) != self.target.value(self.mapping[source], atom) {
                return Err(TransportError::Rejected(
                    TransportRejection::AtomAgreement {
                        world: source,
                        atom,
                    },
                ));
            }
            atom += 1;
        }
        Ok(budget)
    }

    fn check_order(self, source: usize, mut budget: Budget) -> Result<Budget, TransportError> {
        let mut future = 0;
        while future < self.source.frame.worlds {
            budget = budget.spend()?;
            if self.source.frame.relates(source, future)
                && !self
                    .target
                    .frame
                    .relates(self.mapping[source], self.mapping[future])
            {
                return Err(TransportError::Rejected(TransportRejection::Monotonicity {
                    source,
                    future,
                }));
            }
            future += 1;
        }
        Ok(budget)
    }

    fn check_futures(self, source: usize, mut budget: Budget) -> Result<Budget, TransportError> {
        let mut target = 0;
        while target < self.target.frame.worlds {
            budget = budget.spend()?;
            let (found, remaining) = self.find_lift(source, target, budget)?;
            budget = remaining;
            if self.target.frame.relates(self.mapping[source], target) && !found {
                return Err(TransportError::Rejected(TransportRejection::FutureLift {
                    source,
                    target,
                }));
            }
            target += 1;
        }
        Ok(budget)
    }

    fn find_lift(
        self,
        source: usize,
        target: usize,
        mut budget: Budget,
    ) -> Result<(bool, Budget), TransportError> {
        let mut found = false;
        let mut candidate = 0;
        while candidate < self.source.frame.worlds {
            budget = budget.spend()?;
            if self.source.frame.relates(source, candidate) && self.mapping[candidate] == target {
                found = true;
            }
            candidate += 1;
        }
        Ok((found, budget))
    }
}

fn preflight(
    origin: Query<'_, '_>,
    target: Model<'_>,
    mapping: &[usize],
    limits: Limits,
) -> Result<(), TransportError> {
    let source = origin.model();
    if mapping.len() != source.frame.worlds {
        return Err(TransportError::Rejected(TransportRejection::Length {
            expected: source.frame.worlds,
            actual: mapping.len(),
        }));
    }
    bound(source.frame.worlds, limits.worlds, LimitKind::Worlds)?;
    bound(target.frame.worlds, limits.worlds, LimitKind::Worlds)?;
    bound(source.atoms, limits.atoms, LimitKind::Atoms)?;
    bound(origin.formula().nodes.len(), limits.nodes, LimitKind::Nodes)?;
    bound(source.frame.access.len(), limits.cells, LimitKind::Cells)?;
    bound(target.frame.access.len(), limits.cells, LimitKind::Cells)?;
    bound(source.values.len(), limits.cells, LimitKind::Cells)?;
    bound(target.values.len(), limits.cells, LimitKind::Cells)?;
    bound(mapping.len(), limits.cells, LimitKind::Cells)?;
    Ok(())
}

#[cfg(test)]
mod tests;

// Appended after the extracted declarations so their source lines stay fixed.
impl core::fmt::Display for TransportRejection {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            Self::Query(rejection) => write!(f, "target query rejected: {rejection}"),
            Self::Length { expected, actual } => {
                write!(f, "map has {actual} entries, expected {expected}")
            }
            Self::Target { world, target } => {
                write!(f, "world {world} maps to {target}, outside the target")
            }
            Self::Root {
                source,
                target,
                image,
            } => write!(
                f,
                "selected world {source} maps to {image}, not the selected target {target}"
            ),
            Self::AtomAgreement { world, atom } => {
                write!(f, "atom {atom} differs at world {world} and its image")
            }
            Self::Monotonicity { source, future } => write!(
                f,
                "world {source} accesses {future}, but their images are not accessible"
            ),
            Self::FutureLift { source, target } => write!(
                f,
                "target future {target} of world {source}'s image has no accessible preimage"
            ),
        }
    }
}
