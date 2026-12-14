//! A complete accessibility relation, validated without adding edges.

use super::{Budget, Error, LimitKind, Limits, Matrix, Rejection, bound, product, shape};

/// An immutable finite preorder. Distinct worlds may be mutually accessible.
#[derive(Clone, Copy, Debug)]
pub struct Frame<'a> {
    pub(super) worlds: usize,
    pub(super) access: &'a [bool],
}

impl<'a> Frame<'a> {
    /// Validate a row-major `worlds × worlds` accessibility matrix.
    ///
    /// # Errors
    /// Rejects incorrect shape, nonreflexive or nontransitive relations.
    /// Refuses exceeded dimensions, arithmetic overflow, or exhausted work.
    pub fn new(worlds: usize, access: &'a [bool], limits: Limits) -> Result<Self, Error> {
        bound(worlds, limits.worlds, LimitKind::Worlds)?;
        let cells = product(worlds, worlds, limits.cells)?;
        shape(Matrix::Accessibility, cells, access.len())?;
        let frame = Self { worlds, access };
        frame.check(Budget {
            remaining: limits.work,
        })?;
        Ok(frame)
    }

    fn check(self, mut budget: Budget) -> Result<(), Error> {
        let mut source = 0;
        while source < self.worlds {
            budget = budget.spend()?;
            if !self.relates(source, source) {
                return Err(Error::Rejected(Rejection::Reflexivity { world: source }));
            }
            budget = self.check_source(source, budget)?;
            source += 1;
        }
        Ok(())
    }

    fn check_source(self, source: usize, mut budget: Budget) -> Result<Budget, Error> {
        let mut via = 0;
        while via < self.worlds {
            budget = budget.spend()?;
            budget = self.check_targets(source, via, budget)?;
            via += 1;
        }
        Ok(budget)
    }

    fn check_targets(self, source: usize, via: usize, mut budget: Budget) -> Result<Budget, Error> {
        let mut target = 0;
        while target < self.worlds {
            budget = budget.spend()?;
            if self.relates(source, via)
                && self.relates(via, target)
                && !self.relates(source, target)
            {
                return Err(Error::Rejected(Rejection::Transitivity {
                    source,
                    via,
                    target,
                }));
            }
            target += 1;
        }
        Ok(budget)
    }

    pub(super) const fn relates(self, source: usize, target: usize) -> bool {
        self.access[source * self.worlds + target]
    }

    /// Number of worlds, including distinct members of cycles.
    #[must_use]
    pub const fn worlds(self) -> usize {
        self.worlds
    }

    /// Whether `target` extends `source`; `None` rejects an invalid coordinate.
    #[must_use]
    pub const fn accessible(self, source: usize, target: usize) -> Option<bool> {
        if source >= self.worlds || target >= self.worlds {
            return None;
        }
        Some(self.relates(source, target))
    }

    /// The validated row-major accessibility matrix.
    #[must_use]
    pub const fn accessibility(self) -> &'a [bool] {
        self.access
    }
}
