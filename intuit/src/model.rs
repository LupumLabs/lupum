//! Persistent valuations over an already validated frame.

use super::{Budget, Error, Frame, LimitKind, Limits, Matrix, Rejection, bound, product, shape};

/// A finite information model with an immutable, persistent atomic valuation.
#[derive(Clone, Copy, Debug)]
pub struct Model<'a> {
    pub(super) frame: Frame<'a>,
    pub(super) atoms: usize,
    pub(super) values: &'a [bool],
}

impl<'a> Model<'a> {
    /// Validate a row-major `worlds × atoms` atomic valuation.
    ///
    /// Atom positions define the vocabulary shared with a [`super::Formula`].
    ///
    /// # Errors
    /// Rejects incorrect shape or nonpersistent atoms. Refuses exceeded
    /// dimensions, arithmetic overflow, or exhausted work.
    pub fn new(
        frame: Frame<'a>,
        atoms: usize,
        values: &'a [bool],
        limits: Limits,
    ) -> Result<Self, Error> {
        bound(frame.worlds, limits.worlds, LimitKind::Worlds)?;
        bound(frame.access.len(), limits.cells, LimitKind::Cells)?;
        bound(atoms, limits.atoms, LimitKind::Atoms)?;
        let cells = product(frame.worlds, atoms, limits.cells)?;
        shape(Matrix::Valuation, cells, values.len())?;
        let model = Self {
            frame,
            atoms,
            values,
        };
        model.check(Budget {
            remaining: limits.work,
        })?;
        Ok(model)
    }

    fn check(self, mut budget: Budget) -> Result<(), Error> {
        let mut source = 0;
        while source < self.frame.worlds {
            budget = budget.spend()?;
            budget = self.check_source(source, budget)?;
            source += 1;
        }
        Ok(())
    }

    fn check_source(self, source: usize, mut budget: Budget) -> Result<Budget, Error> {
        let mut target = 0;
        while target < self.frame.worlds {
            budget = budget.spend()?;
            budget = self.check_atoms(source, target, budget)?;
            target += 1;
        }
        Ok(budget)
    }

    fn check_atoms(
        self,
        source: usize,
        target: usize,
        mut budget: Budget,
    ) -> Result<Budget, Error> {
        let mut atom = 0;
        while atom < self.atoms {
            budget = budget.spend()?;
            if self.frame.relates(source, target)
                && self.value(source, atom)
                && !self.value(target, atom)
            {
                return Err(Error::Rejected(Rejection::Persistence {
                    atom,
                    source,
                    target,
                }));
            }
            atom += 1;
        }
        Ok(budget)
    }

    pub(super) const fn value(self, world: usize, atom: usize) -> bool {
        self.values[world * self.atoms + atom]
    }

    /// The model's validated information preorder.
    #[must_use]
    pub const fn frame(self) -> Frame<'a> {
        self.frame
    }

    /// Declared atomic vocabulary size.
    #[must_use]
    pub const fn atoms(self) -> usize {
        self.atoms
    }

    /// Atomic truth, or `None` for an invalid coordinate.
    #[must_use]
    pub const fn atom(self, world: usize, atom: usize) -> Option<bool> {
        if world >= self.frame.worlds || atom >= self.atoms {
            return None;
        }
        Some(self.value(world, atom))
    }

    /// The validated row-major atomic valuation.
    #[must_use]
    pub const fn valuation(self) -> &'a [bool] {
        self.values
    }
}
