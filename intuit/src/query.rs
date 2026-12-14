//! A checked evaluation subject, independent of its execution storage.

use super::{Error, Formula, Model, Rejection, product};

/// An immutable model, compatible formula, and in-range selected world.
///
/// Constructed by [`Model::query`]. The required evaluation storage fits in
/// `usize`; storage and work remain caller-owned execution resources.
#[derive(Clone, Copy, Debug)]
pub struct Query<'m, 'f> {
    pub(super) model: Model<'m>,
    pub(super) formula: Formula<'f>,
    pub(super) world: usize,
    pub(super) cells: usize,
}

impl<'m> Model<'m> {
    /// Bind a formula and world to this model before allocating scratch.
    ///
    /// Vocabulary positions retain their caller-assigned meanings. This checks
    /// vocabulary size, not equivalence of external atom interpretations.
    ///
    /// # Errors
    /// Rejects vocabulary mismatch or an invalid world. Refuses a required
    /// scratch size that does not fit in `usize`.
    pub fn query<'f>(self, formula: Formula<'f>, world: usize) -> Result<Query<'m, 'f>, Error> {
        if formula.atoms != self.atoms {
            return Err(Error::Rejected(Rejection::Vocabulary));
        }
        if world >= self.frame.worlds {
            return Err(Error::Rejected(Rejection::World { world }));
        }
        let cells = product(formula.nodes.len(), self.frame.worlds, usize::MAX)?;
        Ok(Query {
            model: self,
            formula,
            world,
            cells,
        })
    }
}

impl<'m, 'f> Query<'m, 'f> {
    /// The finite model in which this query is interpreted.
    #[must_use]
    pub const fn model(self) -> Model<'m> {
        self.model
    }

    /// The formula whose final node is the query root.
    #[must_use]
    pub const fn formula(self) -> Formula<'f> {
        self.formula
    }

    /// Selected world within this query's model.
    #[must_use]
    pub const fn world(self) -> usize {
        self.world
    }

    /// Overflow-checked scratch prefix length.
    ///
    /// Evaluation applies its own cell limit and leaves excess cells untouched.
    #[must_use]
    pub const fn required_cells(self) -> usize {
        self.cells
    }
}
