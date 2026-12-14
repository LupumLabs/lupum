//! Persistent valuations tied to the rows that generated their accessibility.

use super::{Error, Limits, Model, Reachability};

/// An immutable row presentation and its persistent finite model.
///
/// Constructed by [`Reachability::with_valuation`], so the model's accessibility
/// is exactly the reachability of these rows. Exhaustion flags retain their
/// caller-declared meaning; external callback agreement remains separate.
#[derive(Clone, Copy, Debug)]
pub struct Presentation<'r, 'm> {
    reachability: Reachability<'r, 'm>,
    atoms: usize,
    values: &'m [bool],
}

impl<'r, 'm> Reachability<'r, 'm> {
    /// Interpret these exact rows with a persistent atomic valuation.
    ///
    /// Atom positions define the vocabulary. Validation and work accounting
    /// are those of [`Model::new`]. All inputs remain immutably borrowed.
    ///
    /// # Errors
    /// Rejects incorrect valuation shape or nonpersistent atoms. Refuses
    /// exceeded dimensions, arithmetic overflow, or exhausted work.
    pub fn with_valuation(
        self,
        atoms: usize,
        values: &'m [bool],
        limits: Limits,
    ) -> Result<Presentation<'r, 'm>, Error> {
        let model = Model::new(self.frame(), atoms, values, limits)?;
        Ok(Presentation {
            reachability: self,
            atoms: model.atoms(),
            values: model.valuation(),
        })
    }
}

impl<'r, 'm> Presentation<'r, 'm> {
    /// The exact source rows and their constructed accessibility.
    #[must_use]
    pub const fn reachability(self) -> Reachability<'r, 'm> {
        self.reachability
    }

    /// The persistent model over this presentation's accessibility.
    #[must_use]
    pub const fn model(self) -> Model<'m> {
        Model {
            frame: self.reachability.frame(),
            atoms: self.atoms,
            values: self.values,
        }
    }
}
