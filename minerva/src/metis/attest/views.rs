use super::Cut;
use crate::metis::{DotSet, VersionVector};

impl Cut {
    /// Borrows the witnessed vector.
    ///
    /// The read the adoption bridge rides:
    /// `tracker.report(crate::metis::Vouched::trust(peer, cut.as_vector()))`
    /// feeds [`Stability`](crate::metis::Stability) without surrendering the
    /// `Cut`. Borrowing keeps the witness; see
    /// [`into_vector`](Self::into_vector) for the one-way surrender.
    #[must_use]
    pub const fn as_vector(&self) -> &VersionVector {
        &self.0
    }

    /// Surrenders the witnessed vector, consuming the `Cut`.
    ///
    /// One-way across the public API: a bare [`VersionVector`] cannot come back
    /// to being a `Cut` because there is no public vector-taking constructor,
    /// so surrendering drops the witness deliberately. The read for a caller
    /// that needs the owned vector and no longer needs the proof.
    #[must_use]
    pub fn into_vector(self) -> VersionVector {
        self.0
    }

    /// The have-set embedding of the cut: every represented dot at or below it,
    /// nothing above, no holes ([`DotSet::from_witnessed`]). This preserves the
    /// shape witness; it does not claim who holds the resulting set.
    ///
    /// For difference and owed arithmetic over cuts. Round-trips: the embedding's
    /// [`floor`](DotSet::floor) restores the witnessed vector.
    #[must_use]
    pub fn to_have_set(&self) -> DotSet {
        DotSet::from_cut(&self.0)
    }
}
