//! A register that keeps concurrent values.

use alloc::vec::Vec;

use super::owner::{Owner, shared};
use super::{
    Applied, Change, Claim, CollectionError, CollectionLimits, Prepared, Register, Snapshot,
};
use crate::domain::{Canonical, Dot, Scope, Writer};

/// The [`Change`] of a register.
pub type RegisterChange<V> = Change<V, Register>;
/// The [`Claim`] of a register.
pub type RegisterClaim = Claim<Register>;
/// The [`Snapshot`] of a register.
pub type RegisterSnapshot<V> = Snapshot<V, Register>;

/// One edit of a register.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RegisterEdit<V> {
    /// Replaces every version present with this value.
    Assign(V),
    /// Removes every version present.
    Clear,
}

/// What a register, or a key of a map, reads as. It never chooses between concurrent versions.
#[derive(Debug, PartialEq, Eq)]
pub enum Read<'a, V> {
    /// No version survives.
    Empty,
    /// One version survives.
    One {
        /// The dot of the edit that gave it.
        dot: Dot,
        /// Its value.
        value: &'a V,
    },
    /// Several versions survive. `versions` has them all.
    Concurrent {
        /// How many, counting equal values apart.
        versions: usize,
    },
}

impl<V> Copy for Read<'_, V> {}

impl<V> Clone for Read<'_, V> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<'a, V> Read<'a, V> {
    /// The value, if a single version survives. Concurrent ones have none, even if all are equal.
    #[must_use]
    pub const fn value(self) -> Option<&'a V> {
        match self {
            Self::One { value, .. } => Some(value),
            Self::Empty | Self::Concurrent { .. } => None,
        }
    }

    /// How many versions survive.
    #[must_use]
    pub const fn versions(self) -> usize {
        match self {
            Self::Empty => 0,
            Self::One { .. } => 1,
            Self::Concurrent { versions } => versions,
        }
    }

    /// Reads all of the versions, of which there are `count`.
    pub(super) fn of(count: usize, mut all: impl Iterator<Item = (Dot, &'a V)>) -> Self {
        match (all.next(), count) {
            (None, _) => Self::Empty,
            (Some((dot, value)), 1) => Self::One { dot, value },
            _ => Self::Concurrent { versions: count },
        }
    }
}

/// A replicated register that shows concurrent assignments side by side.
///
/// An assignment replaces the versions that its writer sees. Assignments made apart all survive
/// until a later one has seen them.
///
/// The change of an edit tells the whole state, so whoever receives it shows no version that the
/// writer had replaced, even if changes in between were lost. A replica that lost the latest one
/// is behind until the next, or until a claim is answered. To clear an empty register is no edit,
/// and its empty change makes up for nothing.
#[derive(Debug)]
pub struct MultiValueRegister<V>(Owner<(), V, Register>);

shared!(
    MultiValueRegister<V: Canonical + Clone>,
    RegisterChange<V>, RegisterClaim, RegisterSnapshot<V>,
    None
);

impl<V: Canonical + Clone> MultiValueRegister<V> {
    /// Reads the register without choosing a winner.
    #[must_use]
    pub fn read(&self) -> Read<'_, V> {
        Read::of(self.0.domain.live_len(), self.versions())
    }

    /// Every surviving version by station and counter, equal values included.
    pub fn versions(&self) -> impl Iterator<Item = (Dot, &V)> {
        self.0.domain.live()
    }

    /// Replaces every version present.
    ///
    /// # Errors
    ///
    /// [`CollectionError::CounterExhausted`] and [`CollectionError::LimitExceeded`].
    pub fn assign(&mut self, value: V) -> Result<Applied<RegisterChange<V>>, CollectionError> {
        self.0.edit((), Some(value))
    }

    /// Removes every version present. If there is none, the change is empty.
    ///
    /// # Errors
    ///
    /// As for [`Self::assign`].
    pub fn clear(&mut self) -> Result<Applied<RegisterChange<V>>, CollectionError> {
        self.0.edit((), None)
    }

    /// Makes all of the edits in order, or none. See [`Self::prepare`].
    ///
    /// # Errors
    ///
    /// As for [`Self::prepare`].
    pub fn apply_batch(
        &mut self,
        edits: Vec<RegisterEdit<V>>,
    ) -> Result<Applied<RegisterChange<V>>, CollectionError> {
        Ok(self.prepare(edits)?.commit())
    }

    /// Works out the edits in order, each upon the last, and checks the state that they leave.
    ///
    /// Only that state must fit the limits, and none on the way. A batch that makes no event has an
    /// empty change.
    ///
    /// # Errors
    ///
    /// As for [`Self::assign`].
    pub fn prepare(
        &mut self,
        edits: Vec<RegisterEdit<V>>,
    ) -> Result<Prepared<'_, (), V, Register>, CollectionError> {
        let edits = edits.into_iter().map(|edit| match edit {
            RegisterEdit::Assign(value) => ((), Some(value)),
            RegisterEdit::Clear => ((), None),
        });
        self.0.prepare(edits)
    }
}
