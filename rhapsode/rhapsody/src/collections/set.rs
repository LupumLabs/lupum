//! A set whose removals spare what they have not seen.

use alloc::collections::btree_map;
use alloc::vec::Vec;
use core::borrow::Borrow;

use super::owner::{Dots, Index, Owner, shared};
use super::{Applied, Change, Claim, CollectionError, CollectionLimits, Prepared, Set, Snapshot};
use crate::domain::{Canonical, Dot, Scope, Writer};

/// The [`Change`] of a set.
pub type SetChange<K> = Change<K, Set>;
/// The [`Claim`] of a set.
pub type SetClaim = Claim<Set>;
/// The [`Snapshot`] of a set.
pub type SetSnapshot<K> = Snapshot<K, Set>;

/// Membership changes produced by [`ObservedSet::receive_delta`].
///
/// Keys appear in strictly ascending order. A concurrent addition of an
/// already-present key or removal of one of several surviving additions does
/// not change membership and emits nothing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SetDelta<K> {
    /// Keys that transitioned from absent to present.
    pub added: Vec<K>,
    /// Keys that transitioned from present to absent.
    pub removed: Vec<K>,
}

impl<K> Default for SetDelta<K> {
    fn default() -> Self {
        Self {
            added: Vec::new(),
            removed: Vec::new(),
        }
    }
}

impl<K> SetDelta<K> {
    /// Whether no key changed membership.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.added.is_empty() && self.removed.is_empty()
    }
}

/// One edit of a set.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SetEdit<K> {
    /// Adds the key, in place of its additions that are present.
    Insert(K),
    /// Removes the additions of the key that are present.
    Remove(K),
}

/// A replicated set in which a key is present while any addition of it survives.
///
/// A removal takes away the additions that its writer sees, so one made apart survives it. A new
/// insertion of a present key replaces them too.
///
/// A change tells what its own edit took away, and not what earlier ones did. So a replica that
/// lost one can still show what that edit had replaced or removed, even a key after its removal,
/// until a claim is answered.
#[derive(Debug)]
pub struct ObservedSet<K>(Owner<K, K, Set>);

shared!(
    ObservedSet<K: Canonical + Ord + Clone>,
    SetChange<K>, SetClaim, SetSnapshot<K>,
    Some(Index::new(|key| key))
);

impl<K: Canonical + Ord + Clone> ObservedSet<K> {
    /// Whether any addition of the key survives.
    ///
    /// Like the other lookups, it takes the key in any borrowed form, such as `&[u8]` for a
    /// `Vec<u8>`.
    #[must_use]
    pub fn contains<Q: Ord + ?Sized>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        !self.0.index().dots(key).is_empty()
    }

    /// The keys present, in ascending order.
    #[must_use]
    pub fn iter(&self) -> SetIter<'_, K> {
        SetIter(self.0.index().iter())
    }

    /// The number of keys present, not of additions.
    #[must_use]
    pub fn len(&self) -> usize {
        self.0.index().len()
    }

    /// Whether no key is present.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The surviving additions of a key, by station and counter.
    pub fn additions<'a, Q: Ord + ?Sized>(
        &'a self,
        key: &Q,
    ) -> impl Iterator<Item = Dot> + use<'a, Q, K>
    where
        K: Borrow<Q>,
    {
        self.0.index().dots(key).iter().copied()
    }

    /// Adds a key, in place of its additions that are present.
    ///
    /// For a present key this is a removal and an insertion at once, and so two events.
    ///
    /// # Errors
    ///
    /// [`CollectionError::CounterExhausted`], also if a present key needs two counters and one is
    /// left, and [`CollectionError::LimitExceeded`].
    pub fn insert(&mut self, key: K) -> Result<Applied<SetChange<K>>, CollectionError> {
        self.0.edit(key.clone(), Some(key))
    }

    /// Removes the additions of a key that are present. If there is none, the change is empty.
    ///
    /// # Errors
    ///
    /// As for [`Self::insert`].
    pub fn remove<Q: Ord + ?Sized>(
        &mut self,
        key: &Q,
    ) -> Result<Applied<SetChange<K>>, CollectionError>
    where
        K: Borrow<Q>,
    {
        self.0.remove(key)
    }

    /// Makes all of the edits in order, or none. See [`Self::prepare`].
    ///
    /// # Errors
    ///
    /// As for [`Self::prepare`].
    pub fn apply_batch(
        &mut self,
        edits: Vec<SetEdit<K>>,
    ) -> Result<Applied<SetChange<K>>, CollectionError> {
        Ok(self.prepare(edits)?.commit())
    }

    /// Works out the edits in order, each upon the last, and checks the state that they leave.
    ///
    /// Only that state must fit the limits, and none on the way. So a batch may add more than
    /// there is room for if it removes enough, first or last. One that makes no event has an empty
    /// change.
    ///
    /// ```
    /// # use rhapsody::collections::{CollectionLimits, ObservedSet, SetEdit};
    /// # use rhapsody::{Scope, Writer};
    /// # let scope = Scope { object: 42, domain: 7, generation: 0 };
    /// # let writer = Writer::assume_exclusive(1);
    /// # let mut set = ObservedSet::new(scope, writer, CollectionLimits::default());
    /// let edit = set.prepare(vec![SetEdit::Insert(b"draft".to_vec())])?;
    /// // Encode or store this first. If that fails, drop the edit, and nothing has changed.
    /// let change = edit.change().clone();
    /// let applied = edit.commit();
    /// assert_eq!(applied.change(), &change);
    /// let addition = applied.events()[0].map(|events| events.last());
    /// assert!(set.additions(b"draft".as_slice()).eq(addition));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    ///
    /// # Errors
    ///
    /// As for [`Self::insert`].
    pub fn prepare(
        &mut self,
        edits: Vec<SetEdit<K>>,
    ) -> Result<Prepared<'_, K, K, Set>, CollectionError> {
        let edits = edits.into_iter().map(|edit| match edit {
            SetEdit::Insert(key) => (key.clone(), Some(key)),
            SetEdit::Remove(key) => (key, None),
        });
        self.0.prepare(edits)
    }

    /// Applies a peer's change and returns the keys whose membership flipped.
    ///
    /// Returns an empty [`SetDelta`] when the change is already known, adds
    /// another concurrent addition to an already-present key, or retires one
    /// of several surviving additions without removing the key.
    ///
    /// ```
    /// # use rhapsody::collections::{CollectionLimits, ObservedSet};
    /// # use rhapsody::{Scope, Writer};
    /// # let scope = Scope { object: 42, domain: 7, generation: 0 };
    /// # let limits = CollectionLimits::default();
    /// let mut ada = ObservedSet::new(scope, Writer::assume_exclusive(1), limits);
    /// let mut bea = ObservedSet::new(scope, Writer::assume_exclusive(2), limits);
    /// let add = ada.insert(b"urgent".to_vec())?;
    /// let delta = bea.receive_delta(add.change())?;
    /// assert_eq!(delta.added, vec![b"urgent".to_vec()]);
    /// assert!(bea.receive_delta(add.change())?.is_empty());
    /// # Ok::<(), rhapsody::collections::CollectionError>(())
    /// ```
    ///
    /// # Errors
    ///
    /// Same admission rules and refusals as [`Self::receive`]. A refusal leaves
    /// the set unchanged.
    pub fn receive_delta(&mut self, change: &SetChange<K>) -> Result<SetDelta<K>, CollectionError> {
        let (added, removed) = self.0.receive_set_delta(change)?;
        Ok(SetDelta { added, removed })
    }
}

/// The keys of a set. See [`ObservedSet::iter`].
#[derive(Debug)]
pub struct SetIter<'a, K>(btree_map::Iter<'a, K, Dots>);

impl<'a, K> Iterator for SetIter<'a, K> {
    type Item = &'a K;

    fn next(&mut self) -> Option<Self::Item> {
        self.0.next().map(|(key, _)| key)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl<K> ExactSizeIterator for SetIter<'_, K> {}

impl<'a, K: Canonical + Ord + Clone> IntoIterator for &'a ObservedSet<K> {
    type Item = &'a K;
    type IntoIter = SetIter<'a, K>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
