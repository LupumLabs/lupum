//! A map whose removals spare what they have not seen.

use alloc::collections::btree_map;
use alloc::vec::Vec;
use core::borrow::Borrow;

use super::owner::{Dots, Index, Owner, shared};
use super::{
    Applied, Change, Claim, CollectionError, CollectionLimits, Map, Prepared, Read, Snapshot,
};
use crate::domain::{Canonical, Domain, Dot, Fingerprint, Record, Scope, Writer};

/// The [`Change`] of a map.
pub type MapChange<K, V> = Change<Entry<K, V>, Map>;
/// The [`Claim`] of a map.
pub type MapClaim = Claim<Map>;
/// The [`Snapshot`] of a map.
pub type MapSnapshot<K, V> = Snapshot<Entry<K, V>, Map>;

/// A value under its key, the record of a map.
///
/// It is encoded as the length of the key in four big-endian bytes, the key, and the value.
///
/// # Panics
///
/// A key encoded in 4 GiB or more has no length to write, so to encode or fingerprint its entry
/// panics.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry<K, V> {
    /// The key.
    pub key: K,
    /// One value that it has.
    pub value: V,
}

impl<K: Canonical, V: Canonical> Record for Entry<K, V> {
    fn fingerprint(&self) -> Fingerprint {
        let mut encoding = Vec::with_capacity(64);
        self.encode(&mut encoding);
        Fingerprint::of(&encoding)
    }
}

impl<K: Canonical, V: Canonical> Canonical for Entry<K, V> {
    fn encode(&self, out: &mut Vec<u8>) {
        let start = out.len();
        let key = start + 4;
        out.resize(key, 0);
        self.key.encode(out);
        let length = u32::try_from(out.len() - key).expect("a key is shorter than 4 GiB");
        out[start..key].copy_from_slice(&length.to_be_bytes());
        self.value.encode(out);
    }

    fn decode(bytes: &[u8]) -> Option<Self> {
        let (length, rest) = bytes.split_first_chunk()?;
        let length = usize::try_from(u32::from_be_bytes(*length)).ok()?;
        let (key, value) = rest.split_at_checked(length)?;
        Some(Self {
            key: K::decode(key)?,
            value: V::decode(value)?,
        })
    }
}

/// Resulting observable state of one key after [`ObservedMap::receive_delta`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MapKeyChange<V> {
    /// The key now reads as a single surviving value (added, updated, or resolved from concurrency).
    One {
        /// The event that wrote the surviving value.
        dot: Dot,
        /// The surviving value.
        value: V,
    },
    /// The key now has multiple concurrent surviving versions (`versions >= 2`).
    Concurrent {
        /// How many surviving versions the key has after the merge.
        versions: usize,
    },
    /// Every version of the key was removed; the key is now absent.
    Removed,
}

/// One affected key in [`MapDelta`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MapKeyDelta<K, V> {
    /// The key whose surviving versions changed.
    pub key: K,
    /// The key's resulting state after the merge.
    pub change: MapKeyChange<V>,
}

/// Per-key changes produced by [`ObservedMap::receive_delta`].
///
/// Entries appear in strictly ascending key order and include every key whose
/// surviving dot set changed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MapDelta<K, V> {
    /// Affected keys in strictly ascending order.
    pub changes: Vec<MapKeyDelta<K, V>>,
}

impl<K, V> Default for MapDelta<K, V> {
    fn default() -> Self {
        Self {
            changes: Vec::new(),
        }
    }
}

impl<K, V> MapDelta<K, V> {
    /// Whether no key's surviving versions changed.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.changes.is_empty()
    }
}

/// One edit of a map.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MapEdit<K, V> {
    /// Gives the key this value, in place of its versions that are present.
    Put(K, V),
    /// Removes the versions of the key that are present.
    Remove(K),
}

/// A replicated map that shows concurrent values of a key side by side.
///
/// A key is present while any version of it survives. A put or a removal ends the versions that
/// its writer sees, so one put apart survives it, and brings a removed key back with its value
/// alone.
///
/// A change tells what its own edit ended, and not what earlier ones did. So a replica that lost
/// one can still show what that edit had ended, beside a newer version or after the removal of the
/// key, until a claim is answered. To remove an absent key is no edit, and its empty change makes
/// up for nothing.
#[derive(Debug)]
pub struct ObservedMap<K, V>(Owner<K, Entry<K, V>, Map>);

shared!(
    ObservedMap<K: Canonical + Ord + Clone, V: Canonical + Clone>,
    MapChange<K, V>, MapClaim, MapSnapshot<K, V>,
    Some(Index::new(|entry| &entry.key))
);

impl<K: Canonical + Ord + Clone, V: Canonical + Clone> ObservedMap<K, V> {
    /// Reads a key without choosing a winner.
    ///
    /// Like the other lookups, it takes the key in any borrowed form, such as `&[u8]` for a
    /// `Vec<u8>`.
    #[must_use]
    pub fn get<Q: Ord + ?Sized>(&self, key: &Q) -> Read<'_, V>
    where
        K: Borrow<Q>,
    {
        read(&self.0.domain, self.0.index().dots(key))
    }

    /// Every surviving version of a key by station and counter, equal values included.
    pub fn versions<'a, Q: Ord + ?Sized>(
        &'a self,
        key: &Q,
    ) -> impl Iterator<Item = (Dot, &'a V)> + use<'a, Q, K, V>
    where
        K: Borrow<Q>,
    {
        versions(&self.0.domain, self.0.index().dots(key))
    }

    /// Whether any version of the key survives.
    #[must_use]
    pub fn contains<Q: Ord + ?Sized>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        !self.0.index().dots(key).is_empty()
    }

    /// The keys present, in ascending order.
    pub fn keys(&self) -> impl Iterator<Item = &K> {
        self.0.index().iter().map(|(key, _)| key)
    }

    /// Every key present with what [`Self::get`] reads for it, in ascending order.
    #[must_use]
    pub fn iter(&self) -> MapIter<'_, K, V> {
        MapIter {
            keys: self.0.index().iter(),
            domain: &self.0.domain,
        }
    }

    /// The number of keys present, not of versions.
    #[must_use]
    pub fn len(&self) -> usize {
        self.0.index().len()
    }

    /// Whether no key is present.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Gives a key this value, in place of its versions that are present.
    ///
    /// For a present key this is a removal and a put at once, and so two events.
    ///
    /// # Errors
    ///
    /// [`CollectionError::CounterExhausted`], also if a present key needs two counters and one is
    /// left, and [`CollectionError::LimitExceeded`].
    ///
    /// # Panics
    ///
    /// If a key is encoded in 4 GiB or more, before anything changes.
    pub fn put(&mut self, key: K, value: V) -> Result<Applied<MapChange<K, V>>, CollectionError> {
        self.0.edit(key.clone(), Some(Entry { key, value }))
    }

    /// Removes the versions of a key that are present. If there is none, the change is empty.
    ///
    /// # Errors
    ///
    /// As for [`Self::put`].
    pub fn remove<Q: Ord + ?Sized>(
        &mut self,
        key: &Q,
    ) -> Result<Applied<MapChange<K, V>>, CollectionError>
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
    ///
    /// # Panics
    ///
    /// If a key is encoded in 4 GiB or more, before anything changes.
    pub fn apply_batch(
        &mut self,
        edits: Vec<MapEdit<K, V>>,
    ) -> Result<Applied<MapChange<K, V>>, CollectionError> {
        Ok(self.prepare(edits)?.commit())
    }

    /// Works out the edits in order, each upon the last, and checks the state that they leave.
    ///
    /// Only that state must fit the limits, and none on the way. A batch that makes no event has
    /// an empty change.
    ///
    /// ```
    /// # use rhapsody::collections::{CollectionLimits, MapEdit, ObservedMap};
    /// # use rhapsody::{Scope, Writer};
    /// # let scope = Scope { object: 42, domain: 7, generation: 0 };
    /// # let writer = Writer::assume_exclusive(1);
    /// # let mut map = ObservedMap::new(scope, writer, CollectionLimits::default());
    /// let (key, value) = (b"title".to_vec(), b"draft".to_vec());
    /// let edit = map.prepare(vec![MapEdit::Put(key.clone(), value.clone())])?;
    /// // Encode or store this first. If that fails, drop the edit, and nothing has changed.
    /// let change = edit.change().clone();
    /// assert_eq!(edit.commit().change(), &change);
    /// assert_eq!(map.get(&key).value(), Some(&value));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    ///
    /// # Errors
    ///
    /// As for [`Self::put`].
    ///
    /// # Panics
    ///
    /// If a key is encoded in 4 GiB or more, before anything changes.
    pub fn prepare(
        &mut self,
        edits: Vec<MapEdit<K, V>>,
    ) -> Result<Prepared<'_, K, Entry<K, V>, Map>, CollectionError> {
        let edits = edits.into_iter().map(|edit| match edit {
            MapEdit::Put(key, value) => (key.clone(), Some(Entry { key, value })),
            MapEdit::Remove(key) => (key, None),
        });
        self.0.prepare(edits)
    }

    /// Applies a peer's change and returns every key whose surviving versions
    /// changed, in strictly ascending key order.
    ///
    /// Returns an empty [`MapDelta`] when the change is already known or adds
    /// no live entries and retires none.
    ///
    /// ```
    /// # use rhapsody::collections::{CollectionLimits, MapKeyChange, ObservedMap};
    /// # use rhapsody::{Scope, Writer};
    /// # let scope = Scope { object: 43, domain: 7, generation: 0 };
    /// # let limits = CollectionLimits::default();
    /// let mut ada = ObservedMap::new(scope, Writer::assume_exclusive(1), limits);
    /// let mut bea = ObservedMap::new(scope, Writer::assume_exclusive(2), limits);
    /// let put_a = ada.put(b"title".to_vec(), b"draft".to_vec())?;
    /// let _put_b = bea.put(b"title".to_vec(), b"notes".to_vec())?;
    /// let delta = bea.receive_delta(put_a.change())?;
    /// assert_eq!(delta.changes[0].change, MapKeyChange::Concurrent { versions: 2 });
    /// # Ok::<(), rhapsody::collections::CollectionError>(())
    /// ```
    ///
    /// # Errors
    ///
    /// Same admission rules and refusals as [`Self::receive`]. A refusal leaves
    /// the map unchanged.
    pub fn receive_delta(
        &mut self,
        change: &MapChange<K, V>,
    ) -> Result<MapDelta<K, V>, CollectionError> {
        self.0.receive_touched_keys(change, |owner, touched| {
            let mut changes = Vec::with_capacity(touched.len());
            for key in touched {
                let change = match read(&owner.domain, owner.index().dots(&key)) {
                    Read::Empty => MapKeyChange::Removed,
                    Read::One { dot, value } => MapKeyChange::One {
                        dot,
                        value: value.clone(),
                    },
                    Read::Concurrent { versions } => MapKeyChange::Concurrent { versions },
                };
                changes.push(MapKeyDelta { key, change });
            }
            MapDelta { changes }
        })
    }
}

/// The versions of a key with these dots.
fn versions<'a, K: Canonical, V: Canonical>(
    domain: &'a Domain<Entry<K, V>>,
    dots: &'a [Dot],
) -> impl Iterator<Item = (Dot, &'a V)> {
    dots.iter().map(|&dot| {
        let entry = domain.get(dot).expect("an indexed dot is live");
        (dot, &entry.value)
    })
}

fn read<'a, K: Canonical, V: Canonical>(
    domain: &'a Domain<Entry<K, V>>,
    dots: &'a [Dot],
) -> Read<'a, V> {
    Read::of(dots.len(), versions(domain, dots))
}

/// Every key of a map with what it reads as. See [`ObservedMap::iter`].
#[derive(Debug)]
pub struct MapIter<'a, K, V> {
    keys: btree_map::Iter<'a, K, Dots>,
    domain: &'a Domain<Entry<K, V>>,
}

impl<'a, K: Canonical, V: Canonical> Iterator for MapIter<'a, K, V> {
    type Item = (&'a K, Read<'a, V>);

    fn next(&mut self) -> Option<Self::Item> {
        let (key, dots) = self.keys.next()?;
        Some((key, read(self.domain, dots.as_slice())))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.keys.size_hint()
    }
}

impl<K: Canonical, V: Canonical> ExactSizeIterator for MapIter<'_, K, V> {}

impl<'a, K: Canonical + Ord + Clone, V: Canonical + Clone> IntoIterator for &'a ObservedMap<K, V> {
    type Item = (&'a K, Read<'a, V>);
    type IntoIter = MapIter<'a, K, V>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
