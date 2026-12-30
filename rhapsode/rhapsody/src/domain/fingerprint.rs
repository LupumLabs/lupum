//! Fingerprints of records and per-station digests of what is live.

use alloc::collections::BTreeMap;
use alloc::collections::btree_map::Entry;
use alloc::sync::Arc;
use core::fmt;

use minerva::metis::Dot;

/// A value stored under one dot, fixed from the moment it is written.
pub trait Record: Eq {
    /// Fingerprints the value.
    ///
    /// Like `Hash`, this is a pure function of the value: equal records have
    /// equal fingerprints. Peers compare fingerprints, so they must also compute them
    /// alike. [`Fingerprint::of`] over a canonical encoding does both.
    fn fingerprint(&self) -> Fingerprint;
}

impl<T: Record> Record for Arc<T> {
    fn fingerprint(&self) -> Fingerprint {
        T::fingerprint(self)
    }
}

/// A 64-bit fingerprint.
///
/// It exposes accidental divergence, such as one dot written twice. It is not
/// a commitment, and anyone can forge a collision. Peers compare fingerprints, so
/// [`Self::of`] is frozen.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Fingerprint(u64);

/// Sixteen lowercase hexadecimal digits.
impl fmt::Display for Fingerprint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:016x}", self.0)
    }
}

impl Fingerprint {
    /// Fingerprints bytes, usually a record's canonical encoding.
    ///
    /// Starting from the byte count, it folds in each little-endian `u64`,
    /// then the remaining zero to seven bytes padded with zeros. One step
    /// multiplies `hash ^ word` by `0x9e37_79b9_7f4a_7c15`, then xors the
    /// product with itself shifted right by 32 bits.
    #[must_use]
    pub fn of(bytes: &[u8]) -> Self {
        let (words, tail) = bytes.as_chunks::<8>();
        let mut last = [0; 8];
        last[..tail.len()].copy_from_slice(tail);
        let words = words.iter().map(|word| u64::from_le_bytes(*word));
        Self::fold(bytes.len() as u64, words, u64::from_le_bytes(last))
    }

    /// Fingerprints `count` words as [`Self::of`] would their little-endian bytes.
    pub(super) fn of_words(count: usize, words: impl Iterator<Item = u64>) -> Self {
        Self::fold(8 * count as u64, words, 0)
    }

    fn fold(len: u64, words: impl Iterator<Item = u64>, tail: u64) -> Self {
        let step = |hash: u64, word: u64| {
            let mixed = (hash ^ word).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            mixed ^ (mixed >> 32)
        };
        Self(step(words.fold(len, step), tail))
    }

    /// Restores a fingerprint from [`Self::to_bits`].
    #[must_use]
    pub const fn from_bits(bits: u64) -> Self {
        Self(bits)
    }

    /// The value to send or store.
    #[must_use]
    pub const fn to_bits(self) -> u64 {
        self.0
    }
}

/// A digest of one station's live dots and their records, in no order.
///
/// It holds the number of those dots and the wrapping sum of
/// `mix(counter, fingerprint)` over them, where `mix` is `SplitMix64`'s finalizer
/// over `counter * 0x9e37_79b9_7f4a_7c15 ^ fingerprint`. The number shows a removal
/// that leaves the sum alone, since a mix can be zero. Digests can collide, as
/// fingerprints can. Peers compare them, so the function is frozen. The default is
/// the digest of no dots.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Digest {
    live: u64,
    sum: u64,
}

impl Digest {
    /// Restores a digest from its two values.
    #[must_use]
    pub const fn new(live: u64, sum: u64) -> Self {
        Self { live, sum }
    }

    /// The number of live dots.
    #[must_use]
    pub const fn live(self) -> u64 {
        self.live
    }

    /// The wrapping sum of their mixes.
    #[must_use]
    pub const fn sum(self) -> u64 {
        self.sum
    }
}

const fn mix(counter: u64, fingerprint: Fingerprint) -> u64 {
    let mut z = counter.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ fingerprint.0;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Digests that follow each dot as it comes and goes.
///
/// Stations without live dots have no row, so equal stores have equal rows.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Support(BTreeMap<u32, Digest>);

impl Support {
    pub(super) const fn new() -> Self {
        Self(BTreeMap::new())
    }

    pub(super) fn add(&mut self, dot: Dot, fingerprint: Fingerprint) {
        let digest = self.0.entry(dot.station()).or_default();
        digest.live += 1;
        digest.sum = digest.sum.wrapping_add(mix(dot.counter(), fingerprint));
    }

    /// Takes back a dot that was added with the same fingerprint.
    pub(super) fn subtract(&mut self, dot: Dot, fingerprint: Fingerprint) {
        let Entry::Occupied(mut entry) = self.0.entry(dot.station()) else {
            return;
        };
        let digest = entry.get_mut();
        digest.live -= 1;
        digest.sum = digest.sum.wrapping_sub(mix(dot.counter(), fingerprint));
        if digest.live == 0 {
            entry.remove();
        }
    }

    pub(super) const fn digests(&self) -> &BTreeMap<u32, Digest> {
        &self.0
    }

    pub(super) fn into_digests(self) -> BTreeMap<u32, Digest> {
        self.0
    }
}
