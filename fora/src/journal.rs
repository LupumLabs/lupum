//! Append-only journal framing that distinguishes crash truncation from corruption.
//!
//! ```text
//! journal := entry*
//! entry   := length (8) complement (8) checksum (8) delta-frame
//! ```
//!
//! Integers are big-endian. The bitwise complement (`!length`) guards `length` against non-correlated
//! bit flips so a corrupted length extending past EOF does not pass for a clean crash truncation
//! and silently hide subsequent entries.

use alloc::vec::Vec;
use core::iter::Copied;
use core::slice::Iter;

use crate::delta::Delta;
use crate::wire::{self, DecodeError};

/// Append-only delta log kept alongside a snapshot, ordered oldest first.
///
/// Append each record returned by [`entry`](Self::entry) and `fsync` before the next append and
/// before publishing the delta to peers. Under that discipline, a crash can only truncate the final
/// unpublished entry.
///
/// Treat journal files as strictly append-only. After syncing a fresh
/// [`Board::snapshot`](crate::Board::snapshot), atomically replace the journal with a new empty
/// file. Also rewrite both files immediately after a restart or a failed append before writing
/// anything further. Never truncate a journal file in place: a concurrent [`Glance`](crate::Glance)
/// reader could observe lost entries or a torn mix of old and new bytes.
#[derive(Clone, Debug, Default)]
pub struct Journal<'a> {
    entries: Vec<&'a [u8]>,
}

impl<'a> Journal<'a> {
    /// Parses a journal into its delta frames, ignoring a cleanly truncated trailing entry.
    ///
    /// Any malformed header or checksum mismatch on a full-length entry returns an error rather
    /// than skipping the entry, since skipping a published write could cause the station to re-mint
    /// its ID. Some filesystems extend file length before flushing data blocks on a power cut,
    /// which can surface as `DamagedJournal` because it is indistinguishable from corruption of a
    /// synced entry.
    ///
    /// # Errors
    ///
    /// Returns [`DecodeError::DamagedJournal`] with the byte offset of the corrupted entry.
    pub fn read(bytes: &'a [u8]) -> Result<Self, DecodeError> {
        let mut entries = Vec::new();
        let mut rest = bytes;
        while let Some((length, tail)) = word(rest) {
            let damaged = DecodeError::DamagedJournal(bytes.len() - rest.len());
            // A crash leaves the start of a sound entry, so what there is of this must agree.
            let complement = &tail[..tail.len().min(8)];
            if !(!length).to_be_bytes().starts_with(complement) {
                return Err(damaged);
            }
            let Some((sum, frame, next)) = body(tail, length) else {
                break;
            };
            if sum != checksum(frame) {
                return Err(damaged);
            }
            entries.push(frame);
            rest = next;
        }
        Ok(Self { entries })
    }

    /// Encodes `delta` as a single journal entry of unbounded length, or returns an empty `Vec`
    /// when `delta` is empty.
    ///
    /// Each entry is recovered atomically, so a batch combined with [`Delta::join`] is recovered
    /// whole or not at all.
    #[must_use]
    pub fn entry(delta: &Delta) -> Vec<u8> {
        let mut out = Vec::new();
        for frame in wire::encode_delta(delta, usize::MAX) {
            let length = frame.len() as u64;
            for word in [length, !length, checksum(&frame)] {
                out.extend(word.to_be_bytes());
            }
            out.extend(frame);
        }
        out
    }
}

/// The frame of each delta, oldest first.
impl<'this, 'a> IntoIterator for &'this Journal<'a> {
    type Item = &'a [u8];
    type IntoIter = Copied<Iter<'this, &'a [u8]>>;

    fn into_iter(self) -> Self::IntoIter {
        self.entries.iter().copied()
    }
}

/// The checksum, the frame, and what follows them, unless they are cut short.
fn body(tail: &[u8], length: u64) -> Option<(u64, &[u8], &[u8])> {
    let (_complement, tail) = word(tail)?;
    let (sum, tail) = word(tail)?;
    let (frame, next) = tail.split_at_checked(usize::try_from(length).ok()?)?;
    Some((sum, frame, next))
}

fn word(bytes: &[u8]) -> Option<(u64, &[u8])> {
    let (word, tail) = bytes.split_first_chunk()?;
    Some((u64::from_be_bytes(*word), tail))
}

/// FNV-1a. It catches accidents, not tampering: whoever can write here can write anything.
fn checksum(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |sum, &byte| {
        (sum ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
    })
}
