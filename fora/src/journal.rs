//! Append-only journal framing that distinguishes crash truncation from corruption.
//!
//! ```text
//! journal := entry*
//! entry   := length (8) complement (8) checksum (8) delta-frame
//! ```
//!
//! Integers are big-endian. The bitwise complement (`!length`) guards `length` against non-correlated
//! bit flips so a corrupted length extending past EOF does not pass for a clean crash truncation
//! and silently hide subsequent entries. Each frame has the number of the format, which its decoder
//! checks.

use alloc::vec::Vec;
use core::iter::Copied;
use core::slice::Iter;

use crate::delta::Delta;
use crate::wire::{self, DecodeError};

/// Append-only delta log kept alongside a snapshot, ordered oldest first.
///
/// Append the bytes of each [`Save::Entry`](crate::Save::Entry) and `fsync` before
/// [`Saving::done`](crate::Saving::done). Then a crash can only truncate the final entry, of which
/// nothing was published.
///
/// Treat journal files as strictly append-only. After syncing a fresh
/// [`Station::snapshot`](crate::Station::snapshot), atomically replace the journal with a new empty
/// file. Never truncate a journal file in place: a concurrent [`Glance`](crate::Glance) reader could
/// observe lost entries or a torn mix of old and new bytes.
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
        // Pass 1 (zero-allocation): validate every complete entry's complement header and checksum
        // so corrupt journals fail closed without allocating and valid journals allocate once.
        let mut count = 0usize;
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
            count += 1;
            rest = next;
        }
        if count == 0 {
            return Ok(Self {
                entries: Vec::new(),
            });
        }
        let mut entries = Vec::with_capacity(count);
        let mut rest = bytes;
        for _ in 0..count {
            let (length, tail) = word(rest).expect("validated in pass 1");
            let (_, frame, next) = body(tail, length).expect("validated in pass 1");
            entries.push(frame);
            rest = next;
        }
        Ok(Self { entries })
    }
}

/// Frames `delta` as one entry of any length, recovered whole or not at all. An empty one takes none.
pub(crate) fn entry(delta: &Delta) -> Vec<u8> {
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
