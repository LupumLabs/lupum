//! Portable text frames and the framing shared with durable checkpoints.
//!
//! Integers are big-endian. A portable frame starts with an eight-byte tag and
//! a document ID, and ends with a CRC-32/ISO-HDLC over all preceding bytes.

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use core::num::NonZeroU32;
use core::str;

use minerva::metis::{Anchor, Dot};

use crate::dots::{DotRuns, Run};
use crate::run::InsertionRun;
use crate::sync::ChangeRun;
use crate::{Change, Claim, DocumentId, Error, Limits, Snapshot};

/// Failure to encode or decode a portable snapshot, change, or claim.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum FrameError {
    /// An unsupported kind or version, or a malformed or noncanonical frame.
    #[error("invalid or unsupported frame format")]
    InvalidFormat,
    /// The checksum does not match the frame payload.
    #[error("frame checksum mismatch")]
    ChecksumMismatch,
    /// The output buffer could not be reserved.
    #[error("unable to reserve memory for the frame")]
    BufferUnavailable,
    /// The frame exceeds a retained limit or failed validation.
    #[error(transparent)]
    Invalid(#[from] Error),
}

const SNAPSHOT_V1: &[u8; 8] = b"RHAPSNP\x01";
const CHANGE_V1: &[u8; 8] = b"RHAPCHG\x01";
const CLAIM_V1: &[u8; 8] = b"RHAPCLM\x01";
const DOT_BYTES: usize = 4 + 8;
pub(crate) const CHARACTER_BYTES: usize = DOT_BYTES + 4;

// A change run holds a dot, tick, tagged anchor, and tagged length-prefixed
// content. The widest single-scalar run has an anchor and four UTF-8 bytes.
const ANCHOR_ORIGIN: u8 = 0;
const ANCHOR_AFTER: u8 = 1;
const ANCHOR_BEFORE: u8 = 2;
const CONTENT_REMOVED: u8 = 0;
const CONTENT_TEXT: u8 = 1;
const MIN_CHANGE_RUN_BYTES: usize = DOT_BYTES + 8 + 1 + 1 + 4;
const MAX_CHANGE_RUN_BYTES: usize = MIN_CHANGE_RUN_BYTES + DOT_BYTES + 4;
const RUN_BYTES: usize = DOT_BYTES + 4;
const HELD_BYTES: usize = 4 + 8;

// Tag, document, two row counts, checksum.
const SYNC_FRAMING_BYTES: usize = 8 + 16 + 4 + 4 + 4;

const fn change_bound(retained: usize) -> usize {
    SYNC_FRAMING_BYTES + MAX_CHANGE_RUN_BYTES * retained
}

// Each retained element accounts for at most one station and one removed run.
const fn claim_bound(retained: usize) -> usize {
    SYNC_FRAMING_BYTES + (HELD_BYTES + RUN_BYTES) * retained
}

// Minerva snapshot v1 has a 9-byte header and a 5-byte visibility header.
// Loci use at most 42 bytes each, including in compressed runs. Each visible
// dot can account for at most one 16-byte station row and one 16-byte run.
const SEQUENCE_HEADER_BYTES: usize = 9 + 5;
const SEQUENCE_BYTES_PER_LOCUS: usize = 42 + 16 + 16;

const fn snapshot_bound(retained: usize) -> usize {
    // Version, document, sequence length, character count, checksum.
    let framing = SNAPSHOT_V1.len() + 16 + 4 + 4 + 4;
    framing + SEQUENCE_HEADER_BYTES + (SEQUENCE_BYTES_PER_LOCUS + CHARACTER_BYTES) * retained
}

impl Snapshot {
    /// Upper bound on a portable snapshot at [`Limits::MAX_RETAINED`].
    /// Apply this limit before buffering an incoming frame.
    pub const MAX_BYTES: usize = snapshot_bound(Limits::MAX_RETAINED);

    /// Encodes the document ID, sequence with tombstones and visible characters.
    /// The frame carries no writer assignment or durable replay journal.
    ///
    /// # Errors
    ///
    /// Fails if the output cannot be reserved or represented in the v1 format.
    pub fn to_bytes(&self) -> Result<Vec<u8>, FrameError> {
        let mut frame = FrameWriter(Vec::new());
        frame.bytes(SNAPSHOT_V1)?;
        frame.bytes(&self.document().0.to_be_bytes())?;
        frame.snapshot(self, Limits::default())?;
        frame.with_checksum()
    }

    /// Decodes one complete canonical snapshot under the retained-locus cap.
    /// Authenticate its sender and history separately. The checksum only
    /// detects accidental corruption.
    ///
    /// # Errors
    ///
    /// Rejects over-budget, malformed and trailing data, checksum failures,
    /// and invalid sequence or character bindings.
    pub fn from_bytes(bytes: &[u8], limits: Limits) -> Result<Self, FrameError> {
        check_kind(bytes, SNAPSHOT_V1, snapshot_bound, limits)?;
        let (payload, checksum) = bytes.split_last_chunk().ok_or(FrameError::InvalidFormat)?;
        let mut frame = FrameReader(payload);
        if frame.fixed()? != SNAPSHOT_V1 {
            return Err(FrameError::InvalidFormat);
        }
        let document = DocumentId(u128::from_be_bytes(*frame.fixed()?));
        let fields = frame.snapshot(limits)?;
        if !frame.0.is_empty() {
            return Err(FrameError::InvalidFormat);
        }
        if crc32(payload) != u32::from_be_bytes(*checksum) {
            return Err(FrameError::ChecksumMismatch);
        }
        fields.decode(document, limits)
    }
}

impl Change {
    /// Upper bound on a change at [`Limits::MAX_RETAINED`].
    /// Apply this limit before buffering an incoming frame.
    pub const MAX_BYTES: usize = change_bound(Limits::MAX_RETAINED);

    /// Encodes the inserted runs and the removals.
    ///
    /// # Errors
    ///
    /// Fails if the output cannot be reserved or represented in the v1 format.
    pub fn to_bytes(&self) -> Result<Vec<u8>, FrameError> {
        let mut frame = FrameWriter(Vec::new());
        frame.bytes(CHANGE_V1)?;
        frame.bytes(&self.document().0.to_be_bytes())?;
        frame.length(self.inserted().len())?;
        for run in self.inserted() {
            frame.change_run(run)?;
        }
        frame.runs(self.removed())?;
        frame.with_checksum()
    }

    /// Decodes one complete canonical change under the retained-locus cap.
    ///
    /// Structure is checked here. [`Text::receive_change`](crate::Text::receive_change)
    /// checks it against held history. Authenticate the sender separately.
    ///
    /// # Errors
    ///
    /// Rejects over-budget, malformed, noncanonical and trailing data, and
    /// checksum failures.
    pub fn from_bytes(bytes: &[u8], limits: Limits) -> Result<Self, FrameError> {
        check_kind(bytes, CHANGE_V1, change_bound, limits)?;
        let (document, mut frame) = open(bytes, CHANGE_V1)?;
        let mut budget = Budget::new(limits);
        let mut inserted = Vec::new();
        for _ in 0..frame.rows(MIN_CHANGE_RUN_BYTES, &budget)? {
            inserted.push(frame.change_run(&mut budget)?);
        }
        let removed = frame.runs(&mut budget)?;
        frame.finish()?;
        Self::try_new(document, inserted, removed).ok_or(FrameError::InvalidFormat)
    }
}

/// Incoming replicated text state (`Snapshot` or `Change`), discriminated by its 8-byte frame tag.
///
/// ```
/// use rhapsode::{Text, text::{DocumentId, FrameError, Limits, Update, Writer}};
///
/// let limits = Limits::default();
/// let mut ada = Text::new(DocumentId(42), Writer::assume_exclusive(1), limits);
/// let mut bea = Text::new(DocumentId(42), Writer::assume_exclusive(2), limits);
/// let frame = ada.insert(0, "café")?.to_bytes()?;
/// match Update::from_bytes(&frame, limits)? {
///     Update::Snapshot(snapshot) => bea.receive(&snapshot)?,
///     Update::Change(change) => bea.receive_change(&change)?,
///     _ => Err(FrameError::InvalidFormat)?, // a kind that this build does not know
/// };
/// assert_eq!(bea.text(), "café");
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
#[expect(
    clippy::large_enum_variant,
    reason = "decoded one at a time and consumed"
)]
pub enum Update {
    /// Complete history.
    Snapshot(Snapshot),
    /// Edits, or an answer to a claim.
    Change(Change),
}

impl Update {
    /// Upper bound on either kind at [`Limits::MAX_RETAINED`].
    /// Apply this limit before buffering an incoming frame.
    pub const MAX_BYTES: usize = {
        assert!(Snapshot::MAX_BYTES >= Change::MAX_BYTES);
        Snapshot::MAX_BYTES
    };

    /// Decodes one complete canonical frame of either kind.
    ///
    /// # Errors
    ///
    /// As for [`Snapshot::from_bytes`] and [`Change::from_bytes`]. Any other
    /// kind is [`FrameError::InvalidFormat`].
    pub fn from_bytes(bytes: &[u8], limits: Limits) -> Result<Self, FrameError> {
        if bytes.starts_with(CHANGE_V1) {
            Change::from_bytes(bytes, limits).map(Self::Change)
        } else {
            Snapshot::from_bytes(bytes, limits).map(Self::Snapshot)
        }
    }
}

impl Claim {
    /// Upper bound on a claim at [`Limits::MAX_RETAINED`].
    /// Apply this limit before buffering an incoming frame.
    pub const MAX_BYTES: usize = claim_bound(Limits::MAX_RETAINED);

    /// Encodes the held station prefixes and removed runs.
    ///
    /// # Errors
    ///
    /// Fails if the output cannot be reserved or represented in the v1 format.
    pub fn to_bytes(&self) -> Result<Vec<u8>, FrameError> {
        let mut frame = FrameWriter(Vec::new());
        frame.bytes(CLAIM_V1)?;
        frame.bytes(&self.document().0.to_be_bytes())?;
        frame.length(self.held().len())?;
        for (&station, &end) in self.held() {
            frame.u32(station)?;
            frame.u64(end)?;
        }
        frame.runs(self.removed())?;
        frame.with_checksum()
    }

    /// Decodes one complete canonical claim under the retained-locus cap.
    /// Its truth remains a caller premise.
    ///
    /// # Errors
    ///
    /// Rejects over-budget, malformed, noncanonical and trailing data, and
    /// checksum failures.
    pub fn from_bytes(bytes: &[u8], limits: Limits) -> Result<Self, FrameError> {
        check_kind(bytes, CLAIM_V1, claim_bound, limits)?;
        let (document, mut frame) = open(bytes, CLAIM_V1)?;
        let mut budget = Budget::new(limits);
        let mut held = BTreeMap::new();
        for _ in 0..frame.rows(HELD_BYTES, &budget)? {
            let last = frame.dot()?;
            budget.retain(last.counter())?;
            if held
                .last_key_value()
                .is_some_and(|(&station, _)| station >= last.station())
            {
                return Err(FrameError::InvalidFormat);
            }
            held.insert(last.station(), last.counter());
        }
        // Removed dots repeat elements that the prefixes already charged.
        let removed = frame.runs(&mut Budget::new(limits))?;
        frame.finish()?;
        Self::try_new(document, held, removed).ok_or(FrameError::InvalidFormat)
    }
}

// Another kind of frame is malformed here, whatever the receiver's limit.
fn check_kind(
    bytes: &[u8],
    tag: &[u8; 8],
    bound: fn(usize) -> usize,
    limits: Limits,
) -> Result<(), FrameError> {
    if !bytes.starts_with(tag) || bytes.len() > bound(Limits::MAX_RETAINED) {
        return Err(FrameError::InvalidFormat);
    }
    // The fewest elements whose bound admits this length.
    let body = bytes.len().saturating_sub(bound(0));
    let elements = body.div_ceil(bound(1) - bound(0));
    Ok(limits.check(elements)?)
}

// Establishes the frame's kind and integrity before its body is interpreted.
fn open<'a>(bytes: &'a [u8], tag: &[u8; 8]) -> Result<(DocumentId, FrameReader<'a>), FrameError> {
    let (payload, checksum) = bytes.split_last_chunk().ok_or(FrameError::InvalidFormat)?;
    let mut frame = FrameReader(payload);
    if frame.fixed()? != tag {
        return Err(FrameError::InvalidFormat);
    }
    if crc32(payload) != u32::from_be_bytes(*checksum) {
        return Err(FrameError::ChecksumMismatch);
    }
    let document = DocumentId(u128::from_be_bytes(*frame.fixed()?));
    Ok((document, frame))
}

/// Retained elements that a frame has named, held to the cap.
///
/// Complete histories number their dots and ticks from one, so no element can
/// carry a counter or tick above the cap.
struct Budget {
    limits: Limits,
    used: u64,
}

impl Budget {
    const fn new(limits: Limits) -> Self {
        Self { limits, used: 0 }
    }

    /// Checks that `count` more elements fit without retaining them.
    fn admit(&self, count: usize) -> Result<(), Error> {
        self.limits.check(self.used.saturating_add(count as u64))
    }

    fn retain(&mut self, count: u64) -> Result<(), Error> {
        self.used = self.used.saturating_add(count);
        self.limits.check(self.used)
    }

    /// Checks that `len` positions from `first` fit, returning the last one.
    fn reach(&self, first: u64, len: NonZeroU32) -> Result<u64, Error> {
        let last = first.saturating_add(u64::from(len.get()) - 1);
        self.limits.check(last)?;
        Ok(last)
    }

    fn charge(&mut self, first: u64, len: NonZeroU32) -> Result<u64, Error> {
        self.retain(u64::from(len.get()))?;
        self.reach(first, len)
    }
}

/// Length-checked snapshot sections, not yet decoded.
pub(crate) struct SnapshotFields<'a> {
    sequence: &'a [u8],
    characters: &'a [u8],
}

impl SnapshotFields<'_> {
    pub(crate) fn decode(
        self,
        document: DocumentId,
        limits: Limits,
    ) -> Result<Snapshot, FrameError> {
        let characters = decode_characters(self.characters)?;
        Ok(Snapshot::try_from_sequence_bytes(
            document,
            self.sequence,
            characters,
            limits,
        )?)
    }
}

fn decode_characters(bytes: &[u8]) -> Result<BTreeMap<Dot, char>, FrameError> {
    let mut frame = FrameReader(bytes);
    let mut characters = BTreeMap::new();
    let mut previous = None;
    while !frame.0.is_empty() {
        let dot = frame.dot()?;
        if previous.is_some_and(|previous| dot <= previous) {
            return Err(FrameError::InvalidFormat);
        }
        let character = char::from_u32(frame.u32()?).ok_or(FrameError::InvalidFormat)?;
        characters.insert(dot, character);
        previous = Some(dot);
    }
    Ok(characters)
}

/// An output frame that reports failed reservations.
pub(crate) struct FrameWriter(pub(crate) Vec<u8>);

impl FrameWriter {
    pub(crate) fn with_checksum(mut self) -> Result<Vec<u8>, FrameError> {
        self.u32(crc32(&self.0))?;
        Ok(self.0)
    }

    pub(crate) fn bytes(&mut self, bytes: &[u8]) -> Result<(), FrameError> {
        self.0
            .try_reserve(bytes.len())
            .map_err(|_| FrameError::BufferUnavailable)?;
        self.0.extend_from_slice(bytes);
        Ok(())
    }

    pub(crate) fn u32(&mut self, value: u32) -> Result<(), FrameError> {
        self.bytes(&value.to_be_bytes())
    }

    pub(crate) fn u64(&mut self, value: u64) -> Result<(), FrameError> {
        self.bytes(&value.to_be_bytes())
    }

    pub(crate) fn length(&mut self, len: usize) -> Result<(), FrameError> {
        self.u32(u32::try_from(len).map_err(|_| FrameError::InvalidFormat)?)
    }

    pub(crate) fn field(&mut self, field: &[u8]) -> Result<(), FrameError> {
        self.length(field.len())?;
        self.bytes(field)
    }

    pub(crate) fn snapshot(
        &mut self,
        snapshot: &Snapshot,
        limits: Limits,
    ) -> Result<(), FrameError> {
        let characters = snapshot.characters();
        let sequence = snapshot.sequence();
        if characters.len() > limits.max_retained || sequence.skeleton_len() > limits.max_retained {
            return Err(FrameError::InvalidFormat);
        }
        let sequence = sequence
            .to_snapshot_bytes()
            .map_err(|_| FrameError::InvalidFormat)?;
        self.field(&sequence)?;
        self.length(characters.len())?;
        for (&dot, &character) in characters {
            self.dot(dot)?;
            self.u32(u32::from(character))?;
        }
        Ok(())
    }

    fn dot(&mut self, dot: Dot) -> Result<(), FrameError> {
        self.u32(dot.station())?;
        self.u64(dot.counter())
    }

    fn runs(&mut self, runs: &DotRuns) -> Result<(), FrameError> {
        self.length(runs.run_count())?;
        for run in runs.runs() {
            self.dot(run.first())?;
            self.u32(u32::try_from(run.width()).map_err(|_| FrameError::InvalidFormat)?)?;
        }
        Ok(())
    }

    fn change_run(&mut self, run: &ChangeRun) -> Result<(), FrameError> {
        self.dot(run.span.first)?;
        self.u64(run.span.first_tick)?;
        let (tag, anchor) = match run.span.anchor {
            Anchor::Origin => (ANCHOR_ORIGIN, None),
            Anchor::After(dot) => (ANCHOR_AFTER, Some(dot)),
            Anchor::Before(dot) => (ANCHOR_BEFORE, Some(dot)),
        };
        self.bytes(&[tag])?;
        if let Some(dot) = anchor {
            self.u32(dot.station)?;
            self.u64(dot.counter)?;
        }
        match &run.text {
            None => {
                self.bytes(&[CONTENT_REMOVED])?;
                self.u32(run.span.len.get())
            }
            Some(text) => {
                self.bytes(&[CONTENT_TEXT])?;
                self.field(text.as_bytes())
            }
        }
    }
}

/// CRC-32/ISO-HDLC, a check against accidental corruption only.
pub(crate) fn crc32(bytes: &[u8]) -> u32 {
    const TABLE: [u32; 256] = {
        const REFLECTED_POLYNOMIAL: u32 = 0xedb8_8320;
        let mut table = [0; 256];
        let mut index = 0;
        while index < table.len() {
            let mut remainder = index as u32;
            let mut bits = 0;
            while bits < 8 {
                let polynomial = if remainder & 1 == 0 {
                    0
                } else {
                    REFLECTED_POLYNOMIAL
                };
                remainder = (remainder >> 1) ^ polynomial;
                bits += 1;
            }
            table[index] = remainder;
            index += 1;
        }
        table
    };
    let mut remainder = u32::MAX;
    for &byte in bytes {
        remainder = (remainder >> 8) ^ TABLE[usize::from(remainder as u8 ^ byte)];
    }
    !remainder
}

/// Unread input. Reads borrow and never reserve from a declared length.
pub(crate) struct FrameReader<'a>(pub(crate) &'a [u8]);

impl<'a> FrameReader<'a> {
    pub(crate) fn bytes(&mut self, len: usize) -> Result<&'a [u8], FrameError> {
        let (bytes, rest) = self
            .0
            .split_at_checked(len)
            .ok_or(FrameError::InvalidFormat)?;
        self.0 = rest;
        Ok(bytes)
    }

    pub(crate) fn fixed<const N: usize>(&mut self) -> Result<&'a [u8; N], FrameError> {
        let (bytes, rest) = self
            .0
            .split_first_chunk()
            .ok_or(FrameError::InvalidFormat)?;
        self.0 = rest;
        Ok(bytes)
    }

    pub(crate) fn u32(&mut self) -> Result<u32, FrameError> {
        Ok(u32::from_be_bytes(*self.fixed()?))
    }

    pub(crate) fn u64(&mut self) -> Result<u64, FrameError> {
        Ok(u64::from_be_bytes(*self.fixed()?))
    }

    pub(crate) fn length(&mut self) -> Result<usize, FrameError> {
        usize::try_from(self.u32()?).map_err(|_| FrameError::InvalidFormat)
    }

    pub(crate) fn field(&mut self) -> Result<&'a [u8], FrameError> {
        let len = self.length()?;
        self.bytes(len)
    }

    pub(crate) fn snapshot(&mut self, limits: Limits) -> Result<SnapshotFields<'a>, FrameError> {
        let sequence = self.field()?;
        let body = sequence.len().saturating_sub(SEQUENCE_HEADER_BYTES);
        limits.check(body.div_ceil(SEQUENCE_BYTES_PER_LOCUS))?;
        let count = self.length()?;
        limits.check(count)?;
        let characters = self.bytes(CHARACTER_BYTES * count)?;
        Ok(SnapshotFields {
            sequence,
            characters,
        })
    }

    fn finish(&self) -> Result<(), FrameError> {
        if self.0.is_empty() {
            Ok(())
        } else {
            Err(FrameError::InvalidFormat)
        }
    }

    fn dot(&mut self) -> Result<Dot, FrameError> {
        let station = self.u32()?;
        Dot::from_parts(station, self.u64()?).map_err(|_| FrameError::InvalidFormat)
    }

    // A row count that the remaining input could actually hold.
    // Each row holds at least one element, so both the bytes and the budget
    // bound the count before any row is read.
    fn rows(&mut self, min_width: usize, budget: &Budget) -> Result<usize, FrameError> {
        let count = self.length()?;
        if count > self.0.len() / min_width {
            return Err(FrameError::InvalidFormat);
        }
        budget.admit(count)?;
        Ok(count)
    }

    fn runs(&mut self, budget: &mut Budget) -> Result<DotRuns, FrameError> {
        let mut runs = DotRuns::default();
        for _ in 0..self.rows(RUN_BYTES, budget)? {
            let first = self.dot()?;
            let len = NonZeroU32::new(self.u32()?).ok_or(FrameError::InvalidFormat)?;
            let last = budget.charge(first.counter(), len)?;
            let last = Dot::from_parts(first.station(), last).ok();
            let run = last.and_then(|last| Run::new(first, last));
            if !run.is_some_and(|run| runs.push(run)) {
                return Err(FrameError::InvalidFormat);
            }
        }
        Ok(runs)
    }

    fn anchor(&mut self, budget: &Budget) -> Result<Dot, FrameError> {
        let dot = self.dot()?;
        budget.reach(dot.counter(), NonZeroU32::MIN)?;
        Ok(dot)
    }

    fn change_run(&mut self, budget: &mut Budget) -> Result<ChangeRun, FrameError> {
        let first = self.dot()?;
        let first_tick = self.u64()?;
        let [tag] = *self.fixed()?;
        let anchor = match tag {
            ANCHOR_ORIGIN => Anchor::Origin,
            ANCHOR_AFTER => Anchor::After(self.anchor(budget)?.into()),
            ANCHOR_BEFORE => Anchor::Before(self.anchor(budget)?.into()),
            _ => return Err(FrameError::InvalidFormat),
        };
        let [tag] = *self.fixed()?;
        let (len, text) = match tag {
            CONTENT_REMOVED => (self.length()?, None),
            CONTENT_TEXT => {
                let text = str::from_utf8(self.field()?).map_err(|_| FrameError::InvalidFormat)?;
                (text.chars().count(), Some(text))
            }
            _ => return Err(FrameError::InvalidFormat),
        };
        let len = u32::try_from(len)
            .ok()
            .and_then(NonZeroU32::new)
            .ok_or(FrameError::InvalidFormat)?;
        if first_tick == 0 {
            return Err(FrameError::InvalidFormat);
        }
        budget.charge(first.counter(), len)?;
        budget.reach(first_tick, len)?;
        Ok(ChangeRun {
            span: InsertionRun {
                first,
                anchor,
                len,
                first_tick,
            },
            text: text.map(String::from),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::crc32;

    #[test]
    fn checksum_matches_the_crc32_check_value() {
        assert_eq!(crc32(b"123456789"), 0xcbf4_3926);
    }
}
