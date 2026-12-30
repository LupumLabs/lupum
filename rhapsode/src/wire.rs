//! The bodies of portable text frames, and the fields shared with durable
//! checkpoints. Integers are big-endian. The scope of a text frame is its
//! document ID.

use alloc::string::String;
use alloc::vec::Vec;
use core::num::NonZeroU32;
use core::str;

use minerva::metis::{Anchor, Dot};

use crate::domain::Scope;
use crate::domain::{DotRuns, Run};
use crate::envelope::{self, CHECKSUM_BYTES, ENVELOPE_BYTES, Family, Kind, Tag, change_kind};
use crate::text::run::InsertionRun;
use crate::text::sync::{ChangeRun, HistoryRun};
use crate::text::{Change, Claim, DocumentId, Snapshot, TextError, TextLimits};

/// Failure to encode or decode a snapshot, change, claim, or durable checkpoint.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum FrameError {
    /// The bytes are no frame, or a malformed or noncanonical one.
    #[error("invalid frame format")]
    InvalidFormat,
    /// The checksum does not match the frame payload.
    #[error("frame checksum mismatch")]
    ChecksumMismatch,
    /// The frame is of another version than the one read here. A snapshot, change
    /// or claim is intact then. A checkpoint may also be damaged in this one byte,
    /// because only its own version says where to find its checksum.
    #[error("unknown frame version {0}")]
    UnknownVersion(u8),
    /// The frame is intact, but no family has this code.
    #[error("unknown frame family {0}")]
    UnknownFamily(u8),
    /// The frame is intact, but its family has no kind with this code.
    #[error("unknown frame kind {kind} in family {family:?}")]
    UnknownKind {
        /// The family, which is known.
        family: Family,
        /// The code of the kind.
        kind: u8,
    },
    /// The frame is intact and known, but this decoder is for another one.
    #[error("unexpected frame: {family:?} {kind:?}")]
    Unexpected {
        /// The family of the frame.
        family: Family,
        /// The kind of the frame.
        kind: Kind,
    },
    /// The output buffer could not be reserved.
    #[error("unable to reserve memory for the frame")]
    BufferUnavailable,
    /// The frame exceeds a retained limit or failed validation.
    #[error(transparent)]
    Invalid(#[from] TextError),
}

impl FrameError {
    /// The name of the variant, or the [code](TextError::code) of what is
    /// [`Invalid`](Self::Invalid). It stays the same however the message changes.
    #[must_use]
    pub const fn code(&self) -> &'static str {
        match self {
            Self::InvalidFormat => "InvalidFormat",
            Self::ChecksumMismatch => "ChecksumMismatch",
            Self::UnknownVersion(_) => "UnknownVersion",
            Self::UnknownFamily(_) => "UnknownFamily",
            Self::UnknownKind { .. } => "UnknownKind",
            Self::Unexpected { .. } => "Unexpected",
            Self::BufferUnavailable => "BufferUnavailable",
            Self::Invalid(error) => error.code(),
        }
    }
}

const DOT_BYTES: usize = 4 + 8;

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

/// How long the body of a change with these parts is.
pub(crate) fn edits_len<'a>(
    inserted: impl Iterator<Item = (InsertionRun, Option<&'a str>)>,
    removed: &DotRuns,
) -> usize {
    let run = |(span, text): (InsertionRun, Option<&str>)| {
        let anchor = if span.anchor == Anchor::Origin {
            0
        } else {
            DOT_BYTES
        };
        MIN_CHANGE_RUN_BYTES + anchor + text.map_or(0, str::len)
    };
    COUNTS_BYTES + inserted.map(run).sum::<usize>() + RUN_BYTES * removed.run_count()
}

/// How long a text frame can be for the elements that it names.
#[derive(Clone, Copy)]
struct Bound {
    framing: usize,
    element: usize,
}

// Every body has two row counts.
const COUNTS_BYTES: usize = 4 + 4;
const FRAMING_BYTES: usize = ENVELOPE_BYTES + 16 + COUNTS_BYTES;

// A change and a snapshot are edits alike.
const EDITS: Bound = Bound {
    framing: FRAMING_BYTES,
    element: MAX_CHANGE_RUN_BYTES,
};

// Each retained element accounts for at most one station and one removed run.
const CLAIM: Bound = Bound {
    framing: FRAMING_BYTES,
    element: HELD_BYTES + RUN_BYTES,
};

/// The length of the longest frame of a text with this many elements.
pub(crate) const fn max_text_bytes(elements: usize) -> usize {
    const { assert!(CLAIM.element <= EDITS.element && CLAIM.framing == EDITS.framing) };
    EDITS.max_bytes(elements)
}

/// The length of the longest claim about a text with this many elements.
pub(crate) const fn max_claim_bytes(elements: usize) -> usize {
    CLAIM.max_bytes(elements)
}

impl Bound {
    const fn of(kind: Kind) -> Option<Self> {
        match kind {
            Kind::Change | Kind::Snapshot => Some(EDITS),
            Kind::Claim => Some(CLAIM),
            Kind::AbridgedClaim | Kind::Checkpoint => None,
        }
    }

    const fn max_bytes(self, elements: usize) -> usize {
        self.framing + self.element * elements
    }

    /// The fewest elements that explain a frame of this length.
    const fn elements(self, len: usize) -> usize {
        len.saturating_sub(self.framing).div_ceil(self.element)
    }
}

const fn text(kind: Kind) -> Tag {
    let family = Family::Text;
    Tag { family, kind }
}

// The state bounds what follows.
fn write_exact(
    kind: Kind,
    document: DocumentId,
    total_bytes: usize,
) -> Result<FrameWriter, FrameError> {
    let writer = FrameWriter::with_capacity(total_bytes, usize::MAX)?;
    text(kind).write(writer, &document.0.to_be_bytes())
}

/// Exact body byte length of a streamed [`Snapshot::history_runs`] encoding.
pub(crate) fn snapshot_history_len(runs: &[HistoryRun]) -> Result<usize, FrameError> {
    let mut len = COUNTS_BYTES;
    for run in runs {
        let anchor = if run.span.anchor.dot().is_some() {
            DOT_BYTES
        } else {
            0
        };
        let extra = run.text_bytes.map_or(0, |bytes| bytes as usize);
        let run_len = MIN_CHANGE_RUN_BYTES
            .checked_add(anchor)
            .and_then(|n| n.checked_add(extra))
            .ok_or(FrameError::InvalidFormat)?;
        len = len.checked_add(run_len).ok_or(FrameError::InvalidFormat)?;
    }
    Ok(len)
}

fn snapshot_frame_len(runs: &[HistoryRun]) -> Result<usize, FrameError> {
    let body = snapshot_history_len(runs)?;
    (ENVELOPE_BYTES + size_of::<u128>())
        .checked_add(body)
        .ok_or(FrameError::InvalidFormat)
}

fn change_frame_len(edits: &Change) -> Result<usize, FrameError> {
    let body = edits_len(edits.runs(), edits.removed());
    (FRAMING_BYTES - COUNTS_BYTES)
        .checked_add(body)
        .ok_or(FrameError::InvalidFormat)
}

/// Refuses a length that no frame of its text kind has. Others have no such bound here.
pub(crate) fn check_length(tag: Tag, len: usize) -> Result<(), FrameError> {
    let bound = Bound::of(tag.kind).filter(|_| tag.family == Family::Text);
    if bound.is_some_and(|bound| len > bound.max_bytes(TextLimits::MAX.max_retained())) {
        return Err(FrameError::InvalidFormat);
    }
    Ok(())
}

// Establishes the frame's kind, length and integrity before its body is read.
fn open(
    bytes: &[u8],
    kind: Kind,
    limits: TextLimits,
) -> Result<(DocumentId, FrameReader<'_>), FrameError> {
    let wanted = text(kind);
    let most = TextLimits::MAX.max_retained();
    let max_bytes = Bound::of(kind).map_or(usize::MAX, |bound| bound.max_bytes(most));
    let mut frame = envelope::open(bytes, wanted, max_bytes, |tag| {
        check_length(tag, bytes.len())?;
        // Another kind is unexpected, whatever the receiver's limit.
        if let Some(bound) = Bound::of(kind).filter(|_| tag == wanted) {
            limits.check(bound.elements(bytes.len()))?;
        }
        Ok(())
    })?;
    let document = DocumentId(frame.u128()?);
    Ok((document, frame))
}

impl Snapshot {
    /// Encodes every edit since the empty text, as a [`Change`] would.
    /// The frame carries no writer assignment or durable replay journal.
    ///
    /// # Errors
    ///
    /// Fails if the output cannot be reserved or represented in the format.
    pub fn to_bytes(&self) -> Result<Vec<u8>, FrameError> {
        let runs = self.history_runs();
        let mut frame = write_exact(Kind::Snapshot, self.document(), snapshot_frame_len(&runs)?)?;
        frame.snapshot_history(self, &runs)?;
        frame.with_checksum()
    }

    /// Decodes one complete canonical snapshot under the retained-locus cap.
    /// Authenticate its sender and history separately. The checksum only
    /// detects accidental corruption.
    ///
    /// # Errors
    ///
    /// Rejects over-budget, malformed, noncanonical and trailing data, checksum
    /// failures, and edits that are no complete history.
    pub fn from_bytes(bytes: &[u8], limits: TextLimits) -> Result<Self, FrameError> {
        let (document, frame) = open(bytes, Kind::Snapshot, limits)?;
        Self::from_body(document, frame, limits)
    }

    /// Reads all that remains as the body of a snapshot.
    pub(crate) fn from_body(
        document: DocumentId,
        body: FrameReader<'_>,
        limits: TextLimits,
    ) -> Result<Self, FrameError> {
        let scanned = body.scan_edits(limits, false)?;
        Self::from_scanned(document, scanned)
    }

    /// Rebuilds a snapshot from a body that [`FrameReader::scan_edits`] already validated.
    pub(crate) fn from_scanned(
        document: DocumentId,
        scanned: ScannedEdits<'_>,
    ) -> Result<Self, FrameError> {
        let (inserted, text, removed) = scanned.decode()?;
        Self::from_history(document, &inserted, &text, &removed)
    }
}

impl Change {
    /// Encodes the inserted runs and the removals.
    ///
    /// # Errors
    ///
    /// Fails if the output cannot be reserved or represented in the format.
    pub fn to_bytes(&self) -> Result<Vec<u8>, FrameError> {
        let mut frame = write_exact(Kind::Change, self.document(), change_frame_len(self)?)?;
        frame.edits(self)?;
        frame.with_checksum()
    }

    /// Decodes one complete canonical change under the retained-locus cap, or a
    /// snapshot as the change that it is.
    ///
    /// Structure is checked here. [`Text::receive`](crate::Text::receive) checks
    /// it against held history. Authenticate the sender separately.
    ///
    /// # Errors
    ///
    /// Rejects over-budget, malformed, noncanonical and trailing data, and
    /// checksum failures.
    pub fn from_bytes(bytes: &[u8], limits: TextLimits) -> Result<Self, FrameError> {
        let (document, frame) = open(bytes, change_kind(bytes), limits)?;
        Self::from_body(document, frame, limits)
    }

    /// Reads all that remains as the body of a change.
    pub(crate) fn from_body(
        document: DocumentId,
        body: FrameReader<'_>,
        limits: TextLimits,
    ) -> Result<Self, FrameError> {
        let (inserted, text, removed) = body.edits(limits, true)?;
        Self::try_new(document, inserted, text, removed).ok_or(FrameError::InvalidFormat)
    }
}

impl Claim {
    /// Encodes the held station prefixes and removed runs.
    ///
    /// # Errors
    ///
    /// Fails if the output cannot be reserved or represented in the format.
    pub fn to_bytes(&self) -> Result<Vec<u8>, FrameError> {
        let held_bytes = HELD_BYTES
            .checked_mul(self.held().len())
            .ok_or(FrameError::InvalidFormat)?;
        let removed_bytes = RUN_BYTES
            .checked_mul(self.removed().run_count())
            .ok_or(FrameError::InvalidFormat)?;
        let total = FRAMING_BYTES
            .checked_add(held_bytes)
            .and_then(|n| n.checked_add(removed_bytes))
            .ok_or(FrameError::InvalidFormat)?;
        let mut frame = write_exact(Kind::Claim, self.document(), total)?;
        frame.length(self.held().len())?;
        for &(station, end) in self.held() {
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
    pub fn from_bytes(bytes: &[u8], limits: TextLimits) -> Result<Self, FrameError> {
        let (document, mut frame) = open(bytes, Kind::Claim, limits)?;
        let held_count = frame.scan_claim(limits)?;
        let mut held = Vec::new();
        held.try_reserve_exact(held_count)
            .map_err(|_| FrameError::BufferUnavailable)?;
        let _ = frame.length()?;
        for _ in 0..held_count {
            let last = frame.dot()?;
            held.push((last.station(), last.counter()));
        }
        // Removed dots repeat elements that the prefixes already charged.
        let removed = frame.runs(&mut Budget::new(limits))?;
        frame.finish()?;
        Self::try_new(document, held, removed).ok_or(FrameError::InvalidFormat)
    }
}

/// Retained elements that a frame has named, held to the cap.
///
/// Complete histories number their dots and ticks from one, so no element can
/// carry a counter or tick above the cap.
struct Budget {
    limits: TextLimits,
    used: u64,
}

impl Budget {
    const fn new(limits: TextLimits) -> Self {
        Self { limits, used: 0 }
    }

    /// Checks that `count` more elements fit without retaining them.
    fn admit(&self, count: usize) -> Result<(), TextError> {
        self.limits.check(self.used.saturating_add(count as u64))
    }

    fn retain(&mut self, count: u64) -> Result<(), TextError> {
        self.used = self.used.saturating_add(count);
        self.limits.check(self.used)
    }

    /// Checks that `len` positions from `first` fit, returning the last one.
    fn reach(&self, first: u64, len: NonZeroU32) -> Result<u64, TextError> {
        let last = first.saturating_add(u64::from(len.get()) - 1);
        self.limits.check(last)?;
        Ok(last)
    }

    fn charge(&mut self, first: u64, len: NonZeroU32) -> Result<u64, TextError> {
        self.retain(u64::from(len.get()))?;
        self.reach(first, len)
    }
}

/// An output frame that reports failed reservations, and stops before it outgrows its cap.
pub(crate) struct FrameWriter(pub(crate) Vec<u8>, usize);

/// Has no cap, for contents that are bounded themselves.
impl From<Vec<u8>> for FrameWriter {
    fn from(written: Vec<u8>) -> Self {
        Self(written, usize::MAX)
    }
}

impl FrameWriter {
    /// Starts a frame of at most `max_bytes`, pre-reserving `capacity` bytes.
    pub(crate) fn with_capacity(capacity: usize, max_bytes: usize) -> Result<Self, FrameError> {
        if capacity > max_bytes {
            return Err(FrameError::InvalidFormat);
        }
        let mut written = Vec::new();
        written
            .try_reserve_exact(capacity)
            .map_err(|_| FrameError::BufferUnavailable)?;
        Ok(Self(written, max_bytes))
    }

    pub(crate) fn with_checksum(self) -> Result<Vec<u8>, FrameError> {
        let Self(mut bytes, max_bytes) = self;
        if bytes.len().saturating_add(CHECKSUM_BYTES) > max_bytes {
            return Err(FrameError::InvalidFormat);
        }
        let checksum = crc32(&bytes).to_be_bytes();
        bytes
            .try_reserve_exact(checksum.len())
            .map_err(|_| FrameError::BufferUnavailable)?;
        bytes.extend_from_slice(&checksum);
        Ok(bytes)
    }

    pub(crate) fn bytes(&mut self, bytes: &[u8]) -> Result<(), FrameError> {
        // Nothing beyond the cap is ever reserved, so only growth has to look at it.
        if bytes.len() > self.0.capacity() - self.0.len() {
            return self.grow(bytes);
        }
        self.0.extend_from_slice(bytes);
        Ok(())
    }

    #[cold]
    fn grow(&mut self, bytes: &[u8]) -> Result<(), FrameError> {
        let Self(written, max_bytes) = self;
        let len = written.len().saturating_add(bytes.len());
        if len > *max_bytes {
            return Err(FrameError::InvalidFormat);
        }
        let capacity = written.capacity().saturating_mul(2).clamp(len, *max_bytes);
        written
            .try_reserve_exact(capacity - written.len())
            .map_err(|_| FrameError::BufferUnavailable)?;
        written.extend_from_slice(bytes);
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

    /// The body of a change, and of the snapshot whose whole history it is.
    pub(crate) fn edits(&mut self, edits: &Change) -> Result<(), FrameError> {
        self.length(edits.inserted().len())?;
        for run in edits.inserted() {
            self.change_run(run, edits.run_text(run))?;
        }
        self.runs(edits.removed())
    }

    /// Streams a snapshot's canonical history directly from `snapshot.characters()`
    /// without materializing a flat `Change::text` `String`.
    pub(crate) fn snapshot_history(
        &mut self,
        snapshot: &Snapshot,
        runs: &[HistoryRun],
    ) -> Result<(), FrameError> {
        self.length(runs.len())?;
        let characters = snapshot.characters();
        let mut utf8 = [0u8; 4];
        for run in runs {
            self.run_header(run.span)?;
            match run.text_bytes {
                None => {
                    self.bytes(&[CONTENT_REMOVED])?;
                    self.u32(run.span.len.get())?;
                }
                Some(byte_len) => {
                    self.bytes(&[CONTENT_TEXT])?;
                    self.u32(byte_len)?;
                    let mut written = 0u32;
                    for (_, &ch) in characters.range(run.span.first..=run.span.last()) {
                        let encoded = ch.encode_utf8(&mut utf8);
                        self.bytes(encoded.as_bytes())?;
                        written += encoded.len() as u32;
                    }
                    debug_assert_eq!(written, byte_len);
                }
            }
        }
        self.length(0)
    }

    pub(crate) fn dot(&mut self, dot: Dot) -> Result<(), FrameError> {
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

    fn run_header(&mut self, span: InsertionRun) -> Result<(), FrameError> {
        self.dot(span.first)?;
        self.u64(span.first_tick)?;
        let (tag, anchor) = match span.anchor {
            Anchor::Origin => (ANCHOR_ORIGIN, None),
            Anchor::After(dot) => (ANCHOR_AFTER, Some(dot)),
            Anchor::Before(dot) => (ANCHOR_BEFORE, Some(dot)),
        };
        self.bytes(&[tag])?;
        if let Some(dot) = anchor {
            self.u32(dot.station)?;
            self.u64(dot.counter)?;
        }
        Ok(())
    }

    fn change_run(&mut self, run: &ChangeRun, text: Option<&str>) -> Result<(), FrameError> {
        self.run_header(run.span)?;
        match text {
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
    const TABLES: [[u32; 256]; 8] = crc_tables(0xedb8_8320);
    crc(&TABLES, bytes)
}

/// CRC-32C, for bytes that hold a CRC-32 of their first part. The same polynomial
/// over both would lose half of what that checksum says.
pub(crate) fn crc32c(bytes: &[u8]) -> u32 {
    crc32c_chained(&[], bytes)
}

/// CRC-32C over `prefix` followed by `bytes`, without concatenating them.
pub(crate) fn crc32c_chained(prefix: &[u8], bytes: &[u8]) -> u32 {
    const TABLES: [[u32; 256]; 8] = crc_tables(0x82f6_3b78);
    let state = crc_update(&TABLES, u32::MAX, prefix);
    !crc_update(&TABLES, state, bytes)
}

// Slice-by-8 reflected CRC tables generated at compile time.
const fn crc_tables(reflected_polynomial: u32) -> [[u32; 256]; 8] {
    let mut tables = [[0u32; 256]; 8];
    let mut index = 0;
    while index < 256 {
        let mut remainder = index as u32;
        let mut bits = 0;
        while bits < 8 {
            let polynomial = if remainder & 1 == 0 {
                0
            } else {
                reflected_polynomial
            };
            remainder = (remainder >> 1) ^ polynomial;
            bits += 1;
        }
        tables[0][index] = remainder;
        index += 1;
    }
    let mut slice = 1;
    while slice < 8 {
        let mut index = 0;
        while index < 256 {
            let prev = tables[slice - 1][index];
            tables[slice][index] = (prev >> 8) ^ tables[0][(prev & 0xff) as usize];
            index += 1;
        }
        slice += 1;
    }
    tables
}

fn crc(tables: &[[u32; 256]; 8], bytes: &[u8]) -> u32 {
    !crc_update(tables, u32::MAX, bytes)
}

fn crc_update(tables: &[[u32; 256]; 8], mut remainder: u32, bytes: &[u8]) -> u32 {
    let (chunks, tail) = bytes.as_chunks::<8>();
    for &[b0, b1, b2, b3, b4, b5, b6, b7] in chunks {
        let lo = remainder ^ u32::from_le_bytes([b0, b1, b2, b3]);
        remainder = tables[7][(lo & 0xff) as usize]
            ^ tables[6][((lo >> 8) & 0xff) as usize]
            ^ tables[5][((lo >> 16) & 0xff) as usize]
            ^ tables[4][(lo >> 24) as usize]
            ^ tables[3][usize::from(b4)]
            ^ tables[2][usize::from(b5)]
            ^ tables[1][usize::from(b6)]
            ^ tables[0][usize::from(b7)];
    }
    for &byte in tail {
        remainder = (remainder >> 8) ^ tables[0][usize::from(remainder as u8 ^ byte)];
    }
    remainder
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

    pub(crate) fn u128(&mut self) -> Result<u128, FrameError> {
        Ok(u128::from_be_bytes(*self.fixed()?))
    }

    pub(crate) fn scope(&mut self) -> Result<Scope, FrameError> {
        Ok(Scope {
            object: self.u128()?,
            domain: self.u128()?,
            generation: self.u64()?,
        })
    }

    pub(crate) fn length(&mut self) -> Result<usize, FrameError> {
        usize::try_from(self.u32()?).map_err(|_| FrameError::InvalidFormat)
    }

    pub(crate) fn field(&mut self) -> Result<&'a [u8], FrameError> {
        let len = self.length()?;
        self.bytes(len)
    }

    /// Validates a claim body without allocating, returning the number of held station rows.
    fn scan_claim(&self, limits: TextLimits) -> Result<usize, FrameError> {
        let mut scan = FrameReader(self.0);
        let mut budget = Budget::new(limits);
        let held_count = scan.rows(HELD_BYTES, &budget)?;
        let held_slice = &scan.0[..held_count * HELD_BYTES];
        let mut prev_station: Option<u32> = None;
        for _ in 0..held_count {
            let last = scan.dot()?;
            budget.retain(last.counter())?;
            if prev_station.is_some_and(|station| station >= last.station()) {
                return Err(FrameError::InvalidFormat);
            }
            prev_station = Some(last.station());
        }
        let mut covered = true;
        scan.scan_runs(&mut Budget::new(limits), |run| {
            covered &= run.last().counter() <= held_end_in_slice(held_slice, run.station());
        })?;
        scan.finish()?;
        if !covered {
            return Err(FrameError::InvalidFormat);
        }
        Ok(held_count)
    }
}

/// Witness that a frame's edits body passed [`FrameReader::scan_edits`] under `limits`.
pub(crate) struct ScannedEdits<'a> {
    reader: FrameReader<'a>,
    limits: TextLimits,
    inserted_count: usize,
    text_bytes: usize,
}

impl ScannedEdits<'_> {
    fn decode(self) -> Result<(Vec<ChangeRun>, String, DotRuns), FrameError> {
        let mut reader = self.reader;
        let mut inserted = Vec::new();
        inserted
            .try_reserve_exact(self.inserted_count)
            .map_err(|_| FrameError::BufferUnavailable)?;
        let mut text = String::new();
        text.try_reserve_exact(self.text_bytes)
            .map_err(|_| FrameError::BufferUnavailable)?;
        let mut budget = Budget::new(self.limits);
        let _ = reader.length()?;
        for _ in 0..self.inserted_count {
            inserted.push(reader.change_run(&mut budget, &mut text)?);
        }
        let removed = reader.runs(&mut budget)?;
        reader.finish()?;
        Ok((inserted, text, removed))
    }
}

impl<'a> FrameReader<'a> {
    /// Validates an edits body before reserving output buffers, returning a
    /// witness carrying the exact slice, limits, and reserved sizes.
    /// Structural, budget, finish, and overlap checks allocate nothing;
    /// per-station succession and anchor checks stay on the stack up to 128
    /// distinct stations and otherwise use one sorted `Vec<(InsertionRun, bool)>`
    /// after Pass 1 succeeds.
    pub(crate) fn scan_edits(
        self,
        limits: TextLimits,
        check_assignable: bool,
    ) -> Result<ScannedEdits<'a>, FrameError> {
        let mut scan = FrameReader(self.0);
        // A body inside a checkpoint had no frame of its own to be measured.
        let frame = FRAMING_BYTES - COUNTS_BYTES + scan.0.len();
        limits.check(EDITS.elements(frame))?;
        let mut budget = Budget::new(limits);
        let inserted_count = scan.rows(MIN_CHANGE_RUN_BYTES, &budget)?;
        let inserted_start = scan.0;
        let mut text_bytes = 0usize;
        let mut prev_pos: Option<(u64, u32)> = None;
        let mut stations = StationTable::new();
        let mut canonical_ok = true;
        let mut assignable_ok = true;
        for _ in 0..inserted_count {
            let (span, slice) = scan.read_change_run(&mut budget)?;
            let visible = slice.is_some();
            if let Some(slice) = slice {
                u32::try_from(text_bytes).map_err(|_| FrameError::InvalidFormat)?;
                u32::try_from(slice.len())
                    .ok()
                    .and_then(NonZeroU32::new)
                    .ok_or(FrameError::InvalidFormat)?;
                text_bytes = text_bytes
                    .checked_add(slice.len())
                    .ok_or(FrameError::InvalidFormat)?;
            }
            let pos = Some((span.first_tick, span.first.station()));
            if prev_pos >= pos {
                canonical_ok = false;
            }
            prev_pos = pos;
            if check_assignable && (!span.is_assignable() || !stations.check_anchor(span)) {
                assignable_ok = false;
            }
            if !stations.record_run(span, visible, check_assignable) {
                canonical_ok = false;
            }
        }
        let removed_slice = scan.scan_runs(&mut budget, |_| {})?;
        scan.finish()?;
        if !canonical_ok || (check_assignable && !assignable_ok) {
            return Err(FrameError::InvalidFormat);
        }
        if !removed_slice.is_empty() && inserted_count > 0 {
            let mut rescan = FrameReader(inserted_start);
            let mut rescan_budget = Budget::new(limits);
            for _ in 0..inserted_count {
                let (span, _) = rescan.read_change_run(&mut rescan_budget)?;
                if run_intersects_slice(removed_slice, span.dots()) {
                    return Err(FrameError::InvalidFormat);
                }
            }
        }
        if stations.overflowed && inserted_count > 1 {
            // Structural, budget, finish, and overlap checks all passed with zero allocations.
            // Beyond 128 distinct stations, validate per-station succession and frame-relative
            // anchors with a single sorted `Vec` (O(N log N) worst-case, 1 allocation, never 2N
            // for external anchor stations) before allocating text or removal trees.
            let mut spans = Vec::new();
            spans
                .try_reserve_exact(inserted_count)
                .map_err(|_| FrameError::BufferUnavailable)?;
            let mut rescan = FrameReader(inserted_start);
            let mut rescan_budget = Budget::new(limits);
            for _ in 0..inserted_count {
                let (span, slice) = rescan.read_change_run(&mut rescan_budget)?;
                spans.push((span, slice.is_some()));
            }
            spans.sort_unstable_by_key(|&(span, _)| span.first);
            let canonical = spans.windows(2).all(|pair| {
                let (prev, prev_visible) = pair[0];
                let (next, next_visible) = pair[1];
                prev.first.station() != next.first.station()
                    || run_precedes(prev, prev_visible, next, next_visible)
            });
            if !canonical {
                return Err(FrameError::InvalidFormat);
            }
            if check_assignable {
                let consistent = spans.iter().all(|&(span, _)| {
                    let floor = span
                        .anchor
                        .dot()
                        .and_then(|anchor| Dot::try_from(anchor).ok())
                        .and_then(|dot| {
                            let after = spans.partition_point(|&(s, _)| s.first <= dot);
                            spans[after.checked_sub(1)?].0.least_tick(dot)
                        });
                    floor.is_none_or(|floor| floor < span.first_tick)
                });
                if !consistent {
                    return Err(FrameError::InvalidFormat);
                }
            }
        }
        Ok(ScannedEdits {
            reader: self,
            limits,
            inserted_count,
            text_bytes,
        })
    }

    /// Reads all that remains as the edits that [`FrameWriter::edits`] wrote.
    /// Their arrangement and what they build on are left to check.
    fn edits(
        self,
        limits: TextLimits,
        check_assignable: bool,
    ) -> Result<(Vec<ChangeRun>, String, DotRuns), FrameError> {
        self.scan_edits(limits, check_assignable)?.decode()
    }

    pub(crate) fn finish(&self) -> Result<(), FrameError> {
        if self.0.is_empty() {
            Ok(())
        } else {
            Err(FrameError::InvalidFormat)
        }
    }

    pub(crate) fn dot(&mut self) -> Result<Dot, FrameError> {
        let station = self.u32()?;
        Dot::from_parts(station, self.u64()?).map_err(|_| FrameError::InvalidFormat)
    }

    /// A row count that the remaining input could actually hold.
    pub(crate) fn count(&mut self, min_width: usize) -> Result<usize, FrameError> {
        let count = self.length()?;
        if count > self.0.len() / min_width {
            return Err(FrameError::InvalidFormat);
        }
        Ok(count)
    }

    // Each row holds at least one element, so both the bytes and the budget
    // bound the count before any row is read.
    fn rows(&mut self, min_width: usize, budget: &Budget) -> Result<usize, FrameError> {
        let count = self.count(min_width)?;
        budget.admit(count)?;
        Ok(count)
    }

    fn scan_runs(
        &mut self,
        budget: &mut Budget,
        mut inspect: impl FnMut(Run),
    ) -> Result<&'a [u8], FrameError> {
        let count = self.rows(RUN_BYTES, budget)?;
        let slice = &self.0[..count * RUN_BYTES];
        let mut prev_last: Option<Dot> = None;
        for _ in 0..count {
            let first = self.dot()?;
            let len = NonZeroU32::new(self.u32()?).ok_or(FrameError::InvalidFormat)?;
            let last = budget.charge(first.counter(), len)?;
            let last = Dot::from_parts(first.station(), last).ok();
            let run = last
                .and_then(|last| Run::new(first, last))
                .ok_or(FrameError::InvalidFormat)?;
            if !run_follows(prev_last, run) {
                return Err(FrameError::InvalidFormat);
            }
            prev_last = Some(run.last());
            inspect(run);
        }
        Ok(slice)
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

    fn read_change_run(
        &mut self,
        budget: &mut Budget,
    ) -> Result<(InsertionRun, Option<&'a str>), FrameError> {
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
        Ok((
            InsertionRun {
                first,
                anchor,
                len,
                first_tick,
            },
            text,
        ))
    }

    fn change_run(
        &mut self,
        budget: &mut Budget,
        buffer: &mut String,
    ) -> Result<ChangeRun, FrameError> {
        let (span, text) = self.read_change_run(budget)?;
        let text = match text {
            None => None,
            Some(slice) => {
                let start = u32::try_from(buffer.len()).map_err(|_| FrameError::InvalidFormat)?;
                let byte_len = u32::try_from(slice.len())
                    .ok()
                    .and_then(NonZeroU32::new)
                    .ok_or(FrameError::InvalidFormat)?;
                buffer.push_str(slice);
                Some((start, byte_len))
            }
        };
        Ok(ChangeRun { span, text })
    }
}

const PREFLIGHT_STATIONS: usize = 128;

#[derive(Clone, Copy)]
struct StationState {
    station: u32,
    last: Option<(InsertionRun, bool)>,
    // Largest anchor counter referenced on this station before its first run arrived.
    max_pending_anchor: u64,
    // Set when an earlier run anchored past this station's then-latest counter; any later
    // contiguous run of this station would start at or below that anchor with tick >= dependent.
    forbid_more_runs: bool,
}

/// Bounded stack-resident per-station tracker for zero-alloc preflight validation.
/// Uses strictly zero heap allocations; if more than `PREFLIGHT_STATIONS` distinct
/// stations appear, `overflowed` signals `scan_edits` to run a single-allocation
/// sorted-`Vec` verification only after all zero-alloc structural and budget checks pass.
struct StationTable {
    entries: [StationState; PREFLIGHT_STATIONS],
    len: usize,
    overflowed: bool,
}

impl StationTable {
    const EMPTY: StationState = StationState {
        station: 0,
        last: None,
        max_pending_anchor: 0,
        forbid_more_runs: false,
    };

    const fn new() -> Self {
        Self {
            entries: [Self::EMPTY; PREFLIGHT_STATIONS],
            len: 0,
            overflowed: false,
        }
    }

    fn slot(&mut self, station: u32) -> Option<&mut StationState> {
        if self.overflowed {
            return None;
        }
        match self.entries[..self.len].binary_search_by_key(&station, |e| e.station) {
            Ok(idx) => Some(&mut self.entries[idx]),
            Err(idx) => {
                if self.len == PREFLIGHT_STATIONS {
                    self.overflowed = true;
                    return None;
                }
                self.entries.copy_within(idx..self.len, idx + 1);
                self.entries[idx] = StationState {
                    station,
                    ..Self::EMPTY
                };
                self.len += 1;
                Some(&mut self.entries[idx])
            }
        }
    }

    /// Checks frame-relative anchor tick bounds against already-seen runs and records
    /// constraints on future runs of the anchor's station.
    fn check_anchor(&mut self, span: InsertionRun) -> bool {
        let Some(anchor) = span.anchor.dot() else {
            return true;
        };
        let Ok(dot) = Dot::try_from(anchor) else {
            return true;
        };
        let Some(entry) = self.slot(dot.station()) else {
            return true;
        };
        match entry.last {
            None => {
                entry.max_pending_anchor = entry.max_pending_anchor.max(dot.counter());
                true
            }
            Some((last, _)) => {
                if let Some(floor) = last.least_tick(dot) {
                    if floor >= span.first_tick {
                        return false;
                    }
                    if dot.counter() > last.last().counter() {
                        entry.forbid_more_runs = true;
                    }
                }
                true
            }
        }
    }

    /// Validates per-station canonical succession and (for changes) pending anchor constraints.
    fn record_run(&mut self, span: InsertionRun, visible: bool, check_assignable: bool) -> bool {
        let Some(entry) = self.slot(span.first.station()) else {
            return true;
        };
        let mut ok = true;
        if let Some((prev, prev_visible)) = entry.last {
            if !run_precedes(prev, prev_visible, span, visible) {
                ok = false;
            }
            if check_assignable && entry.forbid_more_runs {
                ok = false;
            }
        } else if check_assignable && span.first.counter() <= entry.max_pending_anchor {
            ok = false;
        }
        entry.last = Some((span, visible));
        ok
    }
}

fn run_precedes(
    prev: InsertionRun,
    prev_visible: bool,
    next: InsertionRun,
    next_visible: bool,
) -> bool {
    let continues = next.anchor == Anchor::After(prev.last().into())
        && next.first_tick == prev.last_tick() + 1
        && next_visible == prev_visible;
    next.first.counter() == prev.last().counter() + 1
        && next.first_tick > prev.last_tick()
        && !continues
}

fn run_follows(last: Option<Dot>, run: Run) -> bool {
    last.is_none_or(|last| {
        if last.station() == run.station() {
            last.counter() < run.first().counter() - 1
        } else {
            last.station() < run.station()
        }
    })
}

fn run_intersects_slice(removed_bytes: &[u8], target: Run) -> bool {
    let (rows, _) = removed_bytes.as_chunks::<RUN_BYTES>();
    let target_station = target.station();
    let target_first = target.first().counter();
    let target_last = target.last().counter();
    let index = rows.partition_point(|row| {
        let station = u32::from_be_bytes([row[0], row[1], row[2], row[3]]);
        let first = u64::from_be_bytes([
            row[4], row[5], row[6], row[7], row[8], row[9], row[10], row[11],
        ]);
        let len = u32::from_be_bytes([row[12], row[13], row[14], row[15]]);
        let last = first + u64::from(len) - 1;
        (station, last) < (target_station, target_first)
    });
    rows.get(index).is_some_and(|row| {
        let station = u32::from_be_bytes([row[0], row[1], row[2], row[3]]);
        let first = u64::from_be_bytes([
            row[4], row[5], row[6], row[7], row[8], row[9], row[10], row[11],
        ]);
        station == target_station && first <= target_last
    })
}

fn held_end_in_slice(held_bytes: &[u8], station: u32) -> u64 {
    let (rows, _) = held_bytes.as_chunks::<HELD_BYTES>();
    rows.binary_search_by_key(&station, |row| {
        u32::from_be_bytes([row[0], row[1], row[2], row[3]])
    })
    .map_or(0, |index| {
        let row = rows[index];
        u64::from_be_bytes([
            row[4], row[5], row[6], row[7], row[8], row[9], row[10], row[11],
        ])
    })
}

#[cfg(test)]
mod tests {
    use alloc::format;
    use alloc::string::String;

    use minerva::metis::Dot;

    use super::{FrameError, crc32, crc32c, crc32c_chained};
    use crate::envelope::{Family, Kind};
    use crate::text::{DocumentId, TextError};

    #[test]
    fn a_code_is_the_name_of_the_variant() {
        let (family, kind) = (Family::Text, Kind::Claim);
        let dot = Dot::from_parts(1, 2).unwrap();
        let texts = [
            TextError::InvalidRange {
                start: 2,
                end: 1,
                len: 0,
            },
            TextError::LimitExceeded {
                limit: 1,
                required: 2,
            },
            TextError::InvalidRank { dot },
            TextError::DocumentMismatch {
                expected: DocumentId(1),
                received: DocumentId(2),
            },
            TextError::HistoryGap { station: 1 },
            TextError::Unplaced { dot },
            TextError::Conflict { dot },
            TextError::Premature { dot },
            TextError::WriterBehind {
                station: 1,
                held: 2,
                incoming: 3,
            },
            TextError::SameDocument {
                document: DocumentId(1),
            },
        ];
        let variant = |shown: String| shown.split([' ', '(']).next().map(String::from);
        for error in texts {
            let code = error.code();
            assert_eq!(variant(format!("{error:?}")).as_deref(), Some(code));
            assert_eq!(FrameError::from(error).code(), code);
        }
        for error in [
            FrameError::InvalidFormat,
            FrameError::ChecksumMismatch,
            FrameError::UnknownVersion(2),
            FrameError::UnknownFamily(9),
            FrameError::UnknownKind { family, kind: 9 },
            FrameError::Unexpected { family, kind },
            FrameError::BufferUnavailable,
        ] {
            let shown = variant(format!("{error:?}"));
            assert_eq!(shown.as_deref(), Some(error.code()));
        }
    }

    #[test]
    fn checksums_match_their_check_values() {
        assert_eq!(crc32(b"123456789"), 0xcbf4_3926);
        assert_eq!(crc32c(b"123456789"), 0xe306_9283);
    }

    #[test]
    fn slice_by_8_matches_bytewise_reference() {
        let bytewise = |poly: u32, data: &[u8]| {
            let mut rem = u32::MAX;
            for &b in data {
                rem ^= u32::from(b);
                for _ in 0..8 {
                    rem = (rem >> 1) ^ (poly * (rem & 1));
                }
            }
            !rem
        };
        let mut state = 0x1234_5678_9abc_def0u64;
        let mut buf = alloc::vec![0u8; 4096];
        for b in &mut buf {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1);
            *b = (state >> 56) as u8;
        }
        for len in (0..=128).chain([255, 256, 257, 1023, 1024, 1025, 4096]) {
            assert_eq!(crc32(&buf[..len]), bytewise(0xedb8_8320, &buf[..len]));
            assert_eq!(crc32c(&buf[..len]), bytewise(0x82f6_3b78, &buf[..len]));
        }
        for offset in 1..8 {
            let slice = &buf[offset..offset + 513];
            assert_eq!(crc32(slice), bytewise(0xedb8_8320, slice));
            assert_eq!(crc32c(slice), bytewise(0x82f6_3b78, slice));
        }
        for split in 0..=64 {
            let full = &buf[..64];
            assert_eq!(crc32c_chained(&full[..split], &full[split..]), crc32c(full));
        }
    }
}
