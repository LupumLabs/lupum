//! Canonical bytes: every value has one spelling, and a decoder accepts only that spelling.
//!
//! ```text
//! frame    := "fora" version kind board_id body
//! delta    := horizon span+                                       kind 5
//! snapshot := horizon span* 0 print                               kind 6
//! beacon   := runs live digest(16) count run{count} row*          kind 7
//! span     := station first extent count claim{count}
//! claim    := gap (0 print | record)
//! run      := station first extent
//! row      := station counter held print
//! ```
//!
//! Integers are minimal LEB128 unless their width is fixed. A dot inside a span that no claim
//! names was seen and removed, so a long retired history costs one span. The horizon bounds the
//! stamps of every message spoken for, removed ones included.
//!
//! A read mark names at least one dot, and only messages of its mailbox, which no decoder can check. The
//! next mark may tell the end of what it names, and the end of another mark, told alone, makes read mail
//! unread.
//!
//! A snapshot ends in a zero, where a span would name its station, and the print of every byte
//! before that print. Cut between two spans it would otherwise be sound, and the station that
//! restored it would mint again what the lost span spoke for. The zero makes sure of it: no snapshot
//! starts with another, even where a span has the bytes of a print.
//!
//! A journal holds delta frames of any length, framed again in `src/journal.rs`. Their ceilings are
//! those of admission alone.
//!
//! A row of a beacon reaches from its dot to that of the next row, and the last has no end. Nothing was
//! seen before the first. `held` is twice the number of records that are live in the row, and one more
//! where the beacon lists the runs seen there. Then `print` is of the live records. Otherwise it is of
//! the runs too, and the beacon lists none there. A run that reaches past a row counts as cut at its end.
//!
//! The print of a row starts as the number of runs it covers, which is zero where they are listed. For
//! each run, and then for each live record, it becomes the [`Fingerprint::of`] four little-endian words of
//! eight bytes: itself, the station, the first or only counter, and the run's last counter or the print
//! of the record.

use alloc::collections::BTreeMap;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::iter::Peekable;
use core::mem;

use minerva::kairos::{KAIROS_WIRE_LEN, Kairos};
use minerva::metis::Dot;
use rhapsody::domain::{Change, DotRuns, Fingerprint, Run, Told};
use thiserror::Error;

use crate::beacon::{Beacon, Row};
use crate::delta::{self, Delta, sealed};
use crate::id::{BoardId, MessageId, ThreadId};
use crate::limits::{Limits, NAME_MAX};
use crate::name::{self, Address, Label, NameError, Topic};
use crate::record::{Lent, ReadMark, Record, Reply, Runs, Sealed, Spelled, Subject, Tag};
use crate::unread::Unread;

const MAGIC: [u8; 4] = *b"fora";
/// Stays 1 until fora 1.0. Before that, the version of the crate tells of a new format.
const VERSION: u8 = 1;
const BOARD_ID_LEN: usize = 16;
const HEADER: usize = MAGIC.len() + 2 + BOARD_ID_LEN;

/// 1, 3, and 4 were the delta, snapshot, and beacon kinds of 0.2.0 (without BoardId).
const DELTA: u8 = 5;
const SNAPSHOT: u8 = 6;
const BEACON: u8 = 7;
/// Ends the spans of a snapshot. No station has this number.
const END: u8 = 0;

const WITHHELD: u8 = 0;
const MESSAGE: u8 = 1;
const TAG: u8 = 2;
/// 3 was the read mark of 0.1.0. It could name any write, which the station would then tell as gone.
const READ: u8 = 4;

const VAR16: usize = 3;
const VAR32: usize = 5;
const VAR64: usize = 10;
const SPAN: usize = VAR32 + 3 * VAR64;
/// Bytes a frame spends around one record, at most.
pub(crate) const RECORD_OVERHEAD: usize = HEADER + KAIROS_WIRE_LEN + SPAN + VAR64;
/// Bytes a frame spends around one message body, at most.
pub(crate) const MESSAGE_OVERHEAD: usize =
    RECORD_OVERHEAD + 1 + KAIROS_WIRE_LEN + 3 * NAME_MAX + VAR16 + 1 + 2 * (VAR32 + VAR64) + VAR64;
/// Bytes a beacon spends besides its runs and rows, at most.
pub(crate) const BEACON_OVERHEAD: usize = HEADER + 3 * VAR64 + 16;
/// Bytes in one row of a beacon, at most.
pub(crate) const ROW: usize = VAR32 + 2 * VAR64 + 8;
// So any limits that leave room for a message leave room for a beacon.
const _: () = assert!(BEACON_OVERHEAD + ROW <= MESSAGE_OVERHEAD);
// What `Limits::max_read_runs` says a read mark takes besides its runs.
const _: () = assert!(RECORD_OVERHEAD + 1 + 2 * NAME_MAX + VAR64 <= 256);

/// Bytes that are not a frame this build accepts.
#[derive(Clone, Copy, Debug, Eq, Error, PartialEq)]
#[non_exhaustive]
pub enum DecodeError {
    /// The frame ended early.
    #[error("frame is truncated")]
    Truncated,
    /// The frame does not start with the `fora` magic.
    #[error("not a fora frame")]
    Magic,
    /// The number of the format is not the one this build reads. It is 1 in every fora before 1.0, so it
    /// does not tell their bytes apart.
    #[error("unknown frame version {0}")]
    Version(u8),
    /// The kind is unknown, or not the kind expected here.
    #[error("unexpected frame kind {0}")]
    Kind(u8),
    /// The frame exceeds [`Limits::max_frame_bytes`].
    #[error("frame is {actual} bytes, past {max}")]
    TooLarge {
        /// Offered length.
        actual: usize,
        /// The ceiling.
        max: usize,
    },
    /// The bytes encode a value in a non-canonical form. The message is for human diagnostics; do
    /// not match on its exact string.
    #[error("frame is not canonical: {0}")]
    NotCanonical(&'static str),
    /// A name is outside the grammar.
    #[error(transparent)]
    Name(#[from] NameError),
    /// A stamp is malformed.
    #[error("stamp is malformed")]
    Stamp,
    /// A snapshot is truncated or failed its trailing integrity fingerprint check.
    #[error("snapshot is damaged")]
    DamagedSnapshot,
    /// The [`Journal`](crate::Journal) entry beginning at this byte offset failed header or
    /// checksum validation.
    #[error("journal is damaged at byte {0}")]
    DamagedJournal(usize),
    /// The frame, snapshot, or journal entry belongs to another board.
    #[error("frame belongs to board {actual}, expected {expected}")]
    WrongBoard {
        /// The board identifier expected by the decoder.
        expected: BoardId,
        /// The board identifier encoded in the bytes.
        actual: BoardId,
    },
}

impl DecodeError {
    /// Whether the bytes break the format as this build knows it, so that no [`Limits`] would help. Bytes
    /// of another kind than was asked for count. An unknown format number does not.
    ///
    /// Set a file aside only when this holds. Otherwise it may be the only copy of sound state:
    /// [`Version`](Self::Version) asks for the build that wrote it, [`TooLarge`](Self::TooLarge)
    /// for higher limits, and [`WrongBoard`](Self::WrongBoard) for another board. Both version and
    /// size are found before damage is looked for, while snapshot fingerprints are verified before
    /// `WrongBoard`, so `false` does not promise that a non-snapshot frame is whole.
    ///
    /// Before 1.0 the format can change while its number stays 1, so a sound file of another 0.x version
    /// can look damaged. After a change of version, keep every file that is refused.
    #[must_use]
    pub const fn is_damage(&self) -> bool {
        match self {
            Self::Version(_) | Self::TooLarge { .. } | Self::WrongBoard { .. } => false,
            Self::Truncated
            | Self::Magic
            | Self::Kind(_)
            | Self::NotCanonical(_)
            | Self::Name(_)
            | Self::Stamp
            | Self::DamagedSnapshot
            | Self::DamagedJournal(_) => true,
        }
    }
}

/// A decoded peer frame.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum Frame {
    /// Claims to absorb.
    Delta(Delta),
    /// A peer's summary, to answer with [`Saved::owed`](crate::Saved::owed).
    Beacon(Beacon),
}

impl Frame {
    /// Reads the [`BoardId`] from a peer frame header without decoding the frame body, so a
    /// multi-board host can dispatch `bytes` to the matching [`Station`](crate::Station).
    ///
    /// # Errors
    ///
    /// Returns [`DecodeError`] if the header is truncated, lacks the `fora` magic, carries an
    /// unknown version, or is not a delta or beacon frame.
    pub fn board_id(bytes: &[u8]) -> Result<BoardId, DecodeError> {
        let mut reader = Reader(bytes);
        match reader.header()? {
            DELTA | BEACON => reader.board_id(),
            kind => Err(DecodeError::Kind(kind)),
        }
    }

    /// Decodes a single peer frame (`Delta` or `Beacon`) for `board_id`. CPU and memory are bounded
    /// by `bytes` and `limits`.
    ///
    /// Message bodies exceeding [`Limits::max_payload_bytes`] still decode here;
    /// [`Station::absorb`](crate::Station::absorb) enforces payload ceilings so [`Delta::atoms`]
    /// can salvage other records in the same frame.
    ///
    /// # Errors
    ///
    /// Returns [`DecodeError`] unless `bytes` is exactly one canonical delta or beacon frame for
    /// `board_id` within [`Limits::max_frame_bytes`].
    pub fn decode(board_id: BoardId, bytes: &[u8], limits: &Limits) -> Result<Self, DecodeError> {
        if bytes.len() > limits.max_frame_bytes {
            return Err(DecodeError::TooLarge {
                actual: bytes.len(),
                max: limits.max_frame_bytes,
            });
        }
        let mut reader = Reader(bytes);
        let kind = reader.header()?;
        match kind {
            DELTA => {
                reader.expect_board(board_id)?;
                // Zero-allocation preflight validates every byte and canonical invariant before
                // allocating any `BTreeMap`, `Arc<Sealed>`, or `Box<[u8]>`.
                let mut probe = Reader(reader.0);
                let (_, spans) = probe.visit_delta(|_| {})?;
                if spans == 0 {
                    return Err(DecodeError::NotCanonical("empty delta"));
                }
                let (change, horizon) = reader.nonempty_delta(Sealed::kept)?;
                Ok(Self::Delta(Delta {
                    board_id,
                    change,
                    horizon,
                }))
            }
            BEACON => {
                reader.expect_board(board_id)?;
                reader.beacon(board_id).map(Self::Beacon)
            }
            kind => Err(DecodeError::Kind(kind)),
        }
    }
}

fn header(kind: u8, board_id: BoardId) -> Vec<u8> {
    let mut out = Vec::with_capacity(HEADER);
    out.extend(MAGIC);
    out.extend([VERSION, kind]);
    out.extend(board_id.as_bytes());
    out
}

/// All that a store has `seen`, and what of it is `live` in ascending order, in one buffer that is
/// allocated once. `live` is asked twice, since a span says how many records it holds ahead of the first.
pub(crate) fn encode_snapshot<'a, L: Iterator<Item = (Dot, &'a Arc<Sealed>)>>(
    board_id: BoardId,
    seen: &DotRuns,
    live: impl Fn() -> L,
    horizon: Kairos,
) -> Vec<u8> {
    let mut len = HEADER + KAIROS_WIRE_LEN + 1 + 8;
    let mut counts = Vec::with_capacity(seen.run_count());
    let mut records = live().peekable();
    for run in seen.runs() {
        let count = each_within(run, &mut records, |skipped, record| {
            len += var_len(skipped) + record.encoded_len();
        });
        len += run_len(run) + var_len(count);
        counts.push(count);
    }
    debug_assert!(records.next().is_none(), "a live record was never seen");

    let mut out = Vec::with_capacity(len);
    out.extend(MAGIC);
    out.extend([VERSION, SNAPSHOT]);
    out.extend(board_id.as_bytes());
    out.extend(horizon.to_bytes());
    let mut records = live().peekable();
    for (run, count) in seen.runs().zip(counts) {
        put_run(&mut out, run);
        put_var(&mut out, count);
        let _ = each_within(run, &mut records, |skipped, record| {
            put_var(&mut out, skipped);
            put_record(&mut out, record.record());
        });
    }
    out.push(END);
    let print = Fingerprint::of(&out);
    out.extend(print.to_bits().to_be_bytes());
    debug_assert_eq!(out.len(), len, "a length was miscounted");
    out
}

/// Takes the records within `run` off the front, each with how many dots of the run lie between it and
/// the one before. Tells how many there were.
fn each_within<'a>(
    run: Run,
    records: &mut Peekable<impl Iterator<Item = (Dot, &'a Arc<Sealed>)>>,
    mut each: impl FnMut(u64, &Sealed),
) -> u64 {
    let (mut count, mut next) = (0, run.first());
    while let Some((dot, record)) = records.next_if(|(dot, _)| *dot <= run.last()) {
        each(dot.counter() - next.counter(), record);
        count += 1;
        next = succ(dot).unwrap_or(dot);
    }
    count
}

/// What to keep of each record: a board copies it, and a glance leaves its body where it is. The
/// same bytes are refused to both.
type Keep<'a, V> = fn(Spelled<'a>) -> V;

/// What a delta says, and its horizon.
pub(crate) type Said<V> = (Change<V>, Kairos);

/// An event yielded by zero-allocation streaming delta validation.
pub(crate) enum RawEvent<'a> {
    Span(Run),
    Claim(Dot, RawClaim<'a>),
    SpanEnd,
}

/// A validated claim borrowed straight from the wire bytes, with zero heap allocations.
pub(crate) enum RawClaim<'a> {
    Withheld,
    Message {
        stamp: Kairos,
        to: &'a str,
        payload_len: usize,
        bytes: &'a [u8],
    },
    Tag {
        target: Option<Dot>,
        bytes: &'a [u8],
    },
    Read {
        run_count: usize,
        bytes: &'a [u8],
    },
}

/// Validates a snapshot header, fingerprint, trailing sentinel, and board ID, returning its inner
/// delta bytes.
///
/// The integrity fingerprint is checked before `board_id` so a corrupted byte inside the encoded
/// board ID reports `DamagedSnapshot` (`is_damage() == true`), while an intact snapshot of another
/// board reports `WrongBoard` (`is_damage() == false`).
pub(crate) fn snapshot_body(expected: BoardId, bytes: &[u8]) -> Result<&[u8], DecodeError> {
    // The header comes first, since a file of another kind or version is not a damaged one.
    let mut reader = Reader(bytes);
    match reader.header()? {
        SNAPSHOT => {}
        kind => return Err(DecodeError::Kind(kind)),
    }
    let (body, print) = reader.0.split_last_chunk().ok_or(DecodeError::Truncated)?;
    let written = &bytes[..bytes.len() - print.len()];
    if Fingerprint::of(written) != Fingerprint::from_bits(u64::from_be_bytes(*print)) {
        return Err(DecodeError::DamagedSnapshot);
    }
    let Some((&END, body)) = body.split_last() else {
        return Err(DecodeError::Truncated);
    };
    let mut inner = Reader(body);
    inner.expect_board(expected)?;
    Ok(inner.0)
}

/// Decodes an already-verified snapshot body slice returned by [`snapshot_body`].
pub(crate) fn decode_snapshot_spans<'a, V>(
    spans: &'a [u8],
    keep: Keep<'a, V>,
) -> Result<Said<V>, DecodeError> {
    let (change, horizon) = Reader(spans).delta(keep)?;
    let mut claims = change.told().values();
    if claims.any(|claim| matches!(claim, Told::Withheld(_))) {
        return Err(DecodeError::NotCanonical("snapshot withholds a record"));
    }
    Ok((change, horizon))
}

/// Validates a snapshot in one zero-allocation pass and returns its validated inner delta slice.
pub(crate) fn validate_snapshot(board_id: BoardId, bytes: &[u8]) -> Result<&[u8], DecodeError> {
    let spans = snapshot_body(board_id, bytes)?;
    stream_snapshot_spans(spans, |_| {})?;
    Ok(spans)
}

pub(crate) fn stream_snapshot_spans<'a>(
    spans: &'a [u8],
    mut on_event: impl FnMut(RawEvent<'a>),
) -> Result<Kairos, DecodeError> {
    let mut withheld = false;
    let (horizon, _) = Reader(spans).visit_delta(|event| {
        if let RawEvent::Claim(_, RawClaim::Withheld) = &event {
            withheld = true;
        }
        on_event(event);
    })?;
    if withheld {
        return Err(DecodeError::NotCanonical("snapshot withholds a record"));
    }
    Ok(horizon)
}

/// Validates and streams a journal entry's spans and claims without allocating records.
pub(crate) fn stream_entry<'a>(
    board_id: BoardId,
    bytes: &'a [u8],
    on_event: impl FnMut(RawEvent<'a>),
) -> Result<Kairos, DecodeError> {
    let mut reader = Reader(bytes);
    match reader.header()? {
        DELTA => {
            reader.expect_board(board_id)?;
            let (horizon, count) = reader.visit_delta(on_event)?;
            if count == 0 {
                return Err(DecodeError::NotCanonical("empty delta"));
            }
            Ok(horizon)
        }
        kind => Err(DecodeError::Kind(kind)),
    }
}

/// Walks an already-validated snapshot's inner delta slice without re-validating records, yielding
/// each span run in ascending order.
pub(crate) fn scan_validated_snapshot_spans(spans: &[u8], mut on_span: impl FnMut(Run)) {
    let mut r = Reader(spans);
    if r.take(KAIROS_WIRE_LEN).is_err() {
        debug_assert!(false, "previously validated snapshot missing horizon");
        return;
    }
    while !r.is_empty() {
        let Ok(run) = r.run() else {
            debug_assert!(false, "previously validated snapshot bad run");
            return;
        };
        on_span(run);
        let Ok(count) = r.var() else {
            debug_assert!(false, "previously validated snapshot bad count");
            return;
        };
        for _ in 0..count {
            if r.skip_var().is_err() {
                debug_assert!(false, "previously validated snapshot bad gap");
                return;
            }
            let Ok(kind) = r.byte() else {
                debug_assert!(false, "previously validated snapshot missing record kind");
                return;
            };
            let skip_ok = match kind {
                MESSAGE => r.skip_validated_message(),
                TAG => r.skip_validated_tag(),
                READ => r.skip_validated_read(),
                WITHHELD => r.take(8).map(drop),
                _ => Err(DecodeError::NotCanonical("unknown record kind")),
            };
            if skip_ok.is_err() {
                debug_assert!(false, "previously validated snapshot failed skip");
                return;
            }
        }
    }
}

/// Walks an already-validated snapshot's inner delta slice without re-checking UTF-8, name
/// charsets, stamps, or run invariants, yielding its live messages and read marks in dot order.
pub(crate) fn scan_validated_snapshot<'a>(
    spans: &'a [u8],
    mut on_record: impl FnMut(Dot, &'a [u8]),
) {
    let mut r = Reader(spans);
    if r.take(KAIROS_WIRE_LEN).is_err() {
        debug_assert!(false, "previously validated snapshot missing horizon");
        return;
    }
    while !r.is_empty() {
        let Ok(station) = r.station() else {
            debug_assert!(false, "previously validated snapshot bad station");
            return;
        };
        let Ok(first_counter) = r.var() else {
            debug_assert!(false, "previously validated snapshot bad first");
            return;
        };
        let Ok(_extent) = r.var() else {
            debug_assert!(false, "previously validated snapshot bad extent");
            return;
        };
        let Ok(count) = r.var() else {
            debug_assert!(false, "previously validated snapshot bad count");
            return;
        };
        let mut next_counter = first_counter;
        for _ in 0..count {
            let Ok(gap) = r.var() else {
                debug_assert!(false, "previously validated snapshot bad gap");
                return;
            };
            let Some(counter) = next_counter.checked_add(gap) else {
                debug_assert!(false, "previously validated snapshot counter overflow");
                return;
            };
            let Ok(dot) = Dot::from_parts(station, counter) else {
                debug_assert!(false, "previously validated snapshot counter zero");
                return;
            };
            let start = r.0;
            let Ok(kind) = r.byte() else {
                debug_assert!(false, "previously validated snapshot missing record kind");
                return;
            };
            let skip_ok = match kind {
                MESSAGE => r.skip_validated_message(),
                TAG => r.skip_validated_tag(),
                READ => r.skip_validated_read(),
                WITHHELD => r.take(8).map(drop),
                _ => Err(DecodeError::NotCanonical("unknown record kind")),
            };
            if skip_ok.is_err() {
                debug_assert!(false, "previously validated snapshot failed skip");
                return;
            }
            let bytes = &start[..start.len() - r.0.len()];
            if kind == MESSAGE || kind == READ {
                on_record(dot, bytes);
            }
            next_counter = counter.saturating_add(1);
        }
    }
}

/// Lockstep ascending-run cursor over a validated `READ` record's run list.
pub(crate) struct ReadRunCursor<'a> {
    reader: Reader<'a>,
    remaining: u64,
    curr: Option<Run>,
}

impl<'a> ReadRunCursor<'a> {
    /// Opens a cursor on a validated `READ` record wire slice whose header already matched.
    pub(crate) fn from_record(bytes: &'a [u8]) -> Option<Self> {
        if bytes.first() != Some(&READ) {
            return None;
        }
        let mut r = Reader(&bytes[1..]);
        let _ = r.raw_name().ok()?;
        let _ = r.raw_name().ok()?;
        let remaining = r.var().ok()?;
        let mut cursor = Self {
            reader: r,
            remaining,
            curr: None,
        };
        cursor.advance();
        Some(cursor)
    }

    fn advance(&mut self) {
        if self.remaining == 0 {
            self.curr = None;
            return;
        }
        self.remaining -= 1;
        self.curr = self.reader.run().ok();
    }

    /// Returns whether `dot` falls within this read mark's runs. Callers must query dots in
    /// strictly ascending order.
    pub(crate) fn contains(&mut self, dot: Dot) -> bool {
        while let Some(run) = self.curr {
            if dot < run.first() {
                return false;
            }
            if dot <= run.last() {
                return true;
            }
            self.advance();
        }
        false
    }
}

/// Decodes a validated message wire slice into an [`Unread`] borrowing `bytes`.
pub(crate) fn decode_unread<'a>(dot: Dot, bytes: &'a [u8]) -> Option<Unread<'a>> {
    if bytes.first() != Some(&MESSAGE) {
        return None;
    }
    let mut r = Reader(&bytes[1..]);
    let stamp = r.stamp().ok()?;
    let to = Address::new(r.name().ok()?).ok()?;
    let from = Address::new(r.name().ok()?).ok()?;
    let topic = Topic::new(r.name().ok()?).ok()?;
    let kind = r.kind().ok()?;
    let reply = match r.byte().ok()? {
        0 => None,
        1 => Some(Reply {
            thread: ThreadId(MessageId(r.dot().ok()?)),
            parent: MessageId(r.dot().ok()?),
        }),
        _ => return None,
    };
    let body = r.counted().ok()?;
    Some(Unread {
        id: MessageId(dot),
        stamp,
        to,
        from,
        topic,
        kind,
        reply,
        body,
    })
}

/// Returns the stamp of a validated message slice if it is filed under `topic`, without
/// allocating or parsing `Kairos` on non-matching records.
pub(crate) fn message_topic_stamp(bytes: &[u8], topic: &Topic) -> Option<Kairos> {
    if bytes.first() != Some(&MESSAGE) {
        return None;
    }
    let mut r = Reader(&bytes[1..]);
    let stamp_bytes = r.take(KAIROS_WIRE_LEN).ok()?;
    let _to = r.raw_name().ok()?;
    let _from = r.raw_name().ok()?;
    if r.raw_name().ok()? != topic.as_str().as_bytes() {
        return None;
    }
    Reader(stamp_bytes).stamp().ok()
}

/// Returns the recipient mailbox slice of a validated message without allocating.
pub(crate) fn message_mailbox(bytes: &[u8]) -> Option<&str> {
    if bytes.first() != Some(&MESSAGE) {
        return None;
    }
    let mut r = Reader(&bytes[1..]);
    let _ = r.take(KAIROS_WIRE_LEN).ok()?;
    r.name().ok()
}

/// Returns whether a validated message slice matches `mailbox`, plus optional `topic` and `thread`,
/// without allocating.
pub(crate) fn message_matches(
    dot: Dot,
    bytes: &[u8],
    mailbox: &Address,
    topic: Option<&Topic>,
    thread: Option<ThreadId>,
) -> bool {
    if bytes.first() != Some(&MESSAGE) {
        return false;
    }
    let mut r = Reader(&bytes[1..]);
    if r.take(KAIROS_WIRE_LEN).is_err()
        || !r
            .raw_name()
            .is_ok_and(|to| to == mailbox.as_str().as_bytes())
    {
        return false;
    }
    if topic.is_none() && thread.is_none() {
        return true;
    }
    if r.raw_name().is_err() {
        return false;
    }
    let Ok(msg_topic) = r.raw_name() else {
        return false;
    };
    if let Some(want_topic) = topic
        && msg_topic != want_topic.as_str().as_bytes()
    {
        return false;
    }
    if let Some(want_thread) = thread {
        if r.skip_var().is_err() {
            return false;
        }
        let msg_thread = match r.byte() {
            Ok(0) => ThreadId(MessageId(dot)),
            Ok(1) => match r.dot() {
                Ok(root) => ThreadId(MessageId(root)),
                Err(_) => return false,
            },
            _ => return false,
        };
        if msg_thread != want_thread {
            return false;
        }
    }
    true
}

/// Returns the stamp of a validated message slice without allocating.
pub(crate) fn message_stamp(bytes: &[u8]) -> Option<Kairos> {
    if bytes.first() != Some(&MESSAGE) {
        return None;
    }
    Reader(&bytes[1..]).stamp().ok()
}

/// Returns the mailbox slice of a validated read mark for `reader`, without allocating.
pub(crate) fn read_mark_mailbox_for<'a>(bytes: &'a [u8], reader: &Address) -> Option<&'a str> {
    if bytes.first() != Some(&READ) {
        return None;
    }
    let mut r = Reader(&bytes[1..]);
    if !r
        .raw_name()
        .is_ok_and(|name| name == reader.as_str().as_bytes())
    {
        return None;
    }
    r.name().ok()
}

/// Returns whether a validated read-mark slice applies to `(reader, mailbox)`, without allocating.
pub(crate) fn is_read_mark_for(bytes: &[u8], reader: &Address, mailbox: &Address) -> bool {
    if bytes.first() != Some(&READ) {
        return false;
    }
    let mut r = Reader(&bytes[1..]);
    r.raw_name()
        .is_ok_and(|name| name == reader.as_str().as_bytes())
        && r.raw_name()
            .is_ok_and(|box_name| box_name == mailbox.as_str().as_bytes())
}

/// Reads a journal entry: one delta, of any length.
pub(crate) fn decode_entry<'a, V>(
    board_id: BoardId,
    bytes: &'a [u8],
    keep: Keep<'a, V>,
) -> Result<Said<V>, DecodeError> {
    let mut reader = Reader(bytes);
    match reader.header()? {
        DELTA => {
            reader.expect_board(board_id)?;
            reader.nonempty_delta(keep)
        }
        kind => Err(DecodeError::Kind(kind)),
    }
}

/// Splits `delta` into frames of at most `max` bytes, each a delta in its own right.
pub(crate) fn encode_delta(delta: &Delta, max: usize) -> Vec<Vec<u8>> {
    encode_window(delta, None, usize::MAX, max).0
}

/// At most `most` of those frames, packed from the dot `from` on and then round to it. Unless they
/// say all of the delta, the dot at which the next would start comes with them.
pub(crate) fn encode_window(
    delta: &Delta,
    from: Option<Dot>,
    most: usize,
    max: usize,
) -> (Vec<Vec<u8>>, Option<Dot>) {
    encode_runs(delta, || delta.change.spans().runs(), from, most, max)
}

/// `runs` gives the spans of `delta`, and is asked for none past those that the frames need.
fn encode_runs<R: Iterator<Item = Run>>(
    delta: &Delta,
    runs: impl Fn() -> R,
    from: Option<Dot>,
    most: usize,
    max: usize,
) -> (Vec<Vec<u8>>, Option<Dot>) {
    // Splitting reserves room it may not need. A delta that fits one frame has only that
    // spelling, so try it whole first, unless its records alone are too long.
    let mut claims = delta.change.told().values().map(claim_len);
    let records = claims.try_fold(0, |sum, len| Some(sum + len).filter(|sum| *sum <= max));
    if records.is_some() {
        let mut whole = Packer::new(DELTA, delta, usize::MAX);
        let is_whole = runs().all(|run| {
            let _ = whole.pack(delta, [run]);
            whole.frame.len() <= max
        });
        if is_whole {
            whole.flush();
            return (whole.done, None);
        }
    }
    let ahead = |run: Run| Run::new(Some(run.first()).max(from)?, run.last());
    let behind = |run: Run| run.before(from?);
    let mut packer = Packer {
        most,
        ..Packer::new(DELTA, delta, max)
    };
    let mut next = packer.pack(delta, runs().filter_map(ahead));
    // Spans ascend within a frame, so none reaches round the end.
    packer.flush();
    if next.is_none() {
        next = packer.pack(delta, runs().filter_map(behind));
        packer.flush();
    }
    (packer.done, next)
}

pub(crate) fn encode_beacon(beacon: &Beacon) -> Vec<u8> {
    let (total_runs, total_live, whole_digest) = beacon.whole_summary();
    let mut out = header(BEACON, beacon.board_id());
    put_var(&mut out, total_runs);
    put_var(&mut out, total_live);
    out.extend(whole_digest);
    put_len(&mut out, beacon.listed().run_count());
    beacon
        .listed()
        .runs()
        .for_each(|run| put_run(&mut out, run));
    beacon.rows().iter().for_each(|row| put_row(&mut out, row));
    out
}

/// Greedy frame packer. A span is cut just before the claim that would overflow its frame.
struct Packer {
    prefix: Vec<u8>,
    max: usize,
    /// How many frames are wanted.
    most: usize,
    done: Vec<Vec<u8>>,
    frame: Vec<u8>,
    claims: Vec<u8>,
    count: u64,
}

impl Packer {
    /// Every frame carries the delta's board ID and horizon, so each stands alone.
    fn new(kind: u8, delta: &Delta, max: usize) -> Self {
        let mut prefix = header(kind, delta.board_id);
        prefix.extend(delta.horizon.to_bytes());
        Self {
            frame: prefix.clone(),
            prefix,
            max,
            most: usize::MAX,
            done: Vec::new(),
            claims: Vec::new(),
            count: 0,
        }
    }

    /// Packs what `delta` says of `runs`. Tells where it stopped, if that took too many frames.
    fn pack(&mut self, delta: &Delta, runs: impl IntoIterator<Item = Run>) -> Option<Dot> {
        for run in runs {
            if !self.fits(0) {
                self.flush();
            }
            let mut start = run.first();
            if self.done.len() == self.most {
                return Some(start);
            }
            let mut next = start;
            for (&dot, claim) in delta.change.told().range(run.first()..=run.last()) {
                let size = VAR64 + claim_len(claim);
                if !self.fits(size) && (self.count > 0 || self.frame.len() > self.prefix.len()) {
                    if let Some(before) = up_to(start, dot) {
                        self.close(before);
                    }
                    self.flush();
                    if self.done.len() == self.most {
                        return Some(dot);
                    }
                    (start, next) = (dot, dot);
                }
                put_var(&mut self.claims, dot.counter() - next.counter());
                put_claim(&mut self.claims, claim);
                self.count += 1;
                next = succ(dot).unwrap_or(dot);
            }
            if let Some(rest) = Run::new(start, run.last()) {
                self.close(rest);
            }
        }
        None
    }

    const fn fits(&self, more: usize) -> bool {
        self.frame.len() + SPAN + self.claims.len() + more <= self.max
    }

    fn close(&mut self, run: Run) {
        put_run(&mut self.frame, run);
        put_var(&mut self.frame, self.count);
        self.frame.append(&mut self.claims);
        self.count = 0;
    }

    fn flush(&mut self) {
        if self.frame.len() > self.prefix.len() {
            let full = mem::replace(&mut self.frame, self.prefix.clone());
            self.done.push(full);
        }
    }
}

fn put_var(out: &mut Vec<u8>, mut value: u64) {
    while value >= 0x80 {
        out.push(value as u8 | 0x80);
        value >>= 7;
    }
    out.push(value as u8);
}

/// The bytes that [`put_var`] spends on `value`.
const fn var_len(value: u64) -> usize {
    (value | 1).ilog2() as usize / 7 + 1
}

fn put_len(out: &mut Vec<u8>, len: usize) {
    put_var(out, len as u64);
}

fn put_dot(out: &mut Vec<u8>, dot: Dot) {
    put_var(out, u64::from(dot.station()));
    put_var(out, dot.counter());
}

fn put_run(out: &mut Vec<u8>, run: Run) {
    put_dot(out, run.first());
    put_var(out, run.width() - 1);
}

/// The bytes [`put_run`] writes.
pub(crate) fn run_len(run: Run) -> usize {
    dot_len(run.first()) + var_len(run.width() - 1)
}

fn put_row(out: &mut Vec<u8>, row: &Row) {
    put_dot(out, row.from);
    put_var(out, held(row));
    out.extend(row.print.to_bits().to_be_bytes());
}

/// No store can hold so many records that this overflows.
fn held(row: &Row) -> u64 {
    row.live << 1 | u64::from(row.is_listed)
}

/// The bytes [`put_row`] writes.
pub(crate) fn row_len(row: &Row) -> usize {
    dot_len(row.from) + var_len(held(row)) + 8
}

fn dot_len(dot: Dot) -> usize {
    var_len(u64::from(dot.station())) + var_len(dot.counter())
}

/// The grammar caps a name at 64 bytes, so its length is one byte.
fn put_name(out: &mut Vec<u8>, name: &str) {
    out.push(name.len() as u8);
    out.extend(name.as_bytes());
}

fn put_claim(out: &mut Vec<u8>, claim: &delta::Claim) {
    match claim {
        Told::Withheld(print) => {
            out.push(WITHHELD);
            out.extend(print.to_bits().to_be_bytes());
        }
        Told::Live(sealed) => put_record(out, sealed.record()),
    }
}

/// The bytes [`put_claim`] writes.
fn claim_len(claim: &delta::Claim) -> usize {
    sealed(claim).map_or(1 + 8, Sealed::encoded_len)
}

pub(crate) fn put_record(out: &mut Vec<u8>, record: &Record) {
    match record {
        Record::Message(message) => {
            out.push(MESSAGE);
            out.extend(message.stamp.to_bytes());
            put_name(out, message.to.as_str());
            put_name(out, message.from.as_str());
            put_name(out, message.topic.as_str());
            put_var(out, u64::from(message.kind));
            match message.reply {
                None => out.push(0),
                Some(reply) => {
                    out.push(1);
                    put_dot(out, reply.thread.root().dot());
                    put_dot(out, reply.parent.dot());
                }
            }
            put_len(out, message.body.len());
            out.extend(&message.body);
        }
        Record::Tag(tag) => {
            out.push(TAG);
            put_name(out, tag.owner.as_str());
            put_name(out, tag.label.as_str());
            match &tag.subject {
                Subject::Message(id) => {
                    out.push(0);
                    put_dot(out, id.dot());
                }
                Subject::Thread(id) => {
                    out.push(1);
                    put_dot(out, id.root().dot());
                }
                Subject::Topic(topic) => {
                    out.push(2);
                    put_name(out, topic.as_str());
                }
            }
        }
        Record::Read(mark) => {
            out.push(READ);
            put_name(out, mark.reader.as_str());
            put_name(out, mark.mailbox.as_str());
            put_len(out, mark.read.len());
            for run in mark.read.iter() {
                put_run(out, run);
            }
        }
    }
}

/// The station's next dot, unless its counter is spent.
fn succ(dot: Dot) -> Option<Dot> {
    let counter = dot.counter_nonzero().checked_add(1)?;
    Some(Dot::new(dot.station(), counter))
}

/// The dots from `first` on that come before `end`, both of one station.
pub(crate) fn up_to(first: Dot, end: Dot) -> Option<Run> {
    let last = Dot::from_parts(end.station(), end.counter() - 1).ok()?;
    Run::new(first, last)
}

/// Whether `run` strictly follows `prev` without touching or overlapping.
fn follows(prev: Run, run: Run) -> bool {
    if prev.station() == run.station() {
        prev.last().counter() < run.first().counter() - 1
    } else {
        prev.station() < run.station()
    }
}

/// Per-decode name interner sharing `Arc<str>` allocations across repeated addresses, topics, and
/// labels within one snapshot or delta decode.
#[derive(Default)]
struct NameInterner<'a> {
    addresses: BTreeMap<&'a str, Address>,
    topics: BTreeMap<&'a str, Topic>,
    labels: BTreeMap<&'a str, Label>,
}

impl<'a> NameInterner<'a> {
    fn address(&mut self, raw: &'a str) -> Result<Address, DecodeError> {
        if let Some(addr) = self.addresses.get(raw) {
            return Ok(addr.clone());
        }
        let addr = Address::new(raw)?;
        let _ = self.addresses.insert(raw, addr.clone());
        Ok(addr)
    }

    fn topic(&mut self, raw: &'a str) -> Result<Topic, DecodeError> {
        if let Some(topic) = self.topics.get(raw) {
            return Ok(topic.clone());
        }
        let topic = Topic::new(raw)?;
        let _ = self.topics.insert(raw, topic.clone());
        Ok(topic)
    }

    fn label(&mut self, raw: &'a str) -> Result<Label, DecodeError> {
        if let Some(label) = self.labels.get(raw) {
            return Ok(label.clone());
        }
        let label = Label::new(raw)?;
        let _ = self.labels.insert(raw, label.clone());
        Ok(label)
    }
}

/// The undecoded tail of a frame.
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    const fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn take(&mut self, len: usize) -> Result<&'a [u8], DecodeError> {
        let (head, tail) = self.0.split_at_checked(len).ok_or(DecodeError::Truncated)?;
        self.0 = tail;
        Ok(head)
    }

    fn array<const N: usize>(&mut self) -> Result<[u8; N], DecodeError> {
        let (&head, tail) = self.0.split_first_chunk().ok_or(DecodeError::Truncated)?;
        self.0 = tail;
        Ok(head)
    }

    fn byte(&mut self) -> Result<u8, DecodeError> {
        self.array().map(|[byte]| byte)
    }

    fn var(&mut self) -> Result<u64, DecodeError> {
        let mut value = 0u64;
        for shift in (0..u64::BITS).step_by(7) {
            let byte = self.byte()?;
            let bits = u64::from(byte & 0x7f);
            if bits << shift >> shift != bits {
                return Err(DecodeError::NotCanonical("integer overflow"));
            }
            value |= bits << shift;
            if byte & 0x80 == 0 {
                return if byte == 0 && shift > 0 {
                    Err(DecodeError::NotCanonical("padded integer"))
                } else {
                    Ok(value)
                };
            }
        }
        Err(DecodeError::NotCanonical("integer overflow"))
    }

    /// A length, and as many bytes.
    fn counted(&mut self) -> Result<&'a [u8], DecodeError> {
        let len = usize::try_from(self.var()?).map_err(|_| DecodeError::Truncated)?;
        self.take(len)
    }

    fn header(&mut self) -> Result<u8, DecodeError> {
        if self.array()? != MAGIC {
            return Err(DecodeError::Magic);
        }
        match self.byte()? {
            VERSION => self.byte(),
            other => Err(DecodeError::Version(other)),
        }
    }

    fn board_id(&mut self) -> Result<BoardId, DecodeError> {
        Ok(BoardId::from_bytes(self.array::<BOARD_ID_LEN>()?))
    }

    fn expect_board(&mut self, expected: BoardId) -> Result<(), DecodeError> {
        let actual = self.board_id()?;
        if actual != expected {
            return Err(DecodeError::WrongBoard { expected, actual });
        }
        Ok(())
    }

    fn print(&mut self) -> Result<Fingerprint, DecodeError> {
        Ok(Fingerprint::from_bits(u64::from_be_bytes(self.array()?)))
    }

    fn stamp(&mut self) -> Result<Kairos, DecodeError> {
        Kairos::from_bytes(&self.array::<KAIROS_WIRE_LEN>()?).map_err(|_| DecodeError::Stamp)
    }

    fn station(&mut self) -> Result<u32, DecodeError> {
        match u32::try_from(self.var()?) {
            Ok(0) | Err(_) => Err(DecodeError::NotCanonical("station outside 1..=u32::MAX")),
            Ok(station) => Ok(station),
        }
    }

    fn kind(&mut self) -> Result<u16, DecodeError> {
        u16::try_from(self.var()?)
            .map_err(|_| DecodeError::NotCanonical("message kind past u16::MAX"))
    }

    fn dot(&mut self) -> Result<Dot, DecodeError> {
        let station = self.station()?;
        Dot::from_parts(station, self.var()?).map_err(|_| DecodeError::NotCanonical("counter zero"))
    }

    fn run(&mut self) -> Result<Run, DecodeError> {
        let first = self.dot()?;
        first
            .counter()
            .checked_add(self.var()?)
            .and_then(|last| Dot::from_parts(first.station(), last).ok())
            .and_then(|last| Run::new(first, last))
            .ok_or(DecodeError::NotCanonical("run past the counter ceiling"))
    }

    fn raw_name(&mut self) -> Result<&'a [u8], DecodeError> {
        let len = usize::from(self.byte()?);
        self.take(len)
    }

    fn skip_var(&mut self) -> Result<(), DecodeError> {
        loop {
            if self.byte()? & 0x80 == 0 {
                return Ok(());
            }
        }
    }

    fn skip_validated_message(&mut self) -> Result<(), DecodeError> {
        let _ = self.take(KAIROS_WIRE_LEN)?;
        let _ = self.raw_name()?;
        let _ = self.raw_name()?;
        let _ = self.raw_name()?;
        self.skip_var()?;
        if self.byte()? == 1 {
            self.skip_var()?;
            self.skip_var()?;
            self.skip_var()?;
            self.skip_var()?;
        }
        let _ = self.counted()?;
        Ok(())
    }

    fn skip_validated_tag(&mut self) -> Result<(), DecodeError> {
        let _ = self.raw_name()?;
        let _ = self.raw_name()?;
        match self.byte()? {
            0 | 1 => {
                self.skip_var()?;
                self.skip_var()?;
            }
            2 => {
                let _ = self.raw_name()?;
            }
            _ => return Err(DecodeError::NotCanonical("unknown subject kind")),
        }
        Ok(())
    }

    fn skip_validated_read(&mut self) -> Result<(), DecodeError> {
        let _ = self.raw_name()?;
        let _ = self.raw_name()?;
        let count = self.var()?;
        for _ in 0..count {
            self.skip_var()?;
            self.skip_var()?;
            self.skip_var()?;
        }
        Ok(())
    }

    fn name(&mut self) -> Result<&'a str, DecodeError> {
        let len = usize::from(self.byte()?);
        let raw = self.take(len)?;
        core::str::from_utf8(raw).map_err(|error| {
            let offset = error.valid_up_to();
            let byte = raw[offset];
            NameError::Byte { offset, byte }.into()
        })
    }

    fn valid_name(&mut self) -> Result<&'a str, DecodeError> {
        let raw = self.name()?;
        name::check(raw)?;
        Ok(raw)
    }

    fn nonempty_delta<V>(&mut self, keep: Keep<'a, V>) -> Result<Said<V>, DecodeError> {
        match self.delta(keep)? {
            (change, _) if change.is_empty() => Err(DecodeError::NotCanonical("empty delta")),
            said => Ok(said),
        }
    }

    /// Streams and validates a delta without allocating, returning its horizon and span count.
    fn visit_delta(
        &mut self,
        mut on_event: impl FnMut(RawEvent<'a>),
    ) -> Result<(Kairos, usize), DecodeError> {
        let horizon = self.stamp()?;
        let (mut prev_span, mut span_count, mut late) = (None::<Run>, 0usize, false);
        while !self.is_empty() {
            let run = self.run()?;
            if prev_span.is_some_and(|prev| !follows(prev, run)) {
                return Err(DecodeError::NotCanonical("spans touch or descend"));
            }
            prev_span = Some(run);
            span_count += 1;
            on_event(RawEvent::Span(run));
            let mut next = Some(run.first());
            for _ in 0..self.var()? {
                let gap = self.var()?;
                let dot = next
                    .and_then(|next| {
                        Dot::from_parts(next.station(), next.counter().checked_add(gap)?).ok()
                    })
                    .filter(|dot| *dot <= run.last())
                    .ok_or(DecodeError::NotCanonical("claim outside its span"))?;
                let claim = self.raw_claim(dot)?;
                if let RawClaim::Message { stamp, .. } = &claim {
                    late |= *stamp > horizon;
                }
                on_event(RawEvent::Claim(dot, claim));
                next = succ(dot);
            }
            on_event(RawEvent::SpanEnd);
        }
        if late {
            return Err(DecodeError::NotCanonical("stamp past the horizon"));
        }
        Ok((horizon, span_count))
    }

    fn raw_claim(&mut self, dot: Dot) -> Result<RawClaim<'a>, DecodeError> {
        let start = self.0;
        match self.byte()? {
            WITHHELD => {
                let _ = self.print()?;
                Ok(RawClaim::Withheld)
            }
            MESSAGE => {
                let stamp = self.stamp()?;
                if stamp.station_id() != dot.station() {
                    return Err(DecodeError::NotCanonical("stamp from another station"));
                }
                let to = self.valid_name()?;
                let _ = (self.valid_name()?, self.valid_name()?);
                let _ = self.kind()?;
                match self.byte()? {
                    0 => {}
                    1 => {
                        let _ = self.earlier(dot)?;
                        let _ = self.earlier(dot)?;
                    }
                    _ => return Err(DecodeError::NotCanonical("unknown reply flag")),
                }
                let payload_len = self.counted()?.len();
                let bytes = &start[..start.len() - self.0.len()];
                Ok(RawClaim::Message {
                    stamp,
                    to,
                    payload_len,
                    bytes,
                })
            }
            TAG => {
                let _ = (self.valid_name()?, self.valid_name()?);
                let target = match self.byte()? {
                    0 => Some(self.dot()?),
                    1 => {
                        let _ = self.dot()?;
                        None
                    }
                    2 => {
                        let _ = self.valid_name()?;
                        None
                    }
                    _ => return Err(DecodeError::NotCanonical("unknown subject kind")),
                };
                let bytes = &start[..start.len() - self.0.len()];
                Ok(RawClaim::Tag { target, bytes })
            }
            READ => {
                let _ = (self.valid_name()?, self.valid_name()?);
                let count = self.var()?;
                if count == 0 {
                    return Err(DecodeError::NotCanonical("read mark names nothing"));
                }
                let mut prev = None::<Run>;
                for _ in 0..count {
                    let run = self.run()?;
                    if prev.is_some_and(|p| !follows(p, run)) {
                        return Err(DecodeError::NotCanonical("runs touch or descend"));
                    }
                    prev = Some(run);
                }
                let run_count = usize::try_from(count).unwrap_or(usize::MAX);
                let bytes = &start[..start.len() - self.0.len()];
                Ok(RawClaim::Read { run_count, bytes })
            }
            _ => Err(DecodeError::NotCanonical("unknown record kind")),
        }
    }

    fn delta<V>(&mut self, keep: Keep<'a, V>) -> Result<Said<V>, DecodeError> {
        let horizon = self.stamp()?;
        let (mut spans, mut claims, mut late) = (DotRuns::new(), BTreeMap::new(), false);
        let mut names = NameInterner::default();
        while !self.is_empty() {
            let run = self.run()?;
            if !spans.push(run) {
                return Err(DecodeError::NotCanonical("spans touch or descend"));
            }
            let mut next = Some(run.first());
            for _ in 0..self.var()? {
                let gap = self.var()?;
                let dot = next
                    .and_then(|next| {
                        Dot::from_parts(next.station(), next.counter().checked_add(gap)?).ok()
                    })
                    .filter(|dot| *dot <= run.last())
                    .ok_or(DecodeError::NotCanonical("claim outside its span"))?;
                let claim = match self.claim(dot, &mut names)? {
                    Told::Withheld(print) => Told::Withheld(print),
                    Told::Live(spelled) => {
                        if let Record::Message(message) = &spelled.record {
                            late |= message.stamp > horizon;
                        }
                        Told::Live(keep(spelled))
                    }
                };
                let _ = claims.insert(dot, claim);
                next = succ(dot);
            }
        }
        let change = Change::from_parts(spans, claims)
            .map_err(|_| DecodeError::NotCanonical("claim outside its span"))?;
        if late {
            return Err(DecodeError::NotCanonical("stamp past the horizon"));
        }
        Ok((change, horizon))
    }

    fn claim(
        &mut self,
        dot: Dot,
        names: &mut NameInterner<'a>,
    ) -> Result<Told<Spelled<'a>>, DecodeError> {
        let start = self.0;
        let record = match self.byte()? {
            WITHHELD => return Ok(Told::Withheld(self.print()?)),
            MESSAGE => Record::Message(self.message(dot, names)?),
            TAG => Record::Tag(self.tag(names)?),
            READ => Record::Read(self.read_mark(names)?),
            _ => return Err(DecodeError::NotCanonical("unknown record kind")),
        };
        let bytes = &start[..start.len() - self.0.len()];
        Ok(Told::Live(Spelled { record, bytes }))
    }

    fn message(&mut self, dot: Dot, names: &mut NameInterner<'a>) -> Result<Lent<'a>, DecodeError> {
        let stamp = self.stamp()?;
        if stamp.station_id() != dot.station() {
            return Err(DecodeError::NotCanonical("stamp from another station"));
        }
        let to = names.address(self.name()?)?;
        let from = names.address(self.name()?)?;
        let topic = names.topic(self.name()?)?;
        let kind = self.kind()?;
        let reply = match self.byte()? {
            0 => None,
            1 => Some(Reply {
                thread: ThreadId(self.earlier(dot)?),
                parent: self.earlier(dot)?,
            }),
            _ => return Err(DecodeError::NotCanonical("unknown reply flag")),
        };
        Ok(Lent {
            stamp,
            to,
            from,
            topic,
            kind,
            reply,
            body: self.counted()?,
        })
    }

    /// A reply can only name writes its own station had already made.
    fn earlier(&mut self, dot: Dot) -> Result<MessageId, DecodeError> {
        let named = self.dot()?;
        if named.station() == dot.station() && named >= dot {
            return Err(DecodeError::NotCanonical("reply to a later write"));
        }
        Ok(MessageId(named))
    }

    fn tag(&mut self, names: &mut NameInterner<'a>) -> Result<Tag, DecodeError> {
        Ok(Tag {
            owner: names.address(self.name()?)?,
            label: names.label(self.name()?)?,
            subject: match self.byte()? {
                0 => Subject::Message(MessageId(self.dot()?)),
                1 => Subject::Thread(ThreadId(MessageId(self.dot()?))),
                2 => Subject::Topic(names.topic(self.name()?)?),
                _ => return Err(DecodeError::NotCanonical("unknown subject kind")),
            },
        })
    }

    fn read_mark(&mut self, names: &mut NameInterner<'a>) -> Result<ReadMark, DecodeError> {
        let mark = ReadMark {
            reader: names.address(self.name()?)?,
            mailbox: names.address(self.name()?)?,
            read: self.read_runs()?,
        };
        if mark.read.len() == 0 {
            return Err(DecodeError::NotCanonical("read mark names nothing"));
        }
        Ok(mark)
    }

    fn read_runs(&mut self) -> Result<Runs, DecodeError> {
        let count = self.var()?;
        // A run takes three bytes at least, so a false count reserves no more than a true one can.
        let room = usize::try_from(count).unwrap_or(usize::MAX);
        let mut runs = Vec::with_capacity(room.min(self.0.len() / 3));
        for _ in 0..count {
            runs.push(self.run()?);
        }
        Runs::try_new(runs).ok_or(DecodeError::NotCanonical("runs touch or descend"))
    }

    /// Validates a counted list of strictly ascending non-touching runs without allocating,
    /// returning the run count.
    fn skip_runs(&mut self) -> Result<usize, DecodeError> {
        let count = self.var()?;
        if count > (self.0.len() / 3) as u64 {
            return Err(DecodeError::Truncated);
        }
        let mut prev = None::<Run>;
        for _ in 0..count {
            let run = self.run()?;
            if prev.is_some_and(|p| !follows(p, run)) {
                return Err(DecodeError::NotCanonical("runs touch or descend"));
            }
            prev = Some(run);
        }
        Ok(usize::try_from(count).expect("bounded by slice length"))
    }

    fn runs(&mut self) -> Result<DotRuns, DecodeError> {
        let count = self.var()?;
        // Each run takes at least three bytes (station, first, extent).
        if count > (self.0.len() / 3) as u64 {
            return Err(DecodeError::Truncated);
        }
        let mut runs = DotRuns::new();
        for _ in 0..count {
            if !runs.push(self.run()?) {
                return Err(DecodeError::NotCanonical("runs touch or descend"));
            }
        }
        Ok(runs)
    }

    fn beacon(&mut self, board_id: BoardId) -> Result<Beacon, DecodeError> {
        let total_runs = self.var()?;
        let total_live = self.var()?;
        let whole_digest = self.array::<16>()?;
        // Zero-allocation preflight validates listed runs, row ordering, run-to-row coverage, and
        // whole-board summary before allocating `DotRuns` or `Vec<Row>`.
        let runs_start = self.0;
        let mut probe = Reader(runs_start);
        let listed_count = probe.skip_runs()?;
        let rows_start = probe.0;
        let mut row_count = 0usize;
        let mut prev_from = None::<Dot>;
        let mut row_live = Some(0u64);
        while !probe.is_empty() {
            let (from, held, _print) = (probe.dot()?, probe.var()?, probe.print()?);
            if prev_from.is_some_and(|prev| prev >= from) {
                return Err(DecodeError::NotCanonical("beacon rows descend"));
            }
            prev_from = Some(from);
            row_live = row_live.and_then(|sum| sum.checked_add(held >> 1));
            row_count += 1;
        }
        // Two-pointer ascending check that every listed run lies entirely inside listed rows.
        if listed_count > 0 {
            let mut run_reader = Reader(runs_start);
            let _ = run_reader.var()?;
            let mut row_reader = Reader(rows_start);
            let next_row = |r: &mut Reader<'_>| -> Option<(Dot, bool)> {
                if r.is_empty() {
                    return None;
                }
                let from = r.dot().ok()?;
                let held = r.var().ok()?;
                let _ = r.print().ok()?;
                Some((from, held & 1 == 1))
            };
            let mut curr: Option<(Dot, bool)> = None;
            let mut peek: Option<(Dot, bool)> = next_row(&mut row_reader);
            for _ in 0..listed_count {
                let run = run_reader.run()?;
                while let Some(next) = peek
                    && next.0 <= run.first()
                {
                    curr = Some(next);
                    peek = next_row(&mut row_reader);
                }
                let Some((_, is_listed)) = curr else {
                    return Err(DecodeError::NotCanonical("run in no row that lists it"));
                };
                if !is_listed {
                    return Err(DecodeError::NotCanonical("run in no row that lists it"));
                }
                while let Some(next) = peek
                    && next.0 <= run.last()
                {
                    if !next.1 {
                        return Err(DecodeError::NotCanonical("run in no row that lists it"));
                    }
                    curr = Some(next);
                    peek = next_row(&mut row_reader);
                }
            }
        }
        let summary_ok = (row_count > 0 || total_runs == 0)
            && (total_runs != 0 || (total_live == 0 && whole_digest == [0; 16]))
            && row_live == Some(total_live);
        if !summary_ok {
            return Err(DecodeError::NotCanonical(
                "beacon summary disagrees with rows",
            ));
        }
        let listed = self.runs()?;
        let mut rows = Vec::with_capacity(row_count);
        while !self.is_empty() {
            let (from, held, print) = (self.dot()?, self.var()?, self.print()?);
            rows.push(Row {
                from,
                is_listed: held & 1 == 1,
                live: held >> 1,
                print,
            });
        }
        Beacon::new(board_id, total_runs, total_live, whole_digest, listed, rows)
    }
}

#[cfg(test)]
mod tests {
    use core::cell::Cell;

    use super::*;

    /// A frame costs what it holds, though a long history lies behind it in pieces.
    #[test]
    fn a_frame_asks_for_no_more_spans_than_it_holds() {
        let dot = |counter| Dot::from_parts(1, counter).unwrap();
        let gone = (1..=10_000).filter_map(|n| Run::new(dot(2 * n), dot(2 * n)));
        let delta = Delta::new(
            BoardId::ZERO,
            Change::from_parts(gone.collect(), BTreeMap::new()).unwrap(),
        );
        let asked = Cell::new(0);
        let runs = || {
            let runs = delta.change.spans().runs();
            runs.inspect(|_| asked.set(asked.get() + 1))
        };
        let (frames, next) = encode_runs(&delta, runs, None, 1, 400);
        assert_eq!((frames.len(), next.is_some()), (1, true));
        // The least span takes four bytes, and both tries at a frame stop one span late at most.
        assert!(asked.get() <= 2 * (400 / 4 + 1), "{}", asked.get());
    }

    /// A beacon spends its frame by these lengths before it writes a byte.
    #[test]
    fn runs_and_rows_take_the_bytes_counted_for_them() {
        let powers = (1..10).map(|sevens| 1_u64 << (7 * sevens));
        let edges = powers.flat_map(|power| [power - 1, power]);
        let edges: Vec<_> = edges.chain([1, u32::MAX.into(), u64::MAX]).collect();
        let print = Fingerprint::from_bits(u64::MAX);
        let mut longest = 0;
        for station in edges.iter().filter_map(|&n| u32::try_from(n).ok()) {
            for &counter in &edges {
                let from = Dot::from_parts(station, counter).unwrap();
                let lasts = edges.iter().filter_map(|&more| counter.checked_add(more));
                for last in lasts.chain([counter]) {
                    let run = Run::new(from, Dot::from_parts(station, last).unwrap()).unwrap();
                    let mut out = Vec::new();
                    put_run(&mut out, run);
                    assert_eq!(out.len(), run_len(run), "{run:?}");
                    // `Limits::max_read_runs` counts on this.
                    let most = if last < 1 << 21 { 11 } else { 25 };
                    assert!(out.len() <= most, "{run:?}");
                }
                for held in edges.iter().copied().chain([0]) {
                    let (is_listed, live) = (held & 1 == 1, held >> 1);
                    let row = Row {
                        from,
                        is_listed,
                        live,
                        print,
                    };
                    let mut out = Vec::new();
                    put_row(&mut out, &row);
                    assert_eq!(out.len(), row_len(&row), "{row:?}");
                    longest = longest.max(out.len());
                }
            }
        }
        assert_eq!(longest, ROW);
    }
}
