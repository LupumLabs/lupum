//! Canonical bytes: every value has one spelling, and a decoder accepts only that spelling.
//!
//! ```text
//! frame    := "fora" version kind body
//! delta    := horizon span+                           kind 1
//! beacon   := whole len have-set-v1 (station digest)* kind 2
//! snapshot := horizon span* 0 print                   kind 3
//! span     := station first extent count claim{count}
//! claim    := gap (0 print | record)
//! whole    := 0 | 1 print
//! ```
//!
//! Integers are minimal LEB128 unless their width is fixed. A dot inside a span that no claim
//! names was seen and removed, so a long retired history costs one span. The horizon bounds the
//! stamps of every message spoken for, removed ones included.
//!
//! A snapshot ends in a zero, where a span would name its station, and the print of every byte
//! before that print. Cut between two spans it would otherwise be sound, and the station that
//! restored it would mint again what the lost span spoke for. The zero makes sure of it: no snapshot
//! starts with another, even where a span has the bytes of a print.
//!
//! A journal holds delta frames of any length, framed again in `src/journal.rs`. Their ceilings are
//! those of admission alone.
//!
//! Digests cover the live dots of the have-set beside them. A beacon too crowded for one frame
//! has a have-set without gaps, and the print of the beacon it stands for.

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::mem;

use minerva::kairos::{KAIROS_WIRE_LEN, Kairos};
use minerva::metis::{Dot, DotSet, HaveSetDecodeBudget, HaveSetDecodeError};
use thiserror::Error;

use crate::beacon::Beacon;
use crate::delta::{Claim, Delta};
use crate::id::{MessageId, ThreadId};
use crate::limits::{Limits, NAME_MAX};
use crate::name::{Address, Label, NameError, Topic};
use crate::record::{Message, Print, ReadMark, Record, Reply, Sealed, Subject, Tag};
use crate::runs::{Run, Runs, succ};

const MAGIC: [u8; 4] = *b"fora";
const VERSION: u8 = 1;
const HEADER: usize = MAGIC.len() + 2;

const DELTA: u8 = 1;
const BEACON: u8 = 2;
const SNAPSHOT: u8 = 3;
/// Ends the spans of a snapshot. No station has this number.
const END: u8 = 0;

const WITHHELD: u8 = 0;
const MESSAGE: u8 = 1;
const TAG: u8 = 2;
const READ: u8 = 3;

const VAR32: usize = 5;
const VAR64: usize = 10;
const SPAN: usize = VAR32 + 3 * VAR64;
/// Bytes a frame spends around one record, at most.
pub(crate) const RECORD_OVERHEAD: usize = HEADER + KAIROS_WIRE_LEN + SPAN + VAR64;
/// Bytes a frame spends around one message body, at most.
pub(crate) const MESSAGE_OVERHEAD: usize =
    RECORD_OVERHEAD + 1 + KAIROS_WIRE_LEN + 3 * NAME_MAX + 1 + 2 * (VAR32 + VAR64) + VAR64;
/// Bytes per station in a floor-only beacon, at most.
pub(crate) const BEACON_ROW: usize = 16 + VAR32 + 8;
/// Bytes a beacon spends besides its rows, at most.
pub(crate) const BEACON_OVERHEAD: usize = HEADER + 1 + 8 + VAR64 + 5;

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
    /// The version is not one this build reads.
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
    /// A stamp is malformed, or of a version this build does not read.
    #[error("stamp is malformed")]
    Stamp,
    /// A causal context is malformed, or of a version this build does not read.
    #[error("causal context is malformed")]
    Context,
    /// A causal context holds more past its gaps than [`Limits::max_context_exceptions`].
    #[error("causal context holds more than {max} writes past its gaps")]
    ContextExceptions {
        /// The ceiling.
        max: usize,
    },
    /// A snapshot is truncated or failed its trailing integrity fingerprint check.
    #[error("snapshot is damaged")]
    DamagedSnapshot,
    /// The [`Journal`](crate::Journal) entry beginning at this byte offset failed header or
    /// checksum validation.
    #[error("journal is damaged at byte {0}")]
    DamagedJournal(usize),
}

/// A decoded peer frame.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum Frame {
    /// Claims to absorb.
    Delta(Delta),
    /// A peer's summary, to answer with [`Board::owed`](crate::Board::owed).
    Beacon(Beacon),
}

impl Frame {
    /// Decodes a single peer frame (`Delta` or `Beacon`). CPU and memory are bounded by `bytes` and
    /// `limits`.
    ///
    /// Message bodies exceeding [`Limits::max_payload_bytes`] still decode here;
    /// [`Station::absorb`](crate::Station::absorb) enforces payload ceilings so [`Delta::atoms`]
    /// can salvage other records in the same frame.
    ///
    /// # Errors
    ///
    /// Returns [`DecodeError`] unless `bytes` is exactly one canonical delta or beacon frame within
    /// [`Limits::max_frame_bytes`] (and, for beacons, [`Limits::max_context_exceptions`]; delta
    /// context growth is enforced during [`Station::absorb`](crate::Station::absorb)).
    pub fn decode(bytes: &[u8], limits: &Limits) -> Result<Self, DecodeError> {
        if bytes.len() > limits.max_frame_bytes {
            return Err(DecodeError::TooLarge {
                actual: bytes.len(),
                max: limits.max_frame_bytes,
            });
        }
        let mut reader = Reader(bytes);
        match reader.header()? {
            DELTA => reader.nonempty_delta().map(Self::Delta),
            BEACON => reader.beacon(limits).map(Self::Beacon),
            kind => Err(DecodeError::Kind(kind)),
        }
    }
}

fn header(kind: u8) -> Vec<u8> {
    let mut out = Vec::from(MAGIC);
    out.extend([VERSION, kind]);
    out
}

pub(crate) fn encode_snapshot(whole: &Delta) -> Vec<u8> {
    let mut packer = Packer::new(SNAPSHOT, whole, usize::MAX);
    packer.pack(whole);
    let mut out = packer.frame;
    out.push(END);
    let print = Print::of(&out);
    out.extend(print.0.to_be_bytes());
    out
}

pub(crate) fn decode_snapshot(bytes: &[u8]) -> Result<Delta, DecodeError> {
    // The header comes first, since a file of another kind or version is not a damaged one.
    let mut reader = Reader(bytes);
    match reader.header()? {
        SNAPSHOT => {}
        kind => return Err(DecodeError::Kind(kind)),
    }
    let (body, print) = reader.0.split_last_chunk().ok_or(DecodeError::Truncated)?;
    let written = &bytes[..bytes.len() - print.len()];
    if Print::of(written) != Print(u64::from_be_bytes(*print)) {
        return Err(DecodeError::DamagedSnapshot);
    }
    let Some((&END, spans)) = body.split_last() else {
        return Err(DecodeError::Truncated);
    };
    let whole = Reader(spans).delta()?;
    if whole.withholds() {
        return Err(DecodeError::NotCanonical("snapshot withholds a record"));
    }
    Ok(whole)
}

/// Reads a journal entry: one delta, of any length.
pub(crate) fn decode_entry(bytes: &[u8]) -> Result<Delta, DecodeError> {
    let mut reader = Reader(bytes);
    match reader.header()? {
        DELTA => reader.nonempty_delta(),
        kind => Err(DecodeError::Kind(kind)),
    }
}

/// Splits `delta` into frames of at most `max` bytes, each a delta in its own right.
pub(crate) fn encode_delta(delta: &Delta, max: usize) -> Vec<Vec<u8>> {
    // Splitting reserves room it may not need. A delta that fits one frame has only that
    // spelling, so try it whole first, unless its records alone are too long.
    let records: usize = delta.claims.values().map(Claim::encoded_len).sum();
    if records <= max {
        let whole = Packer::new(DELTA, delta, usize::MAX).finish(delta);
        if whole.iter().all(|frame| frame.len() <= max) {
            return whole;
        }
    }
    Packer::new(DELTA, delta, max).finish(delta)
}

pub(crate) fn beacon_len(beacon: &Beacon) -> Option<usize> {
    let context = beacon.seen.encoded_len().ok()?;
    Some(BEACON_OVERHEAD + context + beacon.live.len() * (VAR32 + 8))
}

pub(crate) fn encode_beacon(beacon: &Beacon) -> Vec<u8> {
    let mut out = header(BEACON);
    match beacon.whole {
        None => out.push(0),
        Some(print) => {
            out.push(1);
            out.extend(print.0.to_be_bytes());
        }
    }
    // Row and run counts are bounded by `Limits`, far below the frame's `u32` fields.
    let context = beacon
        .seen
        .encode_v1()
        .map_or_else(|_| Vec::new(), |f| f.into_bytes());
    put_len(&mut out, context.len());
    out.extend(context);
    for (&station, digest) in &beacon.live {
        put_var(&mut out, u64::from(station));
        out.extend(digest.to_be_bytes());
    }
    out
}

/// Builds the have-set of gap-free `floors` and the `above` runs without walking the floors.
///
/// Minerva constructs a floor in one step only from its canonical frame, so this writes one.
/// Rows must ascend by station; each run must start past its floor by more than one.
pub(crate) fn have_set(
    rows: &[(u32, u64, Vec<Run>)],
    budget: usize,
) -> Result<DotSet, HaveSetDecodeError> {
    let count = |len: usize| u32::try_from(len).unwrap_or(u32::MAX).to_be_bytes();
    let mut out = Vec::from([1]);
    out.extend(count(rows.len()));
    for (station, floor, above) in rows {
        out.extend(station.to_be_bytes());
        out.extend(floor.to_be_bytes());
        out.extend(count(above.len()));
        for run in above {
            out.extend(run.first().counter().to_be_bytes());
            out.extend((run.extent() + 1).to_be_bytes());
        }
    }
    DotSet::from_bytes_with_budget(&out, HaveSetDecodeBudget::new(budget))
}

/// Greedy frame packer. A span is cut just before the claim that would overflow its frame.
struct Packer {
    prefix: Vec<u8>,
    max: usize,
    done: Vec<Vec<u8>>,
    frame: Vec<u8>,
    claims: Vec<u8>,
    count: u64,
}

impl Packer {
    /// Every frame carries the delta's horizon, so each stands alone.
    fn new(kind: u8, delta: &Delta, max: usize) -> Self {
        let mut prefix = header(kind);
        prefix.extend(delta.horizon.to_bytes());
        Self {
            frame: prefix.clone(),
            prefix,
            max,
            done: Vec::new(),
            claims: Vec::new(),
            count: 0,
        }
    }

    fn pack(&mut self, delta: &Delta) {
        for run in delta.spans.as_slice() {
            self.make_room(0);
            let mut start = run.first();
            let mut next = start;
            for (&dot, claim) in delta.claims.range(run.range()) {
                let size = VAR64 + claim.encoded_len();
                if !self.fits(size) && (self.count > 0 || self.frame.len() > self.prefix.len()) {
                    if let Some(before) = Dot::from_parts(dot.station(), dot.counter() - 1)
                        .ok()
                        .and_then(|last| Run::new(start, last))
                    {
                        self.close(before);
                    }
                    self.flush();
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
    }

    const fn fits(&self, more: usize) -> bool {
        self.frame.len() + SPAN + self.claims.len() + more <= self.max
    }

    fn make_room(&mut self, more: usize) {
        if !self.fits(more) {
            self.flush();
        }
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

    fn finish(mut self, delta: &Delta) -> Vec<Vec<u8>> {
        self.pack(delta);
        self.flush();
        self.done
    }
}

fn put_var(out: &mut Vec<u8>, mut value: u64) {
    while value >= 0x80 {
        out.push(value as u8 | 0x80);
        value >>= 7;
    }
    out.push(value as u8);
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
    put_var(out, run.extent());
}

/// The grammar caps a name at 64 bytes, so its length is one byte.
fn put_name(out: &mut Vec<u8>, name: &str) {
    out.push(name.len() as u8);
    out.extend(name.as_bytes());
}

fn put_claim(out: &mut Vec<u8>, claim: &Claim) {
    match claim {
        Claim::Withheld(print) => {
            out.push(WITHHELD);
            out.extend(print.0.to_be_bytes());
        }
        Claim::Live(sealed) => put_record(out, sealed.record()),
    }
}

pub(crate) const WITHHELD_LEN: usize = 1 + 8;

pub(crate) fn put_record(out: &mut Vec<u8>, record: &Record) {
    match record {
        Record::Message(message) => {
            out.push(MESSAGE);
            out.extend(message.stamp.to_bytes());
            put_name(out, message.to.as_str());
            put_name(out, message.from.as_str());
            put_name(out, message.topic.as_str());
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
            for &run in mark.read.as_slice() {
                put_run(out, run);
            }
        }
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

    fn stamp(&mut self) -> Result<Kairos, DecodeError> {
        Kairos::from_bytes(&self.array::<KAIROS_WIRE_LEN>()?).map_err(|_| DecodeError::Stamp)
    }

    fn station(&mut self) -> Result<u32, DecodeError> {
        match u32::try_from(self.var()?) {
            Ok(0) | Err(_) => Err(DecodeError::NotCanonical("station outside 1..=u32::MAX")),
            Ok(station) => Ok(station),
        }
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

    fn name(&mut self) -> Result<&'a str, DecodeError> {
        let len = usize::from(self.byte()?);
        let raw = self.take(len)?;
        core::str::from_utf8(raw).map_err(|error| {
            let offset = error.valid_up_to();
            let byte = raw[offset];
            NameError::Byte { offset, byte }.into()
        })
    }

    fn address(&mut self) -> Result<Address, DecodeError> {
        Ok(Address::new(self.name()?)?)
    }

    fn topic(&mut self) -> Result<Topic, DecodeError> {
        Ok(Topic::new(self.name()?)?)
    }

    fn nonempty_delta(&mut self) -> Result<Delta, DecodeError> {
        match self.delta()? {
            delta if delta.is_empty() => Err(DecodeError::NotCanonical("empty delta")),
            delta => Ok(delta),
        }
    }

    fn delta(&mut self) -> Result<Delta, DecodeError> {
        let horizon = self.stamp()?;
        let (mut spans, mut claims) = (Runs::new(), BTreeMap::new());
        while !self.is_empty() {
            let run = self.run()?;
            if !spans.push_canonical(run) {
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
                let claim = self.claim(dot)?;
                let _ = claims.insert(dot, claim);
                next = succ(dot);
            }
        }
        let delta = Delta::new(spans, claims);
        if delta.horizon > horizon {
            return Err(DecodeError::NotCanonical("stamp past the horizon"));
        }
        Ok(delta.under(horizon))
    }

    fn claim(&mut self, dot: Dot) -> Result<Claim, DecodeError> {
        let start = self.0;
        let record = match self.byte()? {
            WITHHELD => return Ok(Claim::Withheld(Print(u64::from_be_bytes(self.array()?)))),
            MESSAGE => Record::Message(self.message(dot)?),
            TAG => Record::Tag(self.tag()?),
            READ => Record::Read(self.read_mark()?),
            _ => return Err(DecodeError::NotCanonical("unknown record kind")),
        };
        let bytes = &start[..start.len() - self.0.len()];
        Ok(Claim::Live(Arc::new(Sealed::from_canonical(record, bytes))))
    }

    fn message(&mut self, dot: Dot) -> Result<Message, DecodeError> {
        let stamp = self.stamp()?;
        if stamp.station_id() != dot.station() {
            return Err(DecodeError::NotCanonical("stamp from another station"));
        }
        let (to, from, topic) = (self.address()?, self.address()?, self.topic()?);
        let reply = match self.byte()? {
            0 => None,
            1 => Some(Reply {
                thread: ThreadId(self.earlier(dot)?),
                parent: self.earlier(dot)?,
            }),
            _ => return Err(DecodeError::NotCanonical("unknown reply flag")),
        };
        Ok(Message {
            stamp,
            to,
            from,
            topic,
            reply,
            body: Box::from(self.counted()?),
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

    fn tag(&mut self) -> Result<Tag, DecodeError> {
        Ok(Tag {
            owner: self.address()?,
            label: Label::new(self.name()?)?,
            subject: match self.byte()? {
                0 => Subject::Message(MessageId(self.dot()?)),
                1 => Subject::Thread(ThreadId(MessageId(self.dot()?))),
                2 => Subject::Topic(self.topic()?),
                _ => return Err(DecodeError::NotCanonical("unknown subject kind")),
            },
        })
    }

    fn read_mark(&mut self) -> Result<ReadMark, DecodeError> {
        let (reader, mailbox) = (self.address()?, self.address()?);
        let mut read = Runs::new();
        for _ in 0..self.var()? {
            if !read.push_canonical(self.run()?) {
                return Err(DecodeError::NotCanonical("read runs touch or descend"));
            }
        }
        Ok(ReadMark {
            reader,
            mailbox,
            read,
        })
    }

    fn beacon(&mut self, limits: &Limits) -> Result<Beacon, DecodeError> {
        let whole = match self.byte()? {
            0 => None,
            1 => Some(Print(u64::from_be_bytes(self.array()?))),
            _ => return Err(DecodeError::NotCanonical("unknown beacon flag")),
        };
        let max = limits.max_context_exceptions;
        let budget = HaveSetDecodeBudget::new(max);
        let refused = |error| match error {
            HaveSetDecodeError::RunTooLong { .. } => DecodeError::ContextExceptions { max },
            _ => DecodeError::Context,
        };
        let seen = DotSet::from_bytes_with_budget(self.counted()?, budget).map_err(refused)?;
        if whole.is_some() && seen.exceptions_len() > 0 {
            return Err(DecodeError::NotCanonical("crowded beacon keeps a gap"));
        }
        let mut beacon = Beacon {
            seen,
            live: BTreeMap::new(),
            whole,
        };
        while !self.is_empty() {
            let station = self.station()?;
            if beacon
                .live
                .last_key_value()
                .is_some_and(|(&last, _)| last >= station)
            {
                return Err(DecodeError::NotCanonical("beacon rows descend"));
            }
            let _ = beacon
                .live
                .insert(station, u64::from_be_bytes(self.array()?));
        }
        Ok(beacon)
    }
}
