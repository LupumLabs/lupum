//! Changes, snapshots and claims as bytes.
//!
//! A domain knows neither which object it belongs to nor what its records make up. Only the
//! frames say so.

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use super::{
    Canonical, Change, Claim, Digest, Dot, DotRuns, Fingerprint, Holdings, Run, Scope, Told,
};
use crate::envelope::{self, ENVELOPE_BYTES, Family, Kind, Tag, change_kind};
use crate::wire::{FrameError, FrameReader, FrameWriter};

const SCOPE_BYTES: usize = 16 + 16 + 8;
// Every body has two row counts.
const FRAMING_BYTES: usize = ENVELOPE_BYTES + SCOPE_BYTES + 4 + 4;
const RUN_BYTES: usize = 4 + 8 + 8;
const DIGEST_BYTES: usize = 4 + 8 + 8;

const WITHHELD: u8 = 0;
const LIVE: u8 = 1;
const WITHHELD_BYTES: usize = 4 + 8 + 1 + 8;
// Without the item.
const LIVE_BYTES: usize = 4 + 8 + 1 + 4;

/// Limits on one frame of a register, set or map.
///
/// They are part of what peers agree on, so give every replica of an object the same ones, and
/// none below what a replica may hold. They are not the receiver's
/// [`CollectionLimits`](crate::collections::CollectionLimits), which judge the merged state alone.
///
/// A change may have twice [`Self::max_runs`], and [`Self::max_live`] more. It tells what one
/// history has and another lacks, and the gaps of both cut that. Live dots that its receiver has
/// seen may be left out or told alone, and each can split a run in two.
///
/// The defaults are the hard maxima of the language bindings, and no default limit of a collection
/// or a domain is above them.
///
/// Later versions may add fields. Start from [`FrameLimits::default`] and set those that differ:
///
/// ```
/// use rhapsode::collections::FrameLimits;
///
/// let limits = FrameLimits::default().with_max_live(1_000).with_max_item_bytes(256);
/// assert_eq!((limits.max_live, limits.max_item_bytes), (1_000, 256));
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub struct FrameLimits {
    /// Stations that a frame names. A replica tells only of events that it has seen, so there are
    /// never more than it knows of.
    pub max_stations: usize,
    /// Runs of the history that a replica holds.
    pub max_runs: usize,
    /// Live records.
    pub max_live: usize,
    /// The encoding of one record. Only frames are held to this, so a replica can hold a longer
    /// one, which it can then never send.
    pub max_item_bytes: usize,
}

impl Default for FrameLimits {
    fn default() -> Self {
        Self {
            max_stations: 4_096,
            max_runs: 65_536,
            max_live: 16_384,
            max_item_bytes: 4_096,
        }
    }
}

impl FrameLimits {
    /// These limits with another [`Self::max_stations`].
    #[must_use]
    pub const fn with_max_stations(mut self, max_stations: usize) -> Self {
        self.max_stations = max_stations;
        self
    }

    /// These limits with another [`Self::max_runs`].
    #[must_use]
    pub const fn with_max_runs(mut self, max_runs: usize) -> Self {
        self.max_runs = max_runs;
        self
    }

    /// These limits with another [`Self::max_live`].
    #[must_use]
    pub const fn with_max_live(mut self, max_live: usize) -> Self {
        self.max_live = max_live;
        self
    }

    /// These limits with another [`Self::max_item_bytes`].
    #[must_use]
    pub const fn with_max_item_bytes(mut self, max_item_bytes: usize) -> Self {
        self.max_item_bytes = max_item_bytes;
        self
    }

    const NONE: Self = Self {
        max_stations: usize::MAX,
        max_runs: usize::MAX,
        max_live: usize::MAX,
        max_item_bytes: usize::MAX,
    };

    /// The length of the longest frame of any kind. Apply this limit before buffering an incoming
    /// frame.
    #[must_use]
    pub const fn max_bytes(self) -> usize {
        let change = self.frame_bytes(Kind::Change);
        let claim = self.frame_bytes(Kind::Claim);
        if change > claim { change } else { claim }
    }

    const fn change_runs(self) -> usize {
        let gaps = self.max_runs.saturating_mul(2);
        gaps.saturating_add(self.max_live)
    }

    /// The longest frame of this kind.
    const fn frame_bytes(self, kind: Kind) -> usize {
        let (runs, rows, width) = match kind {
            Kind::Change | Kind::Snapshot => {
                let live = LIVE_BYTES.saturating_add(self.max_item_bytes);
                let widest = if live > WITHHELD_BYTES {
                    live
                } else {
                    WITHHELD_BYTES
                };
                (self.change_runs(), self.max_live, widest)
            }
            Kind::Claim => (self.max_runs, self.max_stations, DIGEST_BYTES),
            // Nothing that has bounds has these.
            Kind::AbridgedClaim | Kind::Checkpoint => return usize::MAX,
        };
        FRAMING_BYTES
            .saturating_add(RUN_BYTES.saturating_mul(runs))
            .saturating_add(rows.saturating_mul(width))
    }
}

/// The frames of an application's own records, as every replica of a domain writes and reads them.
///
/// Registers, sets and maps [write their own](crate::collections#frames).
///
/// A decoder returns the [`Scope`] beside what the frame says. It cannot know whether that is the
/// caller's object, and does not fail if it is another, so compare the scope before using the
/// rest. A frame of another family, or of another kind than the one asked for, is
/// [`FrameError::Unexpected`].
///
/// An encoder holds its value to the same bounds and form as the decoder, so a host learns that
/// peers would refuse a frame before it commits or sends anything. Only the law of [`Canonical`]
/// is left to the decoder. An encoder stops at the first row or item that does not fit, so it
/// never builds more than the longest frame and one item.
///
/// The length is their only bound. A domain has [`DomainLimits`](super::DomainLimits) of its own,
/// so choose both, or it can hold a state whose snapshot no frame carries.
///
/// ```
/// use rhapsode::domain::{Domain, DomainLimits, Frames, Scope, Writer};
///
/// let frames = Frames::records(1 << 20);
/// let scope = Scope { object: 42, domain: 7, generation: 0 };
/// let limits = DomainLimits::default();
/// let (mut ada, mut bea) = (Domain::new(limits), Domain::new(limits));
/// ada.write(&Writer::assume_exclusive(1), b"draft".to_vec(), [])?.1.commit()?;
///
/// let asked = frames.encode_claim(scope, &bea.claim())?;
/// let (from, claim) = frames.decode_claim(&asked)?;
/// assert_eq!(from, scope);
/// let answer = frames.encode_change(scope, &ada.changes_since(&claim))?;
/// let (from, change) = frames.decode_change(&answer)?;
/// assert_eq!(from, scope);
/// bea.preview(&change)?.commit()?;
/// assert_eq!(bea, ada);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frames {
    family: Family,
    bounds: FrameLimits,
    max_bytes: usize,
}

impl Frames {
    /// Frames of any content up to this length. Apply the same limit before buffering an incoming
    /// frame.
    ///
    /// An [abridged claim](Claim::Abridged) takes at most 67 bytes, and 40 more for each station.
    #[must_use]
    pub const fn records(max_bytes: usize) -> Self {
        Self {
            family: Family::Records,
            bounds: FrameLimits::NONE,
            max_bytes,
        }
    }

    /// The frames of a collection.
    pub(crate) const fn bounded(family: Family, bounds: FrameLimits) -> Self {
        Self {
            family,
            bounds,
            max_bytes: bounds.max_bytes(),
        }
    }

    /// Encodes a change.
    ///
    /// # Errors
    ///
    /// [`FrameError::InvalidFormat`] if the frame would be too long, and
    /// [`FrameError::BufferUnavailable`].
    pub fn encode_change<V: Canonical>(
        &self,
        scope: Scope,
        change: &Change<V>,
    ) -> Result<Vec<u8>, FrameError> {
        self.encode(Kind::Change, scope, change)
    }

    /// Decodes one complete canonical change, or a snapshot as the change that it is.
    /// [`Domain::preview`](super::Domain::preview) holds it against a store.
    ///
    /// # Errors
    ///
    /// Any [`FrameError`] but [`FrameError::BufferUnavailable`] and [`FrameError::Invalid`].
    pub fn decode_change<V: Canonical>(
        &self,
        bytes: &[u8],
    ) -> Result<(Scope, Change<V>), FrameError> {
        self.decode(change_kind(bytes), bytes)
    }

    /// Encodes a [`Domain::snapshot`](super::Domain::snapshot).
    ///
    /// # Errors
    ///
    /// As for [`Self::encode_change`]. A change that [withholds](Told::Withheld) a record is no
    /// snapshot, and [`FrameError::InvalidFormat`] too.
    pub fn encode_snapshot<V: Canonical>(
        &self,
        scope: Scope,
        snapshot: &Change<V>,
    ) -> Result<Vec<u8>, FrameError> {
        self.encode(Kind::Snapshot, scope, snapshot)
    }

    /// Decodes one complete canonical snapshot. That it leaves nothing out is its sender's word.
    ///
    /// # Errors
    ///
    /// As for [`Self::decode_change`].
    pub fn decode_snapshot<V: Canonical>(
        &self,
        bytes: &[u8],
    ) -> Result<(Scope, Change<V>), FrameError> {
        self.decode(Kind::Snapshot, bytes)
    }

    /// Encodes a claim, exact or abridged.
    ///
    /// # Errors
    ///
    /// [`FrameError::InvalidFormat`] if the frame would be too long or no domain would make the
    /// claim, and [`FrameError::BufferUnavailable`].
    pub fn encode_claim(&self, scope: Scope, claim: &Claim) -> Result<Vec<u8>, FrameError> {
        match claim {
            Claim::Exact(holdings) => self.encode_holdings(scope, holdings, None),
            Claim::Abridged { part, whole } => self.encode_holdings(scope, part, Some(*whole)),
        }
    }

    /// Decodes one complete canonical claim, exact or abridged. Its truth remains a caller
    /// premise.
    ///
    /// # Errors
    ///
    /// As for [`Self::decode_change`].
    pub fn decode_claim(&self, bytes: &[u8]) -> Result<(Scope, Claim), FrameError> {
        let abridged = Ok(self.tag(Kind::AbridgedClaim));
        if Tag::read(&mut FrameReader(bytes)) == abridged {
            let (scope, mut frame) = self.open(bytes, Kind::AbridgedClaim)?;
            let whole = Fingerprint::from_bits(frame.u64()?);
            let part = self.holdings(frame, Kind::AbridgedClaim)?;
            Ok((scope, Claim::Abridged { part, whole }))
        } else {
            // This also names whatever is wrong with a frame of any other kind.
            let (scope, holdings) = self.decode_holdings(bytes)?;
            Ok((scope, Claim::Exact(holdings)))
        }
    }

    pub(crate) fn decode_holdings(&self, bytes: &[u8]) -> Result<(Scope, Holdings), FrameError> {
        let (scope, frame) = self.open(bytes, Kind::Claim)?;
        Ok((scope, self.holdings(frame, Kind::Claim)?))
    }

    const fn tag(&self, kind: Kind) -> Tag {
        let family = self.family;
        Tag { family, kind }
    }

    fn start_with(
        &self,
        kind: Kind,
        scope: Scope,
        reserve: usize,
    ) -> Result<FrameWriter, FrameError> {
        let frame = FrameWriter::with_capacity(reserve, self.max_bytes)?;
        let mut frame = self.tag(kind).write(frame, &scope.object.to_be_bytes())?;
        frame.bytes(&scope.domain.to_be_bytes())?;
        frame.u64(scope.generation)?;
        Ok(frame)
    }

    // Establishes the frame's kind, length and integrity before its body is read.
    fn open<'a>(
        &self,
        bytes: &'a [u8],
        kind: Kind,
    ) -> Result<(Scope, FrameReader<'a>), FrameError> {
        let mut frame = envelope::open(bytes, self.tag(kind), self.max_bytes, |tag| {
            // The bounds say nothing of another family.
            if tag.family == self.family {
                admit(bytes.len(), self.bounds.frame_bytes(tag.kind))?;
            }
            Ok(())
        })?;
        Ok((frame.scope()?, frame))
    }

    fn encode<V: Canonical>(
        &self,
        kind: Kind,
        scope: Scope,
        change: &Change<V>,
    ) -> Result<Vec<u8>, FrameError> {
        let spans = change.spans();
        admit(spans.station_count(), self.bounds.max_stations)?;
        admit(spans.run_count(), self.bounds.change_runs())?;
        admit(change.told().len(), self.bounds.max_live)?;
        let run_bytes = RUN_BYTES
            .checked_mul(spans.run_count())
            .ok_or(FrameError::InvalidFormat)?;
        const MIN_TOLD_BYTES: usize = if LIVE_BYTES < WITHHELD_BYTES {
            LIVE_BYTES
        } else {
            WITHHELD_BYTES
        };
        let min_told = MIN_TOLD_BYTES
            .checked_mul(change.told().len())
            .ok_or(FrameError::InvalidFormat)?;
        let min_bytes = FRAMING_BYTES
            .checked_add(run_bytes)
            .and_then(|n| n.checked_add(min_told))
            .ok_or(FrameError::InvalidFormat)?;
        let mut frame = self.start_with(kind, scope, min_bytes)?;
        self.write_runs(&mut frame, spans, self.bounds.change_runs())?;
        write_count(&mut frame, change.told().len(), self.bounds.max_live)?;
        let mut encoding = Vec::new();
        for (&dot, told) in change.told() {
            frame.dot(dot)?;
            match told {
                Told::Withheld(print) if kind == Kind::Change => {
                    frame.bytes(&[WITHHELD])?;
                    frame.u64(print.to_bits())?;
                }
                Told::Withheld(_) => return Err(FrameError::InvalidFormat),
                Told::Live(record) => {
                    encoding.clear();
                    record.encode(&mut encoding);
                    admit(encoding.len(), self.bounds.max_item_bytes)?;
                    frame.bytes(&[LIVE])?;
                    frame.field(&encoding)?;
                }
            }
        }
        frame.with_checksum()
    }

    fn decode<V: Canonical>(
        &self,
        kind: Kind,
        bytes: &[u8],
    ) -> Result<(Scope, Change<V>), FrameError> {
        let (scope, mut frame) = self.open(bytes, kind)?;
        self.scan_change(FrameReader(frame.0), kind)?;
        let spans = self.read_runs(&mut frame, self.bounds.change_runs())?;
        let mut told = BTreeMap::new();
        let mut encoding = Vec::new();
        for _ in 0..read_count(&mut frame, LIVE_BYTES, self.bounds.max_live)? {
            let dot = frame.dot()?;
            let [tag] = *frame.fixed()?;
            let said = match tag {
                WITHHELD if kind == Kind::Change => {
                    Told::Withheld(Fingerprint::from_bits(frame.u64()?))
                }
                LIVE => {
                    let item = frame.field()?;
                    admit(item.len(), self.bounds.max_item_bytes)?;
                    Told::Live(read_record(item, &mut encoding)?)
                }
                _ => return Err(FrameError::InvalidFormat),
            };
            append(&mut told, dot, said)?;
        }
        frame.finish()?;
        let change = Change::from_parts(spans, told).map_err(|_| FrameError::InvalidFormat)?;
        Ok((scope, change))
    }

    /// Zero-alloc structural preflight for changes and snapshots before decoding any records.
    fn scan_change(&self, mut frame: FrameReader<'_>, kind: Kind) -> Result<(), FrameError> {
        let spans_slice = self.scan_runs(&mut frame, self.bounds.change_runs(), false)?;
        let (span_rows, _) = spans_slice.as_chunks::<RUN_BYTES>();
        let mut span_idx = 0usize;
        let mut prev_dot: Option<Dot> = None;
        for _ in 0..read_count(&mut frame, LIVE_BYTES, self.bounds.max_live)? {
            let dot = frame.dot()?;
            if prev_dot.is_some_and(|prev| prev >= dot) {
                return Err(FrameError::InvalidFormat);
            }
            prev_dot = Some(dot);
            while let Some(row) = span_rows.get(span_idx) {
                let (station, _, last) = unpack_run(row);
                if (station, last) < (dot.station(), dot.counter()) {
                    span_idx += 1;
                } else {
                    break;
                }
            }
            let covered = span_rows.get(span_idx).is_some_and(|row| {
                let (station, first, _) = unpack_run(row);
                station == dot.station() && first <= dot.counter()
            });
            if !covered {
                return Err(FrameError::InvalidFormat);
            }
            let [tag] = *frame.fixed()?;
            match tag {
                WITHHELD if kind == Kind::Change => {
                    let _ = frame.u64()?;
                }
                LIVE => {
                    let item = frame.field()?;
                    admit(item.len(), self.bounds.max_item_bytes)?;
                }
                _ => return Err(FrameError::InvalidFormat),
            }
        }
        frame.finish()
    }

    /// Encodes an exact claim, or an abridged one, which starts with the fingerprint of the whole.
    pub(crate) fn encode_holdings(
        &self,
        scope: Scope,
        holdings: &Holdings,
        whole: Option<Fingerprint>,
    ) -> Result<Vec<u8>, FrameError> {
        let kind = match whole {
            None => Kind::Claim,
            Some(_) => Kind::AbridgedClaim,
        };
        let seen = holdings.seen();
        let digests = holdings.digests();
        admit(seen.station_count(), self.bounds.max_stations)?;
        admit(seen.run_count(), self.bounds.max_runs)?;
        admit(digests.len(), self.bounds.max_stations)?;
        let run_bytes = RUN_BYTES
            .checked_mul(seen.run_count())
            .ok_or(FrameError::InvalidFormat)?;
        let digest_bytes = DIGEST_BYTES
            .checked_mul(digests.len())
            .ok_or(FrameError::InvalidFormat)?;
        let total = FRAMING_BYTES
            .checked_add(usize::from(whole.is_some()) * size_of::<u64>())
            .and_then(|n| n.checked_add(run_bytes))
            .and_then(|n| n.checked_add(digest_bytes))
            .ok_or(FrameError::InvalidFormat)?;
        let mut frame = self.start_with(kind, scope, total)?;
        if let Some(whole) = whole {
            frame.u64(whole.to_bits())?;
        }
        self.write_runs(&mut frame, seen, self.bounds.max_runs)?;
        write_count(&mut frame, digests.len(), self.bounds.max_stations)?;
        for (&station, digest) in digests {
            frame.u32(station)?;
            frame.u64(digest.live())?;
            frame.u64(digest.sum())?;
        }
        // Last, so that a claim too long to send is not read through first.
        check_holdings(holdings, kind)?;
        frame.with_checksum()
    }

    // Reads the rest of a claim of either kind.
    fn holdings(&self, mut frame: FrameReader<'_>, kind: Kind) -> Result<Holdings, FrameError> {
        self.scan_holdings(FrameReader(frame.0), kind)?;
        let seen = self.read_runs(&mut frame, self.bounds.max_runs)?;
        let mut digests = BTreeMap::new();
        for _ in 0..read_count(&mut frame, DIGEST_BYTES, self.bounds.max_stations)? {
            let station = frame.u32()?;
            let (live, sum) = (frame.u64()?, frame.u64()?);
            append(&mut digests, station, Digest::new(live, sum))?;
        }
        frame.finish()?;
        let holdings = Holdings::from_parts(seen, digests);
        check_holdings(&holdings, kind)?;
        Ok(holdings)
    }

    /// Zero-alloc structural preflight for exact and abridged claims.
    fn scan_holdings(&self, mut frame: FrameReader<'_>, kind: Kind) -> Result<(), FrameError> {
        let seen_slice = self.scan_runs(
            &mut frame,
            self.bounds.max_runs,
            kind == Kind::AbridgedClaim,
        )?;
        let (seen_rows, _) = seen_slice.as_chunks::<RUN_BYTES>();
        let mut seen_idx = 0usize;
        let mut prev_station: Option<u32> = None;
        for _ in 0..read_count(&mut frame, DIGEST_BYTES, self.bounds.max_stations)? {
            let station = frame.u32()?;
            let (live, _sum) = (frame.u64()?, frame.u64()?);
            if prev_station.is_some_and(|prev| prev >= station) {
                return Err(FrameError::InvalidFormat);
            }
            prev_station = Some(station);
            while let Some(row) = seen_rows.get(seen_idx) {
                if unpack_run(row).0 < station {
                    seen_idx += 1;
                } else {
                    break;
                }
            }
            let mut dots = 0u64;
            while let Some(row) = seen_rows.get(seen_idx) {
                let (row_station, first, last) = unpack_run(row);
                if row_station != station {
                    break;
                }
                dots += last - first + 1;
                seen_idx += 1;
            }
            if !(1..=dots).contains(&live) {
                return Err(FrameError::InvalidFormat);
            }
        }
        frame.finish()
    }

    fn scan_runs<'a>(
        &self,
        frame: &mut FrameReader<'a>,
        max: usize,
        from_one: bool,
    ) -> Result<&'a [u8], FrameError> {
        let count = read_count(frame, RUN_BYTES, max)?;
        let slice = &frame.0[..count * RUN_BYTES];
        let mut prev_last: Option<Dot> = None;
        let mut stations = 0usize;
        for _ in 0..count {
            let first = frame.dot()?;
            let last = Dot::from_parts(first.station(), frame.u64()?).ok();
            let run = last
                .and_then(|last| Run::new(first, last))
                .ok_or(FrameError::InvalidFormat)?;
            let same_station = prev_last.is_some_and(|prev| prev.station() == run.station());
            let follows = prev_last.is_none_or(|prev| {
                if same_station {
                    prev.counter() < run.first().counter() - 1
                } else {
                    prev.station() < run.station()
                }
            });
            if !follows || (from_one && run.first().counter() != 1) {
                return Err(FrameError::InvalidFormat);
            }
            if !same_station {
                stations += 1;
                admit(stations, self.bounds.max_stations)?;
            }
            prev_last = Some(run.last());
        }
        Ok(slice)
    }

    fn write_runs(
        &self,
        frame: &mut FrameWriter,
        runs: &DotRuns,
        max: usize,
    ) -> Result<(), FrameError> {
        admit(runs.station_count(), self.bounds.max_stations)?;
        write_count(frame, runs.run_count(), max)?;
        for run in runs.runs() {
            frame.dot(run.first())?;
            frame.u64(run.last().counter())?;
        }
        Ok(())
    }

    fn read_runs(&self, frame: &mut FrameReader<'_>, max: usize) -> Result<DotRuns, FrameError> {
        let mut runs = DotRuns::new();
        for _ in 0..read_count(frame, RUN_BYTES, max)? {
            let first = frame.dot()?;
            let last = Dot::from_parts(first.station(), frame.u64()?).ok();
            let run = last.and_then(|last| Run::new(first, last));
            if !run.is_some_and(|run| runs.push(run)) {
                return Err(FrameError::InvalidFormat);
            }
            // Not declared anywhere, so they are counted as they come.
            admit(runs.station_count(), self.bounds.max_stations)?;
        }
        Ok(runs)
    }
}

fn unpack_run(row: &[u8; RUN_BYTES]) -> (u32, u64, u64) {
    let station = u32::from_be_bytes([row[0], row[1], row[2], row[3]]);
    let first = u64::from_be_bytes([
        row[4], row[5], row[6], row[7], row[8], row[9], row[10], row[11],
    ]);
    let last = u64::from_be_bytes([
        row[12], row[13], row[14], row[15], row[16], row[17], row[18], row[19],
    ]);
    (station, first, last)
}

fn admit(count: usize, max: usize) -> Result<(), FrameError> {
    if count > max {
        return Err(FrameError::InvalidFormat);
    }
    Ok(())
}

/// Holds a claim to what a domain can say of itself.
fn check_holdings(holdings: &Holdings, kind: Kind) -> Result<(), FrameError> {
    let seen = holdings.seen();
    let sound = holdings.digests().iter().all(|(&station, digest)| {
        let dots = seen.runs_of(station).map(Run::width).sum::<u64>();
        (1..=dots).contains(&digest.live())
    });
    // Runs of one station never overlap, so this also leaves one for each.
    let from_one = |run: Run| run.first().counter() == 1;
    let fits = kind != Kind::AbridgedClaim || seen.runs().all(from_one);
    if sound && fits {
        Ok(())
    } else {
        Err(FrameError::InvalidFormat)
    }
}

fn write_count(frame: &mut FrameWriter, count: usize, max: usize) -> Result<(), FrameError> {
    admit(count, max)?;
    frame.length(count)
}

fn read_count(
    frame: &mut FrameReader<'_>,
    min_width: usize,
    max: usize,
) -> Result<usize, FrameError> {
    let count = frame.count(min_width)?;
    admit(count, max)?;
    Ok(count)
}

/// Takes a record from the one encoding that it has.
///
/// Two encodings can share a fingerprint, so neither check stands in for the other.
fn read_record<V: Canonical>(item: &[u8], encoding: &mut Vec<u8>) -> Result<V, FrameError> {
    let record = V::decode(item).ok_or(FrameError::InvalidFormat)?;
    encoding.clear();
    record.encode(encoding);
    if encoding.as_slice() != item || record.fingerprint() != Fingerprint::of(item) {
        return Err(FrameError::InvalidFormat);
    }
    Ok(record)
}

/// Adds a row that must come after all others.
fn append<K: Ord, T>(rows: &mut BTreeMap<K, T>, key: K, row: T) -> Result<(), FrameError> {
    if rows.last_key_value().is_some_and(|(last, _)| *last >= key) {
        return Err(FrameError::InvalidFormat);
    }
    rows.insert(key, row);
    Ok(())
}
