//! What the causal store means to a board.
//!
//! The store is `rhapsody`'s [`Domain`], a map from dots to `unseen < live < gone`. Each dot climbs
//! that chain and never descends, and joining two stores is the pointwise maximum. Commutativity,
//! associativity, idempotence, and non-resurrection all follow from that. The domain also finds
//! conflicts, bounds the history, and joins and splits changes.
//!
//! No other module of this crate merges. What is fora's own is here: which records are admitted, what
//! a refusal by the domain means, the horizon of joined deltas, and the [`fold`] behind a glance.
//! `docs/design.adoc` states what a board needs of a store.

use alloc::collections::BTreeMap;
use alloc::sync::Arc;
use alloc::vec::Vec;
#[cfg(test)]
use core::mem;
use core::ops::{Deref, DerefMut};

use minerva::metis::Dot;
use rhapsody::domain::{
    self, Change, Domain, DomainError, DomainLimits, DotRuns, Effect, Fingerprint, Ready,
    Record as _, Run, Writer,
};
#[cfg(test)]
use rhapsody::domain::{Atom, Told};

use crate::delta::{Delta, dawn};
use crate::id::{BoardId, MessageId};
use crate::limits::{Limit, Limits, Refusal};
use crate::record::{Record, Sealed};
#[cfg(test)]
use crate::wire::Said;
use crate::wire::{self, DecodeError, RawClaim, RawEvent};

/// The exact effect a change would have, computed before anything moves. It borrows its store, so it
/// can commit to no other, and dropping it leaves no trace.
pub(crate) type Preview<'a> = domain::Preview<'a, Arc<Sealed>>;

/// A staged preview tied to [`Causal`]'s incremental digests so no commit can bypass updating them.
pub(crate) struct Staged<'a> {
    inner: Preview<'a>,
    seen_runs_digest: &'a mut u128,
    live_digest: &'a mut u128,
}

impl<'a> Deref for Staged<'a> {
    type Target = Preview<'a>;

    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

impl DerefMut for Staged<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.inner
    }
}

impl<'a> Staged<'a> {
    pub(crate) fn ready(self) -> Result<Settled<'a>, DomainError> {
        Ok(Settled {
            inner: self.inner.ready()?,
            seen_runs_digest: self.seen_runs_digest,
            live_digest: self.live_digest,
        })
    }

    #[cfg(test)]
    pub(crate) fn commit(self) -> Result<Effect<Arc<Sealed>>, DomainError> {
        Ok(self.ready()?.commit())
    }
}

/// A change that nothing refuses any more.
pub(crate) struct Settled<'a> {
    inner: Ready<'a, Arc<Sealed>>,
    seen_runs_digest: &'a mut u128,
    live_digest: &'a mut u128,
}

impl<'a> Deref for Settled<'a> {
    type Target = Preview<'a>;

    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

impl Settled<'_> {
    pub(crate) fn commit(self) -> Effect<Arc<Sealed>> {
        let mut seen_delta = 0u128;
        for run in self.inner.learned().runs() {
            seen_delta = seen_delta.wrapping_add(run_digest(run));
        }
        let mut live_add = 0u128;
        for (dot, sealed) in self.inner.added() {
            live_add = live_add.wrapping_add(live_digest(dot, sealed));
        }
        let mut live_sub = 0u128;
        for (dot, sealed) in self.inner.removed() {
            live_sub = live_sub.wrapping_add(live_digest(dot, sealed));
        }
        let effect = self.inner.commit();
        *self.seen_runs_digest = self.seen_runs_digest.wrapping_add(seen_delta);
        *self.live_digest = self
            .live_digest
            .wrapping_add(live_add)
            .wrapping_sub(live_sub);
        effect
    }
}

const BOUNDARY_TAG_LO: u64 = 0x626e_6472_5f6c_0001;
const BOUNDARY_TAG_HI: u64 = 0x626e_6472_5f68_0002;
const LIVE_TAG_LO: u64 = 0x6c69_7665_5f6c_0003;
const LIVE_TAG_HI: u64 = 0x6c69_7665_5f68_0004;

fn mix128(tag_lo: u64, tag_hi: u64, a: u64, b: u64, c: u64) -> u128 {
    let lo = Fingerprint::of([tag_lo, a, b, c].map(u64::to_le_bytes).as_flattened()).to_bits();
    let hi = Fingerprint::of([tag_hi, a, b, c].map(u64::to_le_bytes).as_flattened()).to_bits();
    u128::from(lo) | (u128::from(hi) << 64)
}

fn boundary_hash(station: u32, boundary: u128) -> u128 {
    mix128(
        BOUNDARY_TAG_LO,
        BOUNDARY_TAG_HI,
        u64::from(station),
        boundary as u64,
        (boundary >> 64) as u64,
    )
}

/// Order-independent telescoping contribution of `run` (`H(station, first) - H(station, last + 1)`).
///
/// Adjacent disjoint runs cancel at their shared boundary, so summing over any disjoint partition
/// of `seen` yields the exact same digest as summing over its canonical maximal runs.
pub(crate) fn run_digest(run: Run) -> u128 {
    let start = u128::from(run.first().counter());
    let end = u128::from(run.last().counter()) + 1;
    boundary_hash(run.station(), start).wrapping_sub(boundary_hash(run.station(), end))
}

pub(crate) fn live_digest(dot: Dot, sealed: &Sealed) -> u128 {
    mix128(
        LIVE_TAG_LO,
        LIVE_TAG_HI,
        u64::from(dot.station()),
        dot.counter(),
        sealed.fingerprint().to_bits(),
    )
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Causal {
    domain: Domain<Arc<Sealed>>,
    seen_runs_digest: u128,
    live_digest: u128,
}

impl Causal {
    pub(crate) fn new(limits: &Limits) -> Self {
        // The index counts gaps, and what is live, each kind by itself.
        let mut history = DomainLimits::UNBOUNDED;
        history.max_stations = limits.max_stations;
        Self {
            domain: Domain::new(history),
            seen_runs_digest: 0,
            live_digest: 0,
        }
    }

    pub(crate) fn live(&self) -> impl Iterator<Item = (Dot, &Arc<Sealed>)> {
        self.domain.live()
    }

    /// What is live of `dots`.
    pub(crate) fn live_in(&self, dots: &DotRuns) -> impl Iterator<Item = Dot> {
        self.domain.live_in(dots).map(|(dot, _)| dot)
    }

    pub(crate) fn live_len(&self) -> usize {
        self.domain.live_len()
    }

    pub(crate) fn get(&self, dot: Dot) -> Option<&Arc<Sealed>> {
        self.domain.get(dot)
    }

    pub(crate) const fn seen(&self) -> &DotRuns {
        self.domain.seen()
    }

    /// Whole-board summary `(run_count, live_count, whole_digest)` maintained incrementally in O(1).
    pub(crate) fn whole_summary(&self) -> (u64, u64, [u8; 16]) {
        (
            self.seen().run_count() as u64,
            self.live_len() as u64,
            self.seen_runs_digest
                .wrapping_add(self.live_digest)
                .to_le_bytes(),
        )
    }

    pub(crate) fn snapshot_change(&self) -> Change<Arc<Sealed>> {
        self.domain.snapshot()
    }

    /// Previews a delta.
    pub(crate) fn weigh(&mut self, delta: &Delta, limits: &Limits) -> Result<Staged<'_>, Refusal> {
        let preview = self.domain.preview(&delta.change).map_err(refused)?;
        let mut added = preview.added();
        added.try_for_each(|(_, sealed)| admit(sealed, limits))?;
        drop(added);
        Ok(Staged {
            inner: preview,
            seen_runs_digest: &mut self.seen_runs_digest,
            live_digest: &mut self.live_digest,
        })
    }

    /// The first write of `station` that is live here and that `delta` tells of otherwise.
    pub(crate) fn disputed(&self, delta: &Delta, station: u32) -> Option<Dot> {
        let mut conflicts = self.domain.conflicts(&delta.change);
        conflicts.find(|dot| dot.station() == station)
    }

    /// Previews the next write of `station`, which replaces others.
    pub(crate) fn write(
        &mut self,
        station: u32,
        record: Record,
        replaced: impl IntoIterator<Item = Dot>,
        limits: &Limits,
    ) -> Result<(Dot, Staged<'_>), Refusal> {
        let writer = Writer::assume_exclusive(station);
        let sealed = Arc::new(Sealed::new(record));
        let (dot, preview) = self
            .domain
            .write(&writer, Arc::clone(&sealed), replaced)
            .map_err(refused)?;
        admit(&sealed, limits)?;
        Ok((
            dot,
            Staged {
                inner: preview,
                seen_runs_digest: &mut self.seen_runs_digest,
                live_digest: &mut self.live_digest,
            },
        ))
    }

    /// Previews removals.
    pub(crate) fn retire(
        &mut self,
        gone: impl IntoIterator<Item = Dot>,
    ) -> Result<Staged<'_>, Refusal> {
        let preview = self.domain.retire(gone).map_err(refused)?;
        Ok(Staged {
            inner: preview,
            seen_runs_digest: &mut self.seen_runs_digest,
            live_digest: &mut self.live_digest,
        })
    }
}

/// What a refusal by the domain means to a board.
pub(crate) fn refused(error: DomainError) -> Refusal {
    match error {
        DomainError::Conflict { dot } => Refusal::Conflict(dot),
        DomainError::Unseen { dot } => Refusal::Unknown(MessageId(dot)),
        // The domain bounds nothing else for a board.
        DomainError::LimitExceeded { limit, .. } => Refusal::Limit {
            limit: Limit::Stations,
            max: limit,
        },
        // The counters, or what only a later version could run out of.
        _ => Refusal::Exhausted,
    }
}

/// The join of deltas, dot by dot: `unsaid < withheld < live < gone`.
///
/// Absorbing a delta takes each dot to the maximum of what it was and what is said of it, so
/// taking the maximum of what is said first comes to the same.
pub(crate) fn join(board_id: BoardId, parts: Vec<Delta>) -> Result<Delta, Refusal> {
    for part in &parts {
        if part.board_id != board_id {
            return Err(Refusal::WrongBoard {
                expected: board_id,
                actual: part.board_id,
            });
        }
    }
    if parts.is_empty() {
        return Ok(Delta::empty(board_id));
    }
    let horizon = parts.iter().map(|part| part.horizon).max();
    let change = Change::join(parts.into_iter().map(|part| part.change)).map_err(refused)?;
    Ok(Delta::new(board_id, change).under(horizon.unwrap_or_else(dawn)))
}

/// Two-layer overlay of journal mutations over a validated snapshot slice.
///
/// `live` holds only live message and read-mark wire slices introduced by the journal at dots that
/// were unseen in the snapshot. `retired` holds every dot retired by any journal entry.
#[derive(Clone, Debug)]
pub(crate) struct RawOverlay<'a> {
    pub(crate) spans: &'a [u8],
    pub(crate) live: BTreeMap<Dot, &'a [u8]>,
    pub(crate) retired: DotRuns,
}

/// Validates `snapshot` and folds only `entries` into a compact [`RawOverlay`] without allocating
/// a map over `snapshot`'s records.
///
/// Preserves exact equivalence and error precedence with [`fold`]: snapshot decode errors take
/// precedence over journal decode errors, any dot retired by either layer is gone, snapshot
/// records win over later colliding journal claims at the same dot, and withheld claims neither
/// add nor retire.
pub(crate) fn fold_overlay<'a>(
    board_id: BoardId,
    snapshot: &'a [u8],
    entries: impl IntoIterator<Item = &'a [u8]>,
) -> Result<RawOverlay<'a>, DecodeError> {
    let spans = wire::snapshot_body(board_id, snapshot)?;
    let mut folder = Folder::new();
    for entry in entries {
        if let Err(err) = wire::stream_entry(board_id, entry, |event| folder.handle(event)) {
            // Preserve snapshot-before-journal error precedence when both are malformed.
            let _ = wire::stream_snapshot_spans(spans, |_| {})?;
            return Err(err);
        }
    }
    let mut live = folder.standing;
    let mut bounds = live
        .first_key_value()
        .zip(live.last_key_value())
        .map(|((&lo, _), (&hi, _))| (lo, hi));
    let _ = wire::stream_snapshot_spans(spans, |event| {
        if let RawEvent::Span(run) = event
            && let Some((lo, hi)) = bounds
            && run.last() >= lo
            && run.first() <= hi
        {
            live.extract_if(run.first()..=run.last(), |_, _| true)
                .for_each(drop);
            bounds = live
                .first_key_value()
                .zip(live.last_key_value())
                .map(|((&lo, _), (&hi, _))| (lo, hi));
        }
    })?;
    Ok(RawOverlay {
        spans,
        live,
        retired: folder.retired,
    })
}

/// Folds `entries` over an already-validated snapshot inner slice without re-hashing or
/// re-validating `spans`, preserving exact overlay semantics.
pub(crate) fn fold_overlay_validated<'a>(
    board_id: BoardId,
    spans: &'a [u8],
    entries: impl IntoIterator<Item = &'a [u8]>,
) -> Result<RawOverlay<'a>, DecodeError> {
    let mut folder = Folder::new();
    for entry in entries {
        let _ = wire::stream_entry(board_id, entry, |event| folder.handle(event))?;
    }
    let mut live = folder.standing;
    let mut bounds = live
        .first_key_value()
        .zip(live.last_key_value())
        .map(|((&lo, _), (&hi, _))| (lo, hi));
    if bounds.is_some() {
        wire::scan_validated_snapshot_spans(spans, |run| {
            if let Some((lo, hi)) = bounds
                && run.last() >= lo
                && run.first() <= hi
            {
                live.extract_if(run.first()..=run.last(), |_, _| true)
                    .for_each(drop);
                bounds = live
                    .first_key_value()
                    .zip(live.last_key_value())
                    .map(|((&lo, _), (&hi, _))| (lo, hi));
            }
        });
    }
    Ok(RawOverlay {
        spans,
        live,
        retired: folder.retired,
    })
}

struct Folder<'a> {
    seen: DotRuns,
    retired: DotRuns,
    standing: BTreeMap<Dot, &'a [u8]>,
    span: Option<Run>,
    cursor: Option<Dot>,
    seen_start: Option<Dot>,
}

impl<'a> Folder<'a> {
    fn new() -> Self {
        Self {
            seen: DotRuns::new(),
            retired: DotRuns::new(),
            standing: BTreeMap::new(),
            span: None,
            cursor: None,
            seen_start: None,
        }
    }

    fn handle(&mut self, event: RawEvent<'a>) {
        match event {
            RawEvent::Span(run) => self.begin_span(run),
            RawEvent::Claim(dot, claim) => self.claim(dot, claim),
            RawEvent::SpanEnd => self.end_span(),
        }
    }

    fn begin_span(&mut self, run: Run) {
        self.span = Some(run);
        self.cursor = Some(run.first());
        self.seen_start = Some(run.first());
    }

    fn claim(&mut self, dot: Dot, claim: RawClaim<'a>) {
        if let Some(from) = self.cursor
            && from < dot
        {
            if let Some(gone) = wire::up_to(from, dot) {
                self.retired.insert(gone);
            }
            if !self.standing.is_empty() {
                self.standing
                    .extract_if(from..dot, |_, _| true)
                    .for_each(drop);
            }
        }
        match claim {
            RawClaim::Withheld => {
                if let Some(start) = self.seen_start
                    && let Some(before) = wire::up_to(start, dot)
                {
                    self.seen.insert(before);
                }
                self.seen_start = next_dot(dot);
            }
            RawClaim::Message { bytes, .. } | RawClaim::Read { bytes, .. } => {
                if !self.seen.contains(dot) {
                    let _ = self.standing.insert(dot, bytes);
                }
            }
            RawClaim::Tag { .. } => {}
        }
        self.cursor = next_dot(dot);
    }

    fn end_span(&mut self) {
        let Some(run) = self.span.take() else { return };
        if let Some(from) = self.cursor.take()
            && from <= run.last()
        {
            if let Some(gone) = Run::new(from, run.last()) {
                self.retired.insert(gone);
            }
            if !self.standing.is_empty() {
                self.standing
                    .extract_if(from..=run.last(), |_, _| true)
                    .for_each(drop);
            }
        }
        if let Some(start) = self.seen_start.take()
            && let Some(tail) = Run::new(start, run.last())
        {
            self.seen.insert(tail);
        }
    }
}

fn next_dot(dot: Dot) -> Option<Dot> {
    let counter = dot.counter_nonzero().checked_add(1)?;
    Some(Dot::new(dot.station(), counter))
}

#[cfg(test)]
/// The messages and read marks that absorbing `entries` in order over `snapshot` would leave live,
/// without a store. Each entry is let go before the next is asked for.
///
/// What any part retires is gone, whatever the order. Otherwise the first record under a dot
/// stands: a store takes in another only once the first is gone, and then ignores it. A withheld
/// claim says nothing. Parts that a store would refuse are not noticed.
///
/// A label can stand here that a board has dropped with its message. It keeps its dot, as on the
/// board, so no later record can pass for live there. Do not read labels from this.
pub(crate) fn fold<V>(
    snapshot: Change<V>,
    entries: impl IntoIterator<Item = Result<Said<V>, DecodeError>>,
) -> Result<BTreeMap<Dot, Told<V>>, DecodeError> {
    // Whatever was seen and does not stand is gone. A snapshot withholds nothing.
    let (mut seen, mut standing) = snapshot.into_parts();
    for entry in entries {
        let (entry, _) = entry?;
        for atom in entry.atoms() {
            if let Atom::Gone(run) = atom {
                let dead = standing.extract_if(run.first()..=run.last(), |_, _| true);
                dead.for_each(drop);
            }
        }
        let (mut spans, told) = entry.into_parts();
        let mut unlearned = DotRuns::new();
        for (dot, claim) in told {
            match claim {
                Told::Withheld(_) => unlearned.insert(dot.into()),
                Told::Live(_) if seen.contains(dot) => {}
                Told::Live(_) => {
                    let _ = standing.insert(dot, claim);
                }
            }
        }
        if !unlearned.is_empty() {
            spans = spans.difference(&unlearned);
        }
        // Merging copies what it adds, so add the smaller. One long entry then costs no second one.
        if seen.run_count() < spans.run_count() {
            mem::swap(&mut seen, &mut spans);
        }
        seen.extend(&spans);
    }
    Ok(standing)
}

/// Checks the ceilings one record can cross alone.
fn admit(sealed: &Sealed, limits: &Limits) -> Result<(), Refusal> {
    match sealed.record() {
        Record::Message(message) => Refusal::unless(
            Limit::PayloadBytes,
            message.body.len(),
            limits.max_payload_bytes,
        )?,
        Record::Read(mark) => {
            Refusal::unless(Limit::ReadRuns, mark.read.len(), limits.max_read_runs)?;
        }
        Record::Tag(_) => {}
    }
    Refusal::unless(
        Limit::FrameBytes,
        sealed.encoded_len().saturating_add(wire::RECORD_OVERHEAD),
        limits.max_frame_bytes,
    )
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeSet;
    use alloc::rc::Rc;
    use alloc::vec;

    use minerva::kairos::Kairos;
    use minerva::metis::{DotFun, DotSet, Dotted};
    use proptest::prelude::*;
    use rhapsody::domain::{Fingerprint, Run};

    use core::iter;

    use super::*;
    use crate::beacon::{Beacon, Row};
    use crate::delta::Claim;
    use crate::name::{Address, Topic};
    use crate::record::Message;
    use crate::wire::Frame;

    /// These are live, and the rest of the spans gone.
    fn says(spans: &DotRuns, claims: impl IntoIterator<Item = (Dot, Claim)>) -> Delta {
        let change = Change::from_parts(spans.clone(), claims.into_iter().collect());
        Delta::new(BoardId::ZERO, change.unwrap())
    }

    fn wrote(dot: Dot) -> Delta {
        says(&DotRuns::from_iter([dot]), [(dot, Told::Live(record(dot)))])
    }

    fn removed(first: Dot, last: Dot) -> Delta {
        says(&DotRuns::from_iter([Run::new(first, last).unwrap()]), [])
    }

    /// The record every honest replica holds under `dot`.
    fn record(dot: Dot) -> Arc<Sealed> {
        message(dot, &[])
    }

    fn message(dot: Dot, body: &[u8]) -> Arc<Sealed> {
        Arc::new(Sealed::new(Record::Message(Message {
            stamp: Kairos::new(dot.counter(), 0, dot.station(), 0u16),
            to: Address::new("a").unwrap(),
            from: Address::new("b").unwrap(),
            topic: Topic::new("t").unwrap(),
            kind: 0,
            reply: None,
            body: body.into(),
        })))
    }

    type Reference = Dotted<DotFun<Arc<Sealed>>>;

    /// One claim per dot, spelled both as a fora delta and as Minerva's causal pair.
    fn claims() -> impl Strategy<Value = (Delta, Reference)> {
        prop::collection::btree_map((1u32..4, 1u64..12), any::<bool>(), 0..12).prop_map(|raw| {
            let (mut spans, mut claims) = (DotRuns::new(), Vec::new());
            let (mut store, mut context) = (DotFun::new(), DotSet::new());
            for ((station, counter), live) in raw {
                let dot = Dot::from_parts(station, counter).unwrap();
                let _ = context.insert(dot);
                spans.insert(dot.into());
                if live {
                    assert!(store.insert(dot, record(dot)));
                    claims.push((dot, Told::Live(record(dot))));
                }
            }
            let pair = Dotted::try_new(store, context).unwrap();
            (says(&spans, claims), pair)
        })
    }

    fn agree(causal: &Causal, reference: &Reference) -> bool {
        causal.live().eq(reference.store().iter())
            && DotRuns::try_from(reference.context()).as_ref() == Ok(causal.seen())
    }

    fn empty() -> Causal {
        Causal::new(&Limits::default())
    }

    /// The whole store as one delta.
    fn whole(store: &Causal) -> Delta {
        Delta::new(BoardId::ZERO, store.snapshot_change())
    }

    fn absorb(causal: &mut Causal, delta: &Delta) {
        let preview = causal.weigh(delta, &Limits::default()).unwrap();
        let _ = preview.commit().unwrap();
    }

    fn joined(one: &Causal, other: &Causal) -> Causal {
        let mut both = one.clone();
        absorb(&mut both, &whole(other));
        both
    }

    /// What peers of the default limits say.
    fn beacon(store: &Causal) -> Beacon {
        store.beacon(BoardId::ZERO, Limits::default().max_frame_bytes)
    }

    fn heard(beacon: &Beacon, max: usize) -> Beacon {
        let limits = Limits {
            max_frame_bytes: max,
            ..Limits::default()
        };
        match Frame::decode(BoardId::ZERO, &beacon.encode(), &limits) {
            Ok(Frame::Beacon(heard)) => heard,
            other => panic!("expected a beacon, got {other:?}"),
        }
    }

    fn blank(from: Dot) -> Row {
        Row {
            from,
            is_listed: false,
            live: 0,
            print: Fingerprint::from_bits(0),
        }
    }

    /// A beacon of `store` with rows at any dots, which lists the runs of any.
    fn cut_anywhere(store: &Causal, cuts: &BTreeSet<Dot>, lists: u16) -> Beacon {
        // Nothing may have been seen before the first.
        let first = store.seen().runs().next().map(|run| run.first());
        let cuts: BTreeSet<_> = first.into_iter().chain(cuts.iter().copied()).collect();
        let blank: Vec<_> = cuts.into_iter().map(blank).collect();
        let (mut listed, mut rows) = (DotRuns::new(), Vec::new());
        for (at, (row, part)) in store.parts(&blank).enumerate() {
            let Some(row) = row else { continue };
            let row = part.row(row.from, lists >> at & 1 == 1);
            if row.is_listed {
                listed.extend(&part.seen());
            }
            rows.push(row);
        }
        let (total_runs, total_live, whole_digest) = store.whole_summary();
        Beacon::new(
            BoardId::ZERO,
            total_runs,
            total_live,
            whole_digest,
            listed,
            rows,
        )
        .unwrap()
    }

    fn cuts() -> impl Strategy<Value = BTreeSet<Dot>> {
        let dot = (1u32..5, 1u64..13).prop_map(|(station, n)| Dot::from_parts(station, n).unwrap());
        prop::collection::btree_set(dot, 0..9)
    }

    fn store(history: &[(Delta, Reference)]) -> Causal {
        let mut store = empty();
        history
            .iter()
            .for_each(|(delta, _)| absorb(&mut store, delta));
        store
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(2_000))]

        /// The receiver relies on no rule by which the sender chose its rows.
        #[test]
        fn any_cuts_will_do(
            shared in prop::collection::vec(claims(), 0..4),
            ours in prop::collection::vec(claims(), 0..3),
            theirs in prop::collection::vec(claims(), 0..3),
            other in prop::collection::vec(claims(), 0..3),
            cuts in cuts(),
            lists: u16,
        ) {
            let store = |more: &[_]| store(&[&shared[..], more].concat());
            let (us, mut peer, mut other) = (store(&ours), store(&theirs), store(&other));
            let beacon = cut_anywhere(&peer, &cuts, lists);
            prop_assert_eq!(&heard(&beacon, 8_192), &beacon);
            let both = joined(&us, &peer);
            let owed = us.owed(BoardId::ZERO, &beacon).unwrap();
            let is_behind = us.is_behind(BoardId::ZERO, &beacon).unwrap();
            prop_assert!(is_behind || both == us);
            prop_assert!(!(is_behind && owed.is_empty()) || both != us);
            prop_assert!(us != peer || (owed.is_empty() && !is_behind));
            absorb(&mut peer, &owed);
            prop_assert_eq!(&peer, &both);

            // It says nothing false, so whoever hears it is brought no further than this store.
            let most = joined(&other, &us);
            absorb(&mut other, &owed);
            prop_assert_eq!(joined(&other, &us), most);
        }

        /// So every dot seen lies in one row, and a run that a row cuts loses nothing.
        #[test]
        fn the_parts_join_back_to_the_store(
            history in prop::collection::vec(claims(), 0..5),
            cuts in cuts(),
        ) {
            let store = store(&history);
            let rows: Vec<_> = cuts.iter().copied().map(blank).collect();
            let starts = iter::once(None).chain(cuts.iter().copied().map(Some));
            let ends = cuts.iter().copied().map(Some).chain([None]);
            let (mut runs, mut live) = (Vec::new(), Vec::new());
            for ((_, part), (start, end)) in store.parts(&rows).zip(starts.zip(ends)) {
                let is_inside = |dot| start <= Some(dot) && end.is_none_or(|end| dot < end);
                prop_assert!(part.runs.iter().all(|run| is_inside(run.first()) && is_inside(run.last())));
                prop_assert!(part.live.iter().all(|(dot, _)| is_inside(*dot)));
                runs.extend(part.runs);
                live.extend(part.live);
            }
            let widths = runs.iter().map(|run| u128::from(run.width()));
            prop_assert_eq!(widths.sum::<u128>(), store.seen().len());
            prop_assert_eq!(&runs.into_iter().collect::<DotRuns>(), store.seen());
            prop_assert!(live.into_iter().eq(store.live()));
        }

        /// Two writes under one dot differ in print alone.
        #[test]
        fn a_conflict_shows_whatever_the_cuts(
            history in prop::collection::vec(claims(), 1..5),
            pick: prop::sample::Index,
            cuts in cuts(),
            lists: u16,
        ) {
            let store = store(&history);
            prop_assume!(store.live_len() > 0);
            let dot = store.live().nth(pick.index(store.live_len())).unwrap().0;
            let mut twin = empty();
            let twins = store.live().map(|(at, held)| {
                let held = if at == dot { message(dot, b"twin") } else { Arc::clone(held) };
                (at, Told::Live(held))
            });
            absorb(&mut twin, &says(store.seen(), twins));
            let owed = store.owed(BoardId::ZERO, &cut_anywhere(&twin, &cuts, lists)).unwrap();
            let refused = twin.weigh(&owed, &Limits::default()).err();
            prop_assert_eq!(refused, Some(Refusal::Conflict(dot)));
        }
    }

    /// Runs of any stations at any counters, each with some records live.
    fn board() -> impl Strategy<Value = Delta> {
        let station = prop_oneof![1u32..8, 1..=u32::MAX, (0..99u32).prop_map(|n| u32::MAX - n)];
        let counter = prop_oneof![
            1u64..2_000,
            1..=u64::MAX,
            (0..999u64).prop_map(|n| u64::MAX - n)
        ];
        let live = prop::collection::vec(0u64..40, 0..4);
        let run = (station, counter, prop_oneof![0u64..30, any::<u64>()], live);
        prop::collection::vec(run, 0..400).prop_map(|runs| {
            let (mut spans, mut claims) = (DotRuns::new(), BTreeMap::new());
            for (station, first, extent, live) in runs {
                let last = first.saturating_add(extent);
                let dot = |n: u64| Dot::from_parts(station, n.min(last)).unwrap();
                spans.insert(Run::new(dot(first), dot(last)).unwrap());
                let live = live.into_iter().map(|n| dot(first.saturating_add(n)));
                claims.extend(live.map(|dot| (dot, Told::Live(record(dot)))));
            }
            says(&spans, claims)
        })
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(100))]

        /// From the least frame that any limits allow to the default one, and where some of the runs fit
        /// and not all.
        #[test]
        fn any_board_has_a_beacon_that_fits(
            whole in board(),
            max in wire::MESSAGE_OVERHEAD..=8_192,
            other in wire::MESSAGE_OVERHEAD..=8_192,
            tight in 9_usize..18,
        ) {
            let mut store = empty();
            absorb(&mut store, &whole);
            let tight = wire::MESSAGE_OVERHEAD.max(tight * store.seen().run_count());
            prop_assert!(store.beacon(BoardId::ZERO, tight).encode().len() <= tight);
            let beacon = store.beacon(BoardId::ZERO, max);
            prop_assert!(beacon.encode().len() <= max);
            prop_assert_eq!(&heard(&beacon, max), &beacon);
            let items = store.seen().run_count() + store.live_len();
            prop_assert!(beacon.rows().len() <= items.isqrt() + 1);
            // Agreement shows across frames of another size too.
            prop_assert!(
                store.owed(BoardId::ZERO, &beacon).unwrap().is_empty()
                    && !store.is_behind(BoardId::ZERO, &beacon).unwrap()
            );
            prop_assert!(
                store
                    .owed(BoardId::ZERO, &store.beacon(BoardId::ZERO, other))
                    .unwrap()
                    .is_empty()
            );
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(100))]

        /// The two encoders share no walk. A snapshot is this one frame of another kind, sealed.
        #[test]
        fn a_snapshot_says_what_one_delta_would(told in board(), later in 0u64..=u64::MAX >> 16) {
            let mut store = empty();
            absorb(&mut store, &told);
            let whole = whole(&store).under(Kairos::new(later, 0, 0, 0u16));
            let bytes = wire::encode_snapshot(
                BoardId::ZERO,
                store.seen(),
                || store.live(),
                whole.horizon,
            );
            prop_assert_eq!(bytes.len(), bytes.capacity());
            let (written, print) = bytes.split_last_chunk().unwrap();
            prop_assert_eq!(Fingerprint::from_bits(u64::from_be_bytes(*print)), Fingerprint::of(written));

            let frames = wire::encode_delta(&whole, usize::MAX);
            prop_assert_eq!(frames.len(), usize::from(!whole.is_empty()));
            for mut frame in frames {
                // The one byte after the version is the kind.
                frame[5] = written[5];
                frame.push(0);
                prop_assert!(frame == written);
            }
        }
    }

    proptest! {
        #[test]
        fn absorbing_is_minervas_causal_merge(
            history in prop::collection::vec(claims(), 0..8),
            other in prop::collection::vec(claims(), 0..8),
        ) {
            let (mut ours, mut model) = (empty(), Reference::new());
            for (delta, pair) in &history {
                absorb(&mut ours, delta);
                model.merge_from(pair);
                prop_assert!(agree(&ours, &model));
            }
            let (mut theirs, mut their_model) = (empty(), Reference::new());
            for (delta, pair) in &other {
                absorb(&mut theirs, delta);
                their_model.merge_from(pair);
            }
            // Joined first, the history does what it did piece by piece.
            let mut batched = empty();
            let parts = history.into_iter().map(|(delta, _)| delta).collect();
            absorb(&mut batched, &join(BoardId::ZERO, parts).unwrap());
            prop_assert_eq!(&batched, &ours);
            // The compressed reply does what shipping the whole state would.
            let owed = theirs.owed(BoardId::ZERO, &beacon(&ours)).unwrap();
            absorb(&mut ours, &owed);
            model.merge_from(&their_model);
            prop_assert!(agree(&ours, &model));
            // However a store came to be, it says what an equal one says.
            let mut fresh = empty();
            absorb(&mut fresh, &whole(&ours));
            prop_assert_eq!(&fresh, &ours);
            prop_assert_eq!(beacon(&fresh), beacon(&ours));
        }
    }

    #[test]
    fn a_join_keeps_the_most_that_is_said_of_each_dot() {
        let dot = Dot::from_parts(1, 1).unwrap();
        let other = Dot::from_parts(1, 2).unwrap();
        let says = |claim| says(&DotRuns::from_iter([dot]), [(dot, claim)]);
        let live = says(Told::Live(record(dot)));
        let withheld = says(Told::Withheld(record(dot).fingerprint()));
        let gone = removed(dot, dot);
        for (one, two, most) in [
            (&withheld, &live, &live),
            (&withheld, &gone, &gone),
            (&live, &gone, &gone),
            (&live, &live, &live),
        ] {
            for parts in [[one, two], [two, one]] {
                let joined = join(BoardId::ZERO, parts.map(Clone::clone).to_vec()).unwrap();
                // A removed message's stamp still counts.
                let horizon = one.horizon.max(two.horizon);
                assert_eq!(joined, most.clone().under(horizon));
            }
        }

        // Two writes under one identity cannot both stand, told in full or by print.
        let twin = says(Told::Live(record(other)));
        let twin_print = says(Told::Withheld(record(other).fingerprint()));
        for clash in [&twin, &twin_print] {
            for parts in [[&live, clash], [clash, &live]] {
                let joined = join(BoardId::ZERO, parts.map(Clone::clone).to_vec());
                assert_eq!(joined, Err(Refusal::Conflict(dot)));
            }
            // Retiring the identity settles it.
            let settled = join(
                BoardId::ZERO,
                vec![live.clone(), clash.clone(), gone.clone()],
            )
            .unwrap();
            assert!(settled.change.told().is_empty());
        }
    }

    #[test]
    fn the_lowest_clash_names_a_refused_join_in_any_order() {
        let dots = [1, 2].map(|station| Dot::from_parts(station, 1).unwrap());
        let clash = |dot: Dot| {
            let twin = Told::Live(message(dot, b"twin"));
            [wrote(dot), says(&DotRuns::from_iter([dot]), [(dot, twin)])]
        };
        for order in [dots, [dots[1], dots[0]]] {
            let joined = join(BoardId::ZERO, order.into_iter().flat_map(clash).collect());
            assert_eq!(joined, Err(Refusal::Conflict(dots[0])));
        }
    }

    /// A message can be chosen so that the print of its row is the same with it and without. Then only
    /// the number of live records tells that a peer has retired it.
    #[test]
    fn a_record_that_no_print_shows_is_still_missed() {
        const FACTOR: u64 = 0x9e37_79b9_7f4a_7c15;
        let step = |hash: u64, word: u64| {
            let mixed = (hash ^ word).wrapping_mul(FACTOR);
            mixed ^ (mixed >> 32)
        };
        let inverse = (0..6).fold(FACTOR, |guess: u64, _| {
            guess.wrapping_mul(2u64.wrapping_sub(FACTOR.wrapping_mul(guess)))
        });
        let back = |hash: u64| (hash ^ (hash >> 32)).wrapping_mul(inverse);

        // So many gaps that the store itself prints the runs of its last row.
        let gone = (1..=130).map(|n| Dot::from_parts(1, 2 * n).unwrap());
        let gone = says(&gone.collect(), []);
        let dot = Dot::from_parts(1, 262).unwrap();
        let mut bytes = Vec::new();
        wire::put_record(&mut bytes, message(dot, &[0; 13]).record());
        let (words, []) = bytes.as_chunks() else {
            panic!("expected whole words");
        };
        let one_row = |store: &Causal, lists| cut_anywhere(store, &BTreeSet::new(), lists);
        for (cut, is_listed) in [(0, true), (1, false), (2, false)] {
            let beacon = |store: &Causal| match cut {
                0 => one_row(store, !0),
                1 => one_row(store, 0),
                _ => beacon(store),
            };
            let last = |store: &Causal| *beacon(store).rows().last().unwrap();
            let (mut store, mut peer) = (empty(), empty());
            for board in [&mut store, &mut peer] {
                absorb(board, &gone);
            }
            absorb(&mut peer, &removed(dot, dot));
            let without = last(&peer);
            // The print of a record that leaves the row's as it was.
            let alone = without.print.to_bits();
            let own = back(back(alone)) ^ [alone, 1, 262].into_iter().fold(32, step);
            // The last word of the record is all body. Choose the one that gives that print.
            let words = words[..words.len() - 1].iter().copied();
            let before = words.map(u64::from_le_bytes).fold(bytes.len() as u64, step);
            let word = back(back(own)) ^ before;
            let hidden = message(dot, &[&[0; 5], &word.to_le_bytes()[..]].concat());
            assert_eq!(hidden.fingerprint(), Fingerprint::from_bits(own));

            absorb(
                &mut store,
                &says(&[dot].into_iter().collect(), [(dot, Told::Live(hidden))]),
            );
            let with = Row { live: 1, ..without };
            assert_eq!((last(&store), with.is_listed), (with, is_listed));
            assert!(
                store.is_behind(BoardId::ZERO, &beacon(&peer)).unwrap()
                    && peer.is_behind(BoardId::ZERO, &beacon(&store)).unwrap()
            );
            let owed = peer.owed(BoardId::ZERO, &beacon(&store)).unwrap();
            absorb(&mut store, &owed);
            assert_eq!(store, peer);
        }
    }

    /// The domain knows no sizes, so what it refuses comes before a record too large.
    #[test]
    fn a_conflict_and_a_full_history_come_before_a_record_too_large() {
        let dots = [1, 2, 3].map(|counter| Dot::from_parts(1, counter).unwrap());
        let stranger = Dot::from_parts(2, 1).unwrap();
        let limits = Limits {
            max_stations: 1,
            max_payload_bytes: 0,
            ..Limits::default()
        };
        let full = |limit, max| Refusal::Limit { limit, max };
        let mut store = Causal::new(&limits);
        absorb(&mut store, &wrote(dots[1]));
        let twin = (dots[1], Told::Live(record(dots[0])));
        let long = |dot| (dot, Told::Live(message(dot, b"long")));
        for (claims, refusal) in [
            ([long(dots[0]), twin.clone()], Refusal::Conflict(dots[1])),
            ([twin, long(dots[2])], Refusal::Conflict(dots[1])),
            ([long(dots[0]), long(stranger)], full(Limit::Stations, 1)),
            ([long(dots[0]), long(dots[2])], full(Limit::PayloadBytes, 0)),
        ] {
            let spans = claims.iter().map(|(dot, _)| *dot).collect();
            let weighed = store.weigh(&says(&spans, claims), &limits);
            assert_eq!(weighed.err(), Some(refusal));
        }
    }

    /// The domain comes with ceilings, below what a board may be given.
    #[test]
    fn only_the_limits_of_the_board_count() {
        let dots = (1..=70_000).map(|station| Dot::from_parts(station, 1).unwrap());
        let limits = Limits {
            max_stations: 70_000,
            ..Limits::default()
        };
        let mut store = Causal::new(&limits);
        let weighed = store.weigh(&says(&dots.collect(), []), &limits);
        assert!(weighed.is_ok());
    }

    /// A journal can hold as many small entries. Copying what came before at each, they would cost
    /// five billion copies.
    #[test]
    fn folding_many_parts_does_not_cost_their_square() {
        let dot = |station| Dot::from_parts(station, 1).unwrap();
        let retired = (1..=100_000).rev().map(|n| removed(dot(n), dot(n)));
        let parts: Vec<_> = iter::once(wrote(dot(100_001))).chain(retired).collect();
        let changes = parts
            .iter()
            .map(|part| Ok((part.change.clone(), part.horizon)));
        assert_eq!(fold(Change::default(), changes).unwrap().len(), 1);
        let joined = join(BoardId::ZERO, parts).unwrap().change;
        assert_eq!(
            (joined.spans().run_count(), joined.told().len()),
            (100_001, 1)
        );
    }

    /// Each writes one and retires the last. Kept until all are read, their records would take more room
    /// than the journal they came from.
    #[test]
    fn a_fold_lets_each_entry_go_before_the_next() {
        let dot = |counter| Dot::from_parts(1, counter).unwrap();
        let held = Rc::new(());
        let entries = (1..=100).map(|n| {
            // Held here, and by the one that stands.
            assert!(Rc::strong_count(&held) <= 2);
            let spans = (n.max(2) - 1..=n).map(dot).collect();
            let told = BTreeMap::from([(dot(n), Told::Live(Rc::clone(&held)))]);
            Ok((Change::from_parts(spans, told).unwrap(), dawn()))
        });
        assert_eq!(fold(Change::default(), entries).unwrap().len(), 1);
    }

    /// Naming each retired dot above the survivor would cost the peer all of them.
    #[test]
    fn one_old_survivor_does_not_make_repair_cost_its_history() {
        const HISTORY: u64 = 1 << 40;
        let dot = |counter| Dot::from_parts(1, counter).unwrap();
        let first = wrote(dot(1));
        let retired = removed(dot(2), dot(HISTORY));
        let mut store = empty();
        absorb(&mut store, &first);
        absorb(&mut store, &retired);

        // One peer has the survivor and missed the rest; the other has nothing.
        let mut behind = empty();
        absorb(&mut behind, &first);
        for mut peer in [behind, empty()] {
            let owed = store.owed(BoardId::ZERO, &beacon(&peer)).unwrap();
            assert_eq!(owed.frames(&Limits::default()).len(), 1);
            absorb(&mut peer, &owed);
            assert_eq!(peer, store);
            assert_eq!(peer.seen().run_count(), 1);
        }
    }

    fn recompute_whole_summary(store: &Causal) -> (u64, u64, [u8; 16]) {
        let seen_digest = store
            .seen()
            .runs()
            .fold(0u128, |acc, run| acc.wrapping_add(run_digest(run)));
        let live_digest = store.live().fold(0u128, |acc, (dot, sealed)| {
            acc.wrapping_add(live_digest(dot, sealed))
        });
        (
            store.seen().run_count() as u64,
            store.live_len() as u64,
            seen_digest.wrapping_add(live_digest).to_le_bytes(),
        )
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(256))]

        /// Incremental `whole_summary` matches full recomputation across arbitrary adds,
        /// retirements, out-of-order deliveries, run bridges/merges, and ceiling counters.
        #[test]
        fn incremental_whole_summary_matches_full_recomputation(
            parts in prop::collection::vec(board(), 0..8),
            retires in prop::collection::vec((1u32..4, 1u64..12, 0u64..6), 0..6),
        ) {
            let mut forward = empty();
            for part in &parts {
                absorb(&mut forward, part);
                prop_assert_eq!(forward.whole_summary(), recompute_whole_summary(&forward));
            }
            for &(station, first, extent) in &retires {
                let first = Dot::from_parts(station, first).unwrap();
                let last = Dot::from_parts(station, first.counter().saturating_add(extent)).unwrap();
                absorb(&mut forward, &removed(first, last));
                prop_assert_eq!(forward.whole_summary(), recompute_whole_summary(&forward));
            }

            // Reversing delivery order yields the exact same whole_summary.
            let mut reverse = empty();
            for &(station, first, extent) in retires.iter().rev() {
                let first = Dot::from_parts(station, first).unwrap();
                let last = Dot::from_parts(station, first.counter().saturating_add(extent)).unwrap();
                absorb(&mut reverse, &removed(first, last));
            }
            for part in parts.iter().rev() {
                absorb(&mut reverse, part);
            }
            prop_assert_eq!(&forward, &reverse);
            prop_assert_eq!(forward.whole_summary(), reverse.whole_summary());
        }
    }

    #[test]
    fn whole_digest_shortcut_and_contradiction_fallback_behave_exactly() {
        let board_a = BoardId::from_bytes(*b"digest-board-001");
        let board_b = BoardId::from_bytes(*b"digest-board-002");
        let dot = |station, counter| Dot::from_parts(station, counter).unwrap();

        let mut local = empty();
        let mut peer = empty();
        let d1 = wrote(dot(1, 1));
        let d2 = wrote(dot(1, 2));
        absorb(&mut local, &d1);
        absorb(&mut local, &d2);
        absorb(&mut peer, &d1);

        // 1. Non-default BoardId shortcut on equal boards, and WrongBoard refusal on mismatch.
        let mut equal = local.clone();
        let equal_beacon = equal.beacon(board_a, Limits::default().max_frame_bytes);
        let owed = local.owed(board_a, &equal_beacon).unwrap();
        assert!(owed.is_empty() && owed.board_id() == board_a);
        assert!(!local.is_behind(board_a, &equal_beacon).unwrap());
        assert_eq!(
            local.owed(board_b, &equal_beacon),
            Err(Refusal::WrongBoard {
                expected: board_b,
                actual: board_a,
            })
        );
        assert_eq!(
            local.is_behind(board_b, &equal_beacon),
            Err(Refusal::WrongBoard {
                expected: board_b,
                actual: board_a,
            })
        );

        // 2. Empty peer beacon: local is strictly ahead, NOT behind; contradiction must not fire.
        let empty_beacon = empty().beacon(board_a, Limits::default().max_frame_bytes);
        assert!(!local.is_behind(board_a, &empty_beacon).unwrap());
        let owed_empty = local.owed(board_a, &empty_beacon).unwrap();
        assert_eq!(owed_empty.change.told().len(), 2);

        // 3. Listed-row asymmetric beacon (local strictly ahead by 1:2): NOT behind, sends only 1:2.
        let peer_beacon = peer.beacon(board_a, Limits::default().max_frame_bytes);
        assert!(!local.is_behind(board_a, &peer_beacon).unwrap());
        let owed_one = local.owed(board_a, &peer_beacon).unwrap();
        assert_eq!(owed_one.change.told().len(), 1);
        assert!(owed_one.change.told().contains_key(&dot(1, 2)));

        // 4. Differing unlisted-row asymmetric beacon: behind == true, sends only the differing row.
        let mut dense_a = empty();
        for k in 1..=400u64 {
            absorb(&mut dense_a, &wrote(dot(1, 2 * k)));
        }
        let tight = wire::MESSAGE_OVERHEAD;
        let a_beacon = dense_a.beacon(board_a, tight);
        let unlisted = a_beacon
            .rows()
            .iter()
            .find(|r| !r.is_listed)
            .expect("tight beacon must contain at least one unlisted row")
            .from;
        // Drop a dot strictly inside the unlisted row (not its boundary) so b_beacon keeps the
        // row start and differs inside that unlisted row.
        let missing = dot(1, unlisted.counter() + 2);
        let mut dense_b = empty();
        for k in 1..=400u64 {
            let d = dot(1, 2 * k);
            if d != missing {
                absorb(&mut dense_b, &wrote(d));
            }
        }
        let b_beacon = dense_b.beacon(board_a, tight);
        assert!(b_beacon.rows().iter().any(|r| !r.is_listed));
        assert!(dense_a.is_behind(board_a, &b_beacon).unwrap());
        let owed_row = dense_a.owed(board_a, &b_beacon).unwrap();
        assert!(owed_row.change.told().len() < dense_a.live_len());

        // 5. Synthetic 64-bit row-collision contradiction: identical listed runs and rows,
        //    zero novel local spans, yet differing 128-bit whole_digest -> is_behind == true and
        //    owed falls back to sending full board state.
        let (runs, live, mut forged_digest) = equal.whole_summary();
        forged_digest[0] ^= 0xff;
        let forged = Beacon::new(
            board_a,
            runs,
            live,
            forged_digest,
            equal_beacon.listed().clone(),
            equal_beacon.rows().to_vec(),
        )
        .unwrap();
        assert!(local.is_behind(board_a, &forged).unwrap());
        let fallback = local.owed(board_a, &forged).unwrap();
        assert_eq!(fallback.board_id(), board_a);
        assert_eq!(fallback.change, local.snapshot_change());
        // Verify equal still converges cleanly even if it had been mutated.
        absorb(&mut equal, &fallback);
        assert_eq!(equal, local);
    }

    /// Two diverged 3-station stores whose beacon rows have identical listed runs and 64-bit row
    /// prints (via a crafted preimage collision) still diverge on the 128-bit BLAKE3 whole_digest,
    /// triggering contradiction fallback and full convergence.
    #[test]
    fn multi_station_forced_row_print_collision_triggers_contradiction_fallback_and_converges() {
        const FACTOR: u64 = 0x9e37_79b9_7f4a_7c15;
        let step = |hash: u64, word: u64| {
            let mixed = (hash ^ word).wrapping_mul(FACTOR);
            mixed ^ (mixed >> 32)
        };
        let inverse = (0..6).fold(FACTOR, |guess: u64, _| {
            guess.wrapping_mul(2u64.wrapping_sub(FACTOR.wrapping_mul(guess)))
        });
        let back = |hash: u64| (hash ^ (hash >> 32)).wrapping_mul(inverse);

        let board = BoardId::from_bytes(*b"f16a-collide-001");
        let limits = Limits::default();
        let d1 = Dot::from_parts(1, 1).unwrap();
        let d2 = Dot::from_parts(2, 1).unwrap();
        let d3a = Dot::from_parts(3, 1).unwrap();
        let d3b = Dot::from_parts(3, 2).unwrap();

        // Store A has d3a live (d3b retired); Store B has d3b live (d3a retired). Both share
        // identical seen runs, identical total_runs, identical total_live, and (by preimage
        // construction on d3b's body) an IDENTICAL 64-bit row print, while differing on the
        // 128-bit BLAKE3 whole_digest.
        let mut store_a = empty();
        let mut store_b = empty();
        for s in [&mut store_a, &mut store_b] {
            absorb(s, &wrote(d1));
            absorb(s, &wrote(d2));
        }
        let span_3: DotRuns = [d3a, d3b].into_iter().collect();
        let rec_a = message(d3a, &[0u8; 13]);
        absorb(&mut store_a, &says(&span_3, [(d3a, Told::Live(rec_a))]));
        // Base store_b with both d3a and d3b retired so we can read the exact row print before d3b.
        absorb(&mut store_b, &says(&span_3, []));

        let beacon_a = store_a.beacon(board, limits.max_frame_bytes);
        let row_a = *beacon_a.rows().last().unwrap();
        let row_b_before = *store_b
            .beacon(board, limits.max_frame_bytes)
            .rows()
            .last()
            .unwrap();
        assert_eq!(row_a.from, row_b_before.from);
        assert!(row_a.is_listed && row_b_before.is_listed);

        // Appending d3b to the last row folds Fingerprint::of([row_b_before, 3, 2, fp_d3b]), which
        // applies `step` to each word and one trailing zero word. Invert twice to solve for fp_d3b.
        let h_prev = [row_b_before.print.to_bits(), 3, 2]
            .into_iter()
            .fold(32u64, step);
        let target_fp_d3b = back(back(row_a.print.to_bits())) ^ h_prev;

        // Craft d3b's 13-byte body so Fingerprint::of(encoded_record) == target_fp_d3b.
        let mut body_b = [0u8; 13];
        let mut bytes_b = Vec::new();
        wire::put_record(&mut bytes_b, message(d3b, &body_b).record());
        let (words, []) = bytes_b.as_chunks::<8>() else {
            panic!("expected whole words");
        };
        let before = words[..words.len() - 1]
            .iter()
            .copied()
            .map(u64::from_le_bytes)
            .fold(bytes_b.len() as u64, step);
        let magic_word = back(back(target_fp_d3b)) ^ before;
        body_b[5..13].copy_from_slice(&magic_word.to_le_bytes());
        let rec_b = message(d3b, &body_b);
        assert_eq!(rec_b.fingerprint().to_bits(), target_fp_d3b);

        // Rebuild store_b cleanly with d3b live and d3a retired.
        let mut store_b = empty();
        absorb(&mut store_b, &wrote(d1));
        absorb(&mut store_b, &wrote(d2));
        absorb(&mut store_b, &says(&span_3, [(d3b, Told::Live(rec_b))]));
        let beacon_b = store_b.beacon(board, limits.max_frame_bytes);
        assert_eq!(beacon_a.listed(), beacon_b.listed());
        assert_eq!(beacon_a.rows(), beacon_b.rows());
        assert_ne!(store_a.whole_summary().2, store_b.whole_summary().2);

        // Contradiction fallback fires on both sides and heals both 3-station boards to identical
        // converged state (both d3a and d3b retired, d1 and d2 live).
        assert!(store_a.is_behind(board, &beacon_b).unwrap());
        assert!(store_b.is_behind(board, &beacon_a).unwrap());
        let owed_ab = store_a.owed(board, &beacon_b).unwrap();
        let owed_ba = store_b.owed(board, &beacon_a).unwrap();
        assert_eq!(owed_ab.change, store_a.snapshot_change());
        assert_eq!(owed_ba.change, store_b.snapshot_change());
        absorb(&mut store_b, &owed_ab);
        absorb(&mut store_a, &owed_ba);
        assert_eq!(store_a, store_b);
        assert_eq!(store_a.live_len(), 2);
        assert!(store_a.get(d1).is_some() && store_a.get(d2).is_some());
        assert!(store_a.get(d3a).is_none() && store_a.get(d3b).is_none());
    }

    /// Board and Station stay Send + Sync with incremental plain-field digests.
    const _: fn() = || {
        fn assert_send_sync<T: Send + Sync>() {}
        assert_send_sync::<crate::Board>();
        assert_send_sync::<crate::Station>();
    };
}
