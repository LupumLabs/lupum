//! The causal store: a map from dots to `unseen < live < gone`.
//!
//! Each dot climbs that chain and never descends; joining two stores is the pointwise maximum.
//! Commutativity, associativity, idempotence, and non-resurrection all follow from that.
//!
//! This is the merge of Minerva's `Dotted<DotFun<_>>`, and the tests hold it to that. It is
//! written out here because a board needs four things `Dotted` does not offer yet:
//!
//! 1. the exact change before committing it, so limits refuse without cloning the store;
//! 2. removal claims that cost runs, not dots, under a long history;
//! 3. a per-station digest of survivors, so converged peers can stay silent;
//! 4. detection of one dot carrying two records.
//!
//! A shared causal domain in `rhapsode` is to replace this module; `docs/design.adoc` states what
//! it must offer.

use alloc::collections::btree_map::Entry;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::sync::Arc;
use alloc::vec::Vec;

use minerva::metis::{Cut, Dot, DotSet};

use crate::beacon::Beacon;
use crate::delta::{Claim, Delta, dawn};
use crate::limits::{Limit, Limits, Refusal};
use crate::record::{Print, Record, Sealed};
use crate::runs::{Run, Runs};
use crate::wire;

/// Count and digest of one station's live dots. The sum is order-free and invertible.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct Support {
    live: usize,
    sum: u64,
}

impl Support {
    fn add(&mut self, dot: Dot, print: Print) {
        self.live += 1;
        self.sum = self.sum.wrapping_add(mix(dot, print));
    }

    fn sub(&mut self, dot: Dot, print: Print) {
        self.live -= 1;
        self.sum = self.sum.wrapping_sub(mix(dot, print));
    }

    /// `None` when nothing is live, so that differs from a zero sum.
    const fn digest(self) -> Option<u64> {
        if self.live == 0 { None } else { Some(self.sum) }
    }
}

/// SplitMix64's finalizer over the counter and fingerprint.
fn mix(dot: Dot, print: Print) -> u64 {
    let mut z = dot.counter().wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ print.0;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

pub(crate) type Records = BTreeMap<Dot, Arc<Sealed>>;

/// The exact effect a delta would have, computed before anything moves.
pub(crate) struct Change {
    pub(crate) add: Records,
    pub(crate) drop: Records,
    /// What was told, over the floors already here, to be joined into `seen`.
    pub(crate) news: DotSet,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Causal {
    live: BTreeMap<Dot, Arc<Sealed>>,
    /// Every dot ever seen; a superset of `live`.
    seen: DotSet,
    support: BTreeMap<u32, Support>,
}

impl Causal {
    pub(crate) const fn live(&self) -> &BTreeMap<Dot, Arc<Sealed>> {
        &self.live
    }

    pub(crate) const fn seen(&self) -> &DotSet {
        &self.seen
    }

    pub(crate) fn weigh(&self, delta: &Delta, limits: &Limits) -> Result<Change, Refusal> {
        let mut add = BTreeMap::new();
        let mut untold = Vec::new();
        for (&dot, claim) in &delta.claims {
            match (self.live.get(&dot), claim) {
                (Some(held), claim) if held.print() != claim.print() => {
                    return Err(Refusal::Conflict(dot));
                }
                (Some(held), Claim::Live(offered)) if held != offered => {
                    return Err(Refusal::Conflict(dot));
                }
                (Some(_), _) => {}
                (None, _) if self.seen.contains(dot) => {}
                (None, Claim::Live(offered)) => {
                    admit(offered, limits)?;
                    let _ = add.insert(dot, Arc::clone(offered));
                }
                (None, Claim::Withheld(_)) => untold.push(dot),
            }
        }
        let spans = delta.spans.as_slice();
        let drop = spans
            .iter()
            .flat_map(|run| self.live.range(run.range()))
            .filter(|(dot, _)| !delta.claims.contains_key(dot))
            .map(|(&dot, held)| (dot, Arc::clone(held)))
            .collect();
        let news = self.news(&delta.spans.without(untold), limits)?;
        Ok(Change { add, drop, news })
    }

    /// `told` over the floors here, in time proportional to runs plus admitted exceptions.
    fn news(&self, told: &Runs, limits: &Limits) -> Result<DotSet, Refusal> {
        let max = limits.max_context_exceptions;
        let over = Refusal::Limit {
            limit: Limit::ContextExceptions,
            max,
        };
        let mut rows: Vec<(u32, u64, Vec<Run>)> = Vec::new();
        let mut budget = max as u64;
        for &run in told.as_slice() {
            let station = run.station();
            if rows.last().is_none_or(|(last, ..)| *last != station) {
                let floor = self.seen.station(station).map_or(0, |row| row.floor());
                rows.push((station, floor, Vec::new()));
            }
            let Some((_, floor, above)) = rows.last_mut() else {
                continue;
            };
            if run.first().counter() - 1 <= *floor {
                *floor = (*floor).max(run.last().counter());
                // Exceptions already held may bridge to the next run.
                while let Some(next) = floor.checked_add(1)
                    && Dot::from_parts(station, next).is_ok_and(|dot| self.seen.contains(dot))
                {
                    *floor = next;
                }
            } else {
                budget = budget
                    .checked_sub(run.extent())
                    .and_then(|left| left.checked_sub(1))
                    .ok_or(over)?;
                above.push(run);
            }
        }
        let news = wire::have_set(&rows, max).map_err(|_| over)?;
        // What was seen is within both ceilings, and only the rows told of change. So it is enough
        // to count those before and after, and all exceptions only where they grow.
        let before = self.seen.restrict(rows.iter().map(|row| row.0));
        let after = before.merge(&news);
        let stations = self.seen.station_count() - before.station_count() + after.station_count();
        Refusal::unless(Limit::Stations, stations, limits.max_stations)?;
        let (fewer, more) = (before.exceptions_len(), after.exceptions_len());
        if more > fewer {
            let exceptions = self.seen.exceptions_len() - fewer + more;
            Refusal::unless(Limit::ContextExceptions, exceptions, max)?;
        }
        Ok(news)
    }

    /// Joins `news` into `seen`.
    fn learn(&mut self, news: &DotSet) {
        // Minerva joins sets by copying every station. New dots go in where they are, unless they
        // outnumber those: a retired run can be of any length.
        let few = self.seen.station_count();
        let new: Vec<Dot> = news.difference(&self.seen).take(few + 1).collect();
        if new.len() > few {
            self.seen = self.seen.merge(news);
        } else {
            for dot in new {
                let _ = self.seen.insert(dot);
            }
        }
    }

    pub(crate) fn commit(&mut self, change: Change) {
        for (dot, sealed) in change.drop {
            let _ = self.live.remove(&dot);
            if let Some(support) = self.support.get_mut(&dot.station()) {
                support.sub(dot, sealed.print());
                if support.live == 0 {
                    let _ = self.support.remove(&dot.station());
                }
            }
        }
        for (dot, sealed) in change.add {
            self.support
                .entry(dot.station())
                .or_default()
                .add(dot, sealed.print());
            let _ = self.live.insert(dot, sealed);
        }
        self.learn(&change.news);
    }

    pub(crate) fn beacon(&self) -> Beacon {
        self.beacon_over(self.seen.clone())
    }

    /// A summary small enough for any frame: it admits only to what lies below every gap, and
    /// vouches for the rest with one print.
    pub(crate) fn crowded_beacon(&self) -> Beacon {
        let mut beacon = self.beacon_over(Cut::floor_of(&self.seen).to_have_set());
        beacon.whole = Some(self.beacon().print());
        beacon
    }

    /// Digests cover exactly the dots in `seen`, so a peer can compare like with like.
    fn beacon_over(&self, seen: DotSet) -> Beacon {
        let untold = Runs::of(&self.seen).unseen_by(&seen);
        let digest = |(station, support): (u32, Support)| Some((station, support.digest()?));
        let live = self.support_beyond(&untold).into_iter();
        Beacon {
            seen,
            live: live.filter_map(digest).collect(),
            whole: None,
        }
    }

    /// The support of every live dot outside `runs`.
    fn support_beyond(&self, runs: &Runs) -> BTreeMap<u32, Support> {
        let mut rest = self.support.clone();
        for run in runs.as_slice() {
            for (&dot, sealed) in self.live.range(run.range()) {
                if let Some(support) = rest.get_mut(&dot.station()) {
                    support.sub(dot, sealed.print());
                }
            }
        }
        rest
    }

    /// The whole store as one delta.
    pub(crate) fn whole(&self) -> Delta {
        self.owed(&Beacon::default())
    }

    /// The least delta that brings the beacon's sender up to this store.
    pub(crate) fn owed(&self, peer: &Beacon) -> Delta {
        if self.is_vouched_for(peer) {
            return Delta::default();
        }
        let mine = Runs::of(&self.seen);
        let novel = mine.unseen_by(&peer.seen);
        // Where survivors differ, the peer may hold what is retired here: speak for the whole
        // station. Elsewhere, speak only for what the peer has not seen.
        let disputed = self.disputed(&novel, peer);
        let spans = novel.union(&mine.at(&disputed));
        let claims = spans
            .as_slice()
            .iter()
            .flat_map(|run| self.live.range(run.range()))
            .map(|(&dot, sealed)| {
                let claim = if peer.seen.contains(dot) {
                    Claim::Withheld(sealed.print())
                } else {
                    Claim::Live(Arc::clone(sealed))
                };
                (dot, claim)
            })
            .collect();
        Delta::new(spans, claims)
    }

    /// Whether a crowded beacon came from a store equal to this one.
    fn is_vouched_for(&self, peer: &Beacon) -> bool {
        peer.whole
            .is_some_and(|print| print == self.beacon().print())
    }

    /// Whether the beacon's sender may know something this store does not.
    pub(crate) fn lags(&self, peer: &Beacon) -> bool {
        if peer.whole.is_some() {
            return !self.is_vouched_for(peer);
        }
        let novel = Runs::of(&self.seen).unseen_by(&peer.seen);
        !self.seen.covers(&peer.seen) || !self.disputed(&novel, peer).is_empty()
    }

    /// Stations where survivors differ among the dots both sides have seen.
    ///
    /// `novel` is what this store has seen and the peer has not.
    fn disputed(&self, novel: &Runs, peer: &Beacon) -> BTreeSet<u32> {
        let common = self.support_beyond(novel);
        let ours = |station| common.get(station).and_then(|support| support.digest());
        common
            .keys()
            .chain(peer.live.keys())
            .filter(|station| ours(station) != peer.live.get(station).copied())
            .copied()
            .collect()
    }
}

/// The join of deltas, dot by dot: `unsaid < withheld < live < gone`.
///
/// Absorbing a delta takes each dot to the maximum of what it was and what is said of it, so
/// taking the maximum of what is said first comes to the same.
pub(crate) fn join(parts: Vec<Delta>) -> Result<Delta, Refusal> {
    let gone = gone(&parts);
    let spans = Runs::join(parts.iter().map(|part| &part.spans));
    let horizon = parts.iter().map(|part| part.horizon).max();

    let mut claims: BTreeMap<Dot, Claim> = BTreeMap::new();
    let said = parts.into_iter().flat_map(|part| part.claims);
    for (dot, claim) in said.filter(|(dot, _)| !gone.contains(*dot)) {
        match claims.entry(dot) {
            Entry::Vacant(slot) => {
                let _ = slot.insert(claim);
            }
            Entry::Occupied(mut held) => match (held.get(), &claim) {
                (one, other) if one.print() != other.print() => {
                    return Err(Refusal::Conflict(dot));
                }
                (Claim::Live(one), Claim::Live(other)) if one != other => {
                    return Err(Refusal::Conflict(dot));
                }
                (Claim::Withheld(_), Claim::Live(_)) => {
                    let _ = held.insert(claim);
                }
                (Claim::Live(_) | Claim::Withheld(_), _) => {}
            },
        }
    }
    Ok(Delta::new(spans, claims).under(horizon.unwrap_or_else(dawn)))
}

/// The messages and read marks that absorbing `parts` in order would leave live, without a store.
///
/// What any part retires is gone, whatever the order. Otherwise the first record under a dot
/// stands: a store takes in another only once the first is gone, and then ignores it. A withheld
/// claim says nothing. Parts that a store would refuse are not noticed.
///
/// A label can stand here that a board has dropped with its message. It keeps its dot, as on the
/// board, so no later record can pass for live there. Do not read labels from this.
pub(crate) fn fold(parts: Vec<Delta>) -> BTreeMap<Dot, Claim> {
    let gone = gone(&parts);
    let mut standing = BTreeMap::new();
    for (dot, claim) in parts.into_iter().flat_map(|part| part.claims) {
        if matches!(claim, Claim::Live(_)) && !gone.contains(dot) {
            let _ = standing.entry(dot).or_insert(claim);
        }
    }
    standing
}

/// Every dot that some part retires, joined at once: one part at a time would cost their square.
fn gone(parts: &[Delta]) -> Runs {
    let removed: Vec<Runs> = parts.iter().map(Delta::removed).collect();
    Runs::join(&removed)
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
    use alloc::boxed::Box;
    use alloc::vec;
    use core::iter;

    use minerva::kairos::Kairos;
    use minerva::metis::{DotFun, Dotted};
    use proptest::prelude::*;

    use super::*;
    use crate::name::{Address, Topic};
    use crate::record::Message;

    /// The record every honest replica holds under `dot`.
    fn record(dot: Dot) -> Arc<Sealed> {
        Arc::new(Sealed::new(Record::Message(Message {
            stamp: Kairos::new(dot.counter(), 0, dot.station(), 0u16),
            to: Address::new("a").unwrap(),
            from: Address::new("b").unwrap(),
            topic: Topic::new("t").unwrap(),
            reply: None,
            body: Box::default(),
        })))
    }

    type Reference = Dotted<DotFun<Arc<Sealed>>>;

    /// One claim per dot, spelled both as a fora delta and as Minerva's causal pair.
    fn claims() -> impl Strategy<Value = (Delta, Reference)> {
        prop::collection::btree_map((1u32..4, 1u64..12), any::<bool>(), 0..12).prop_map(|raw| {
            let (mut delta, mut store, mut context) =
                (Delta::default(), DotFun::new(), DotSet::new());
            for ((station, counter), live) in raw {
                let dot = Dot::from_parts(station, counter).unwrap();
                let one = live.then(|| (dot, record(dot)));
                let _ = context.insert(dot);
                if live {
                    assert!(store.insert(dot, record(dot)));
                }
                let atom = Delta::of(one, (!live).then_some(dot));
                delta.spans = delta.spans.union(&atom.spans);
                delta.claims.extend(atom.claims);
            }
            (delta, Dotted::try_new(store, context).unwrap())
        })
    }

    fn agree(causal: &Causal, reference: &Reference) -> bool {
        causal
            .live
            .iter()
            .map(|(&d, s)| (d, s))
            .eq(reference.store().iter())
            && causal.seen == *reference.context()
    }

    fn absorb(causal: &mut Causal, delta: &Delta) {
        let change = causal.weigh(delta, &Limits::default()).unwrap();
        causal.commit(change);
    }

    /// Retired runs told at once.
    fn told() -> impl Strategy<Value = Runs> {
        let run = (1u32..4, 1u64..9, 0u64..4).prop_map(|(station, first, extent)| {
            let dot = |counter| Dot::from_parts(station, counter).unwrap();
            Runs::from_run(Run::new(dot(first), dot(first + extent)).unwrap())
        });
        prop::collection::vec(run, 1..4).prop_map(|runs| Runs::join(&runs))
    }

    proptest! {
        /// A change does what the whole merge would, or is refused for the same ceiling.
        #[test]
        fn counting_the_stations_told_of_is_counting_all(
            history in prop::collection::vec(told(), 0..16),
            max_stations in 1..4usize,
            max_context_exceptions in 0..6usize,
        ) {
            let limits = Limits { max_stations, max_context_exceptions, ..Limits::default() };
            let mut store = Causal::default();
            for told in history {
                let mut whole = store.seen.clone();
                for run in told.as_slice() {
                    for counter in run.first().counter()..=run.last().counter() {
                        let _ = whole.insert(Dot::from_parts(run.station(), counter).unwrap());
                    }
                }
                let parked = whole.exceptions().filter(|dot| told.contains(*dot)).count();
                let checked = [
                    (Limit::ContextExceptions, parked, max_context_exceptions),
                    (Limit::Stations, whole.station_count(), max_stations),
                    (Limit::ContextExceptions, whole.exceptions_len(), max_context_exceptions),
                ];
                let expected = checked
                    .into_iter()
                    .try_for_each(|(limit, actual, max)| Refusal::unless(limit, actual, max));
                let change = store.weigh(&Delta::new(told, BTreeMap::new()), &limits);
                prop_assert_eq!(change.map(|change| store.commit(change)), expected);
                if expected.is_ok() {
                    prop_assert_eq!(&store.seen, &whole);
                }
            }
        }

        #[test]
        fn absorbing_is_minervas_causal_merge(
            history in prop::collection::vec(claims(), 0..8),
            other in prop::collection::vec(claims(), 0..8),
        ) {
            let (mut ours, mut model) = (Causal::default(), Reference::new());
            for (delta, pair) in &history {
                absorb(&mut ours, delta);
                model.merge_from(pair);
                prop_assert!(agree(&ours, &model));
            }
            let (mut theirs, mut their_model) = (Causal::default(), Reference::new());
            for (delta, pair) in &other {
                absorb(&mut theirs, delta);
                their_model.merge_from(pair);
            }
            // Joined first, the history does what it did piece by piece.
            let mut batched = Causal::default();
            let parts = history.into_iter().map(|(delta, _)| delta).collect();
            absorb(&mut batched, &join(parts).unwrap());
            prop_assert_eq!(&batched, &ours);
            // The compressed reply does what shipping the whole state would.
            let owed = theirs.owed(&ours.beacon());
            absorb(&mut ours, &owed);
            model.merge_from(&their_model);
            prop_assert!(agree(&ours, &model));
            // Digests are maintained, not recomputed.
            let mut fresh = Causal::default();
            absorb(&mut fresh, &ours.whole());
            prop_assert_eq!(&fresh, &ours);
            prop_assert!(ours.owed(&fresh.beacon()).is_empty());
        }
    }

    #[test]
    fn a_join_keeps_the_most_that_is_said_of_each_dot() {
        let dot = Dot::from_parts(1, 1).unwrap();
        let other = Dot::from_parts(1, 2).unwrap();
        let says = |claim| {
            let spans = Runs::from_ascending([dot]);
            Delta::new(spans, BTreeMap::from([(dot, claim)]))
        };
        let live = says(Claim::Live(record(dot)));
        let withheld = says(Claim::Withheld(record(dot).print()));
        let gone = Delta::of(None, [dot]);
        for (one, two, most) in [
            (&withheld, &live, &live),
            (&withheld, &gone, &gone),
            (&live, &gone, &gone),
            (&live, &live, &live),
        ] {
            for parts in [[one, two], [two, one]] {
                let joined = join(parts.map(Clone::clone).to_vec()).unwrap();
                // A removed message's stamp still counts.
                let horizon = one.horizon.max(two.horizon);
                assert_eq!(joined, most.clone().under(horizon));
            }
        }

        // Two writes under one identity cannot both stand, told in full or by print.
        let twin = says(Claim::Live(record(other)));
        let twin_print = says(Claim::Withheld(record(other).print()));
        for clash in [&twin, &twin_print] {
            for parts in [[&live, clash], [clash, &live]] {
                let joined = join(parts.map(Clone::clone).to_vec());
                assert_eq!(joined, Err(Refusal::Conflict(dot)));
            }
            // Retiring the identity settles it.
            let settled = join(vec![live.clone(), clash.clone(), gone.clone()]).unwrap();
            assert!(settled.claims.is_empty());
        }
    }

    /// A journal can hold as many small entries. Joined one at a time, they would cost five billion
    /// copies.
    #[test]
    fn folding_many_parts_does_not_cost_their_square() {
        let dot = |station| Dot::from_parts(station, 1).unwrap();
        let retired = (1..=100_000).rev().map(|n| Delta::of(None, [dot(n)]));
        let kept = Delta::of(Some((dot(100_001), record(dot(100_001)))), []);
        let parts = iter::once(kept).chain(retired).collect();
        assert_eq!(fold(parts).len(), 1);
    }

    /// Naming each retired dot above the survivor would cost the peer all of them.
    #[test]
    fn one_old_survivor_does_not_make_repair_cost_its_history() {
        const HISTORY: u64 = 1 << 40;
        let dot = |counter| Dot::from_parts(1, counter).unwrap();
        let first = Delta::of(Some((dot(1), record(dot(1)))), []);
        let gone = Runs::from_run(Run::new(dot(2), dot(HISTORY)).unwrap());
        let retired = Delta::new(gone, BTreeMap::new());
        let mut store = Causal::default();
        absorb(&mut store, &first);
        absorb(&mut store, &retired);

        // One peer has the survivor and missed the rest; the other has nothing.
        let mut behind = Causal::default();
        absorb(&mut behind, &first);
        for mut peer in [behind, Causal::default()] {
            let owed = store.owed(&peer.beacon());
            assert_eq!(owed.frames(&Limits::default()).len(), 1);
            absorb(&mut peer, &owed);
            assert_eq!(peer, store);
            assert_eq!(peer.seen.exceptions_len(), 0);
        }
    }

    /// Its digests match its floor, so what lies under it is not spoken for again.
    #[test]
    fn a_crowded_beacon_is_owed_only_what_it_left_out() {
        let dot = |counter| Dot::from_parts(1, counter).unwrap();
        let (mut store, mut peer) = (Causal::default(), Causal::default());
        for counter in 1..=4 {
            let sent = Delta::of(Some((dot(counter), record(dot(counter)))), []);
            absorb(&mut store, &sent);
            if counter != 3 {
                absorb(&mut peer, &sent);
            }
        }
        let owed = store.owed(&peer.crowded_beacon());
        assert_eq!(
            owed.spans,
            Runs::from_run(Run::new(dot(3), dot(4)).unwrap())
        );
        absorb(&mut peer, &owed);
        assert_eq!(peer, store);
    }
}
