//! The views over a domain against one reference model.
//!
//! The model lists every dot and record and works each result out from those lists. Random scripts
//! drive three owners of a view, and each must do as the model says: the same state, receipt,
//! change, answer or refusal. A rule of the model has its number from section (c) of the design of
//! 0.3.0.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Debug;
use std::rc::Rc;
use std::slice;
use std::sync::{Arc, mpsc};
use std::thread;
use std::time::Duration;

use proptest::prelude::*;
use proptest::sample::Index;
use proptest::test_runner::{RngAlgorithm, TestRng, TestRunner};
use rhapsody::collections::{
    self, Applied, Change, Claim, CollectionError, CollectionLimits, Entry, MapChange, MapEdit,
    MultiValueRegister, ObservedMap, ObservedSet, Read, RegisterEdit, Resource, SetChange, SetEdit,
    Snapshot,
};
use rhapsody::domain::{
    self, Canonical, Digest, Domain, Dot, DotRuns, Fingerprint, Holdings, Record as _, Run, Told,
};
use rhapsody::{Scope, Writer};

const ID: Scope = Scope {
    object: 17,
    domain: 23,
    generation: 4,
};

/// A value or key. Equal ones can be different objects, which tells which was kept.
/// Rule 7: it is bytes, or whatever else is canonical.
type Item = Rc<[u8]>;
/// A station and a counter.
type At = (u32, u64);
type Seen = BTreeSet<At>;
type Live = BTreeMap<At, Row>;
/// What the model keeps for each dot. A register has one key and a set no values, so theirs are
/// empty here.
type Row = Entry<Item, Item>;
/// Whether to assign, insert or put, rather than to clear or remove, and the row.
type Edit = (bool, Row);
/// The names of a key and of a value.
type Name = (u8, u8);
type Outcome<T> = Result<T, CollectionError>;

fn item(name: u8) -> Item {
    [name].into()
}

fn dot((station, counter): At) -> Dot {
    Dot::from_parts(station, counter).unwrap()
}

fn at(dot: Dot) -> At {
    (dot.station(), dot.counter())
}

fn runs(seen: &Seen) -> DotRuns {
    seen.iter().map(|&at| dot(at)).collect()
}

/// The dots of an entry of [`Applied::events`].
fn dots(events: Option<Run>) -> Vec<At> {
    let ends = events.map(|run| (run.station(), run.first().counter()..=run.last().counter()));
    let dots = ends.map(|(station, counters)| counters.map(move |counter| (station, counter)));
    dots.into_iter().flatten().collect()
}

fn open() -> CollectionLimits {
    limits([None; 5], [0; 5])
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Register,
    Set,
    Map,
}

impl Kind {
    fn row(self, (key, value): Name) -> Row {
        let some = |named: bool, name| if named { item(name) } else { [].into() };
        Entry {
            key: some(self != Self::Register, key),
            value: some(self != Self::Set, value),
        }
    }
}

/// Every dot seen, and the records of those still live.
///
/// As a change, it can also withhold live records that its claimant said to have.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Model {
    kind: Kind,
    seen: Seen,
    live: Live,
    withheld: Live,
}

impl Model {
    fn new(kind: Kind) -> Self {
        Self {
            kind,
            seen: Seen::new(),
            live: Live::new(),
            withheld: Live::new(),
        }
    }

    fn merge(&mut self, change: &Self) {
        let retires = |at: &At| {
            let survives = change.live.contains_key(at) || change.withheld.contains_key(at);
            change.seen.contains(at) && !survives
        };
        self.live.retain(|at, _| !retires(at));
        for (&at, row) in &change.live {
            if !self.seen.contains(&at) {
                // Rule 9: a set too keeps the object that came with each dot.
                self.live.insert(at, row.clone());
            }
        }
        // Nothing is learned of a dot whose record is withheld.
        let told = change.seen.iter();
        self.seen
            .extend(told.filter(|at| !change.withheld.contains_key(at)));
    }

    /// The state with these dots, whatever made them.
    fn of(kind: Kind, record: &Record) -> Self {
        let live = record.iter();
        let live = live.filter_map(|(&at, name)| Some((at, kind.row((*name)?))));
        Self {
            seen: record.keys().copied().collect(),
            live: live.collect(),
            ..Self::new(kind)
        }
    }

    /// What a new replica holds after this change.
    fn alone(&self) -> Self {
        let mut state = Self::new(self.kind);
        state.merge(self);
        state
    }

    fn high_water(&self, station: u32) -> u64 {
        let own = self.seen.range((station, 0)..=(station, u64::MAX));
        own.last().map_or(0, |at| at.1)
    }

    /// Rule 10: what limits apply to, in this order, after every other refusal.
    fn counts(&self) -> [usize; 5] {
        let stations: BTreeSet<u32> = self.seen.iter().map(|at| at.0).collect();
        // Rule 1: a gap costs one run, however many dots are beyond it.
        let starts = |&&(station, counter): &&At| !self.seen.contains(&(station, counter - 1));
        let runs = self.seen.iter().filter(starts).count();
        // The two new limits of (c). The versions of a register are those of its only key.
        let mut keys = BTreeMap::<&Item, usize>::new();
        for row in self.live.values() {
            *keys.entry(&row.key).or_default() += 1;
        }
        let versions = keys.values().copied().max().unwrap_or(0);
        let keys = match self.kind {
            Kind::Register => 0,
            Kind::Set | Kind::Map => keys.len(),
        };
        [stations.len(), runs, self.live.len(), keys, versions]
    }

    fn check(&self, limits: CollectionLimits) -> Outcome<()> {
        let mut counted = ceilings(limits).into_iter().zip(self.counts());
        counted.try_for_each(|((resource, limit), count)| within(resource, limit, count))
    }

    /// Refuses a peer that has seen more of the writer's dots than the writer has.
    fn trust(&self, peer: &Self, station: u32) -> Outcome<()> {
        let [held, incoming] = [self, peer].map(|state| state.high_water(station));
        if incoming > held {
            return Err(CollectionError::WriterBehind {
                station,
                held,
                incoming,
            });
        }
        Ok(())
    }

    /// Rule 2: only the merged state is held to the limits, not the change by itself.
    fn receive(&self, change: &Self, station: u32, limits: CollectionLimits) -> Outcome<Self> {
        self.trust(change, station)?;
        let told: Live = [&change.live, &change.withheld]
            .into_iter()
            .flatten()
            .map(|(&at, row)| (at, row.clone()))
            .collect();
        for (at, row) in told {
            if self.live.get(&at).is_some_and(|held| *held != row) {
                return Err(CollectionError::Conflict { dot: dot(at) });
            }
        }
        let mut merged = self.clone();
        merged.merge(change);
        merged.check(limits)?;
        Ok(merged)
    }

    /// The state after these edits, the change that tells them, and the events of each.
    fn edit(&self, by: u32, edits: &[Edit], limits: CollectionLimits) -> Outcome<Edited> {
        let register = self.kind == Kind::Register;
        let (mut state, mut told) = (self.clone(), Self::new(self.kind));
        let mut events = Vec::new();
        for (put, row) in edits {
            let mut change = Self::new(self.kind);
            let replaced = state.live.iter().filter(|(_, held)| held.key == row.key);
            change.seen.extend(replaced.map(|(&at, _)| at));
            // Rule 3: an insertion replaces what a removal would take away. If others may have
            // seen any of that, it has the event of such a removal too, just before its own.
            // Rule 12: a removal of nothing that others may have seen is no event.
            let cut = change.seen.iter().any(|at| self.live.contains_key(at));
            let made = u64::from(*put) + u64::from(cut && !(*put && register));
            let before = state.high_water(by);
            let last = before.checked_add(made);
            let last = last.ok_or(CollectionError::CounterExhausted { station: by })?;
            let made: Vec<At> = (before..last).map(|before| (by, before + 1)).collect();
            change.seen.extend(&made);
            if *put {
                change.live.insert((by, last), row.clone());
            }
            state.merge(&change);
            told.merge(&change);
            events.push(made);
        }
        // Rule 11: like a received change, a batch is judged by the state that it leads to.
        state.check(limits)?;
        // An edit of a register replaces all that is live, so it tells the whole state.
        if register && !told.seen.is_empty() {
            told = state.clone();
        }
        Ok((state, told, events))
    }

    /// Rule 4: no limit applies to a claim or its answer, and there is no other mode.
    fn answer(&self, claimant: &Self, by: u32) -> Outcome<Self> {
        // Rule 6: a claim ahead of the writer is refused like a change that is.
        self.trust(claimant, by)?;
        let mut told = Self::new(self.kind);
        if !self.seen.is_subset(&claimant.seen) {
            // It names every removal, but no record that the claim covers.
            told = self.clone();
            told.live.retain(|at, _| !claimant.seen.contains(at));
            told.seen
                .retain(|at| !claimant.seen.contains(at) || !self.live.contains_key(at));
            return Ok(told);
        }
        // Rule 5: whoever has seen all is told nothing, unless digests differ.
        for station in self.seen.iter().map(|at| at.0).collect::<BTreeSet<_>>() {
            let of = |&(at, _): &(&At, &Row)| at.0 == station;
            let [ours, theirs] =
                [self, claimant].map(|state| state.live.iter().filter(of).collect::<Vec<_>>());
            if ours == theirs {
                continue;
            }
            let known = |at: &&At| at.0 == station;
            let level = ours.len() == theirs.len()
                && claimant
                    .seen
                    .iter()
                    .filter(known)
                    .all(|at| self.seen.contains(at));
            for at in self.seen.iter().filter(known) {
                match self.live.get(at) {
                    Some(_) if !level => {}
                    None => drop(told.seen.insert(*at)),
                    Some(row) => {
                        told.seen.insert(*at);
                        told.withheld.insert(*at, row.clone());
                    }
                }
            }
        }
        Ok(told)
    }

    /// The invariant of every view: whoever has seen every event has seen every retirement.
    ///
    /// So two that have seen the same events have the same live records, whatever both may lack. It
    /// holds for whatever edits lead to, and not for records made by hand.
    fn follows(&self, other: &Self) -> bool {
        let survives = |at: &At| self.live.contains_key(at);
        let retired = |at: &&At| !other.live.contains_key(at);
        !other.seen.is_subset(&self.seen) || !other.seen.iter().filter(retired).any(survives)
    }

    /// Whether an answer brings its claimant all that the whole state would.
    fn is_told_by(&self, answer: &Self, claimant: &Self) -> bool {
        let [mut by_answer, mut by_state] = [claimant.clone(), claimant.clone()];
        by_answer.merge(answer);
        by_state.merge(self);
        by_answer == by_state
    }
}

/// A state, a change, and the events of each edit.
type Edited = (Model, Model, Vec<Vec<At>>);

fn within(resource: Resource, limit: usize, required: usize) -> Outcome<()> {
    if required <= limit {
        return Ok(());
    }
    Err(CollectionError::LimitExceeded {
        resource,
        limit,
        required,
    })
}

/// The ceilings in the order in which they apply.
fn ceilings(limits: CollectionLimits) -> [(Resource, usize); 5] {
    [
        (Resource::Stations, limits.max_stations),
        (Resource::Runs, limits.max_runs),
        (Resource::Live, limits.max_live),
        (Resource::Keys, limits.max_keys),
        (Resource::Versions, limits.max_versions),
    ]
}

/// What limits leave beyond the counts of a state, and plenty where it is `None`.
type Room = [Option<isize>; 5];

fn limits(room: Room, counts: [usize; 5]) -> CollectionLimits {
    let at =
        |nth: usize| room[nth].map_or(usize::MAX, |room| counts[nth].saturating_add_signed(room));
    let mut limits = CollectionLimits::default();
    limits.max_stations = at(0);
    limits.max_runs = at(1);
    limits.max_live = at(2);
    limits.max_keys = at(3);
    limits.max_versions = at(4);
    limits
}

/// What a view can keep.
trait Kept: Canonical + Clone + Debug {}
impl<R: Canonical + Clone + Debug> Kept for R {}

/// What marks the changes of a view.
trait Mark: Clone + Debug + PartialEq {}
impl<F: Clone + Debug + PartialEq> Mark for F {}

type Made<R, F> = Outcome<Applied<Change<R, F>>>;
type Sent<R, F> = Outcome<Change<R, F>>;

/// The methods of a view `O` with records `R` in one shape.
struct Methods<O, R, F: Mark> {
    kind: Kind,
    record: fn(&Row) -> R,
    row: fn(&R) -> Row,
    new: fn(Writer, CollectionLimits) -> O,
    restore: fn(Snapshot<R, F>, Writer, CollectionLimits) -> Outcome<O>,
    edit: fn(&mut O, Edit) -> Made<R, F>,
    batch: fn(&mut O, Vec<Edit>) -> Made<R, F>,
    /// The change of edits that are then dropped.
    draft: fn(&mut O, Vec<Edit>) -> Sent<R, F>,
    receive: fn(&mut O, &Change<R, F>) -> Outcome<bool>,
    claim: fn(&O) -> Claim<F>,
    answer: fn(&O, &Claim<F>) -> Sent<R, F>,
    limits: fn(&O) -> CollectionLimits,
    set_limits: fn(&mut O, CollectionLimits) -> Outcome<()>,
    snapshot: fn(&O) -> Snapshot<R, F>,
    /// Holds every other read to the live records.
    reads: fn(&O, &Live),
}

/// Fills in what all views have alike. An edit in a batch is made by `$edit`.
macro_rules! methods {
    ($view:ident, $kind:ident, $edit:expr, { $($own:tt)+ }) => {
        Methods {
            kind: Kind::$kind,
            new: |writer, limits| $view::new(ID, writer, limits),
            restore: $view::restore,
            batch: |owner, edits| owner.apply_batch(edits.into_iter().map($edit).collect()),
            draft: |owner, edits| {
                let edit = owner.prepare(edits.into_iter().map($edit).collect())?;
                Ok(edit.change().clone())
            },
            receive: $view::receive,
            claim: $view::claim,
            answer: $view::changes_since,
            limits: $view::limits,
            set_limits: $view::set_limits,
            snapshot: |owner| {
                assert_eq!(owner.scope(), ID);
                owner.snapshot()
            },
            $($own)+
        }
    };
}

const REGISTER: Methods<Register, Item, collections::Register> = methods!(
    MultiValueRegister,
    Register,
    |(put, row): Edit| match put {
        true => RegisterEdit::Assign(row.value),
        false => RegisterEdit::Clear,
    },
    {
        record: |row| row.value.clone(),
        row: |value| Entry { key: [].into(), value: value.clone() },
        edit: |owner, (put, row)| if put { owner.assign(row.value) } else { owner.clear() },
        reads: |owner, live| are_versions(owner.read(), owner.versions(), live),
    }
);

const SET: Methods<Set, Item, collections::Set> = methods!(
    ObservedSet,
    Set,
    |(put, row): Edit| match put {
        true => SetEdit::Insert(row.key),
        false => SetEdit::Remove(row.key),
    },
    {
        record: |row| row.key.clone(),
        row: |key| Entry { key: key.clone(), value: [].into() },
        edit: |owner, (put, row)| if put { owner.insert(row.key) } else { owner.remove(&row.key[..]) },
        reads: |owner, live| {
            are_keys(owner.iter(), (owner.len(), owner.is_empty()), live, |key, held| {
                assert!(owner.additions(key).map(at).eq(held.keys().copied()));
                assert!(owner.additions(&key[..]).eq(owner.additions(key)));
                let present = [owner.contains(key), owner.contains(&key[..])];
                assert_eq!(present, [!held.is_empty(); 2]);
            });
            assert_eq!(owner.iter().len(), owner.into_iter().count());
        },
    }
);

const MAP: Methods<Map, Row, collections::Map> = methods!(
    ObservedMap,
    Map,
    |(put, row): Edit| match put {
        true => MapEdit::Put(row.key, row.value),
        false => MapEdit::Remove(row.key),
    },
    {
        record: Row::clone,
        row: Row::clone,
        edit: |owner, (put, row)| match put {
            true => owner.put(row.key, row.value),
            false => owner.remove(&row.key[..]),
        },
        reads: |owner, live| {
            are_keys(owner.keys(), (owner.len(), owner.is_empty()), live, |key, held| {
                are_versions(owner.get(key), owner.versions(key), held);
                are_versions(owner.get(&key[..]), owner.versions(&key[..]), held);
                let present = [owner.contains(key), owner.contains(&key[..])];
                assert_eq!(present, [!held.is_empty(); 2]);
            });
            assert!(owner.into_iter().eq(owner.keys().map(|key| (key, owner.get(key)))));
            assert_eq!(owner.iter().len(), owner.len());
        },
    }
);

/// Holds the reads of a register, or of one key, to the records that it has.
fn are_versions<'a>(
    read: Read<'_, Item>,
    versions: impl Iterator<Item = (Dot, &'a Item)>,
    held: &Live,
) {
    let rows = held.iter().map(|(&at, row)| (at, &row.value));
    assert!(versions.map(|(dot, value)| (at(dot), value)).eq(rows));
    assert_eq!(read.versions(), held.len());
    assert_eq!(read.value().is_some(), held.len() == 1);
    match read {
        Read::Empty => assert!(held.is_empty()),
        Read::One { dot, value } => {
            assert!(held.len() == 1 && held[&at(dot)].value == *value);
            assert_eq!(read.value(), Some(value));
        }
        Read::Concurrent { versions } => assert!(versions > 1 && versions == held.len()),
    }
}

/// Holds the reads of a view with keys to its records, each under its key and no other.
fn are_keys<'a>(
    keys: impl Iterator<Item = &'a Item>,
    (len, is_empty): (usize, bool),
    live: &Live,
    reads: impl Fn(&Item, &Live),
) {
    let all: BTreeSet<&Item> = live.values().map(|row| &row.key).collect();
    assert!(keys.eq(all.iter().copied()));
    assert_eq!((len, is_empty), (all.len(), all.is_empty()));
    for key in [0, 1, 2, 3].map(item) {
        let mut held = live.clone();
        held.retain(|_, row| row.key == key);
        reads(&key, &held);
    }
}

impl<O, R: Kept, F: Mark> Methods<O, R, F> {
    /// Rule 8: a change is made from the records of a domain, not from a kernel.
    fn change(&self, id: Scope, model: &Model) -> Change<R, F> {
        let live = model.live.iter();
        let live = live.map(|(&at, row)| (dot(at), Told::Live((self.record)(row))));
        let withheld = model.withheld.iter();
        let withheld = withheld.map(|(&at, row)| (dot(at), Told::Withheld(self.fingerprint(row))));
        let told = live.chain(withheld).collect();
        let records = domain::Change::from_parts(runs(&model.seen), told);
        Change::new(id, records.unwrap())
    }

    fn fingerprint(&self, row: &Row) -> Fingerprint {
        (self.record)(row).fingerprint()
    }

    /// The live records of a state, which has no others.
    fn live(&self, state: &Change<R, F>) -> Live {
        let rows = state.told().iter().map(|(&dot, told)| match told {
            Told::Live(record) => (at(dot), (self.row)(record)),
            Told::Withheld(_) => panic!("a state withholds {dot:?}"),
        });
        rows.collect()
    }

    /// The whole state, once every other read agrees with it.
    fn whole(&self, owner: &O) -> Snapshot<R, F> {
        let state = (self.snapshot)(owner);
        (self.reads)(owner, &self.live(&state.clone().into()));
        state
    }

    /// The model of a state with a short history.
    fn model(&self, owner: &O) -> Model {
        let whole = Change::from(self.whole(owner));
        Model {
            seen: whole.spans().runs().map(Some).flat_map(dots).collect(),
            live: self.live(&whole),
            ..Model::new(self.kind)
        }
    }

    /// What arrives of a change that a host carries by its parts.
    fn sent(&self, change: &Change<R, F>) -> Change<R, F> {
        let (spans, told) = (change.spans().clone(), change.told().clone());
        let records = domain::Change::from_parts(spans, told).unwrap();
        let read = Change::new(change.scope(), records);
        assert_eq!(read, *change);
        read
    }

    /// What arrives of a claim.
    fn asked(&self, claim: &Claim<F>) -> Claim<F> {
        let (seen, digests) = (claim.holdings().seen(), claim.holdings().digests());
        let holdings = Holdings::from_parts(seen.clone(), digests.clone());
        let read = Claim::new(claim.scope(), holdings);
        assert_eq!(read, *claim);
        read
    }

    /// The whole state, kept by its parts and made again.
    fn kept(&self, owner: &O) -> Snapshot<R, F> {
        let whole = self.whole(owner);
        let read = Snapshot::new(self.sent(&whole.clone().into())).unwrap();
        assert_eq!(read, whole);
        read
    }

    /// Whether a change says what the model does, keeps the very objects, and can be sent.
    fn same(&self, change: &Change<R, F>, model: &Model) {
        self.sent(change);
        assert_eq!((change.scope(), change.spans()), (ID, &runs(&model.seen)));
        assert_eq!(change.is_empty(), model.seen.is_empty());
        assert_eq!(change.told().len(), model.live.len() + model.withheld.len());
        let kept = |one: &Item, other: &Item| one.is_empty() || Rc::ptr_eq(one, other);
        for (&dot, told) in change.told() {
            match told {
                Told::Live(record) => {
                    let (row, held) = ((self.row)(record), &model.live[&at(dot)]);
                    assert_eq!(row, *held);
                    assert!(
                        kept(&row.key, &held.key) && kept(&row.value, &held.value),
                        "another equal item was kept"
                    );
                }
                Told::Withheld(print) => {
                    assert_eq!(*print, self.fingerprint(&model.withheld[&at(dot)]));
                }
            }
        }
    }

    /// The digest of these records at one station, by the definition that [`Digest`] gives.
    fn digest(&self, live: &Live, station: u32) -> Digest {
        let of = live.range((station, 0)..=(station, u64::MAX));
        let mixes = of.clone().map(|(at, row)| {
            let mut z = at.1.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ self.fingerprint(row).to_bits();
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        });
        Digest::new(of.count() as u64, mixes.fold(0, u64::wrapping_add))
    }

    /// Whether an owner is in the state of the model, and claims exactly that.
    fn agrees(&self, owner: &O, model: &Model) {
        self.same(&self.whole(owner).into(), model);
        self.kept(owner);
        let stations = model.live.keys();
        let stations = stations.map(|at| (at.0, self.digest(&model.live, at.0)));
        let holdings = Holdings::from_parts(runs(&model.seen), stations.collect());
        assert_eq!(self.asked(&(self.claim)(owner)), Claim::new(ID, holdings));
    }
}

/// Dots seen, with a name for those still live. No history of edits need lead to it.
type Record = BTreeMap<At, Option<Name>>;

#[derive(Clone, Debug)]
enum Step {
    /// A batch of edits. A single one can go through its own method.
    Edit(Vec<(bool, Name)>, bool),
    /// Takes any earlier change or state, so changes are lost, repeated and reordered.
    Receive(Index),
    /// Answers the present claim of a replica, or that of a new one that holds an earlier change.
    Answer(usize, Option<Index>),
    /// Takes in a record as a change.
    Import(Record),
    /// Takes in an earlier change with other items, as from a second writer at each station.
    Twin(Index),
    /// Goes on from anything told earlier, so a writer can repeat itself.
    Restore(Index, Room),
    /// Raises or tightens the limits of a replica.
    Limit(Room),
}

fn room() -> impl Strategy<Value = Room> {
    prop::array::uniform5(prop::option::weighted(0.3, -1isize..3))
}

/// Keys and values are drawn apart, so that either can be shared without the other.
fn name() -> impl Strategy<Value = Name> {
    (0u8..3, 0u8..3)
}

fn record() -> impl Strategy<Value = Record> {
    let counter = prop_oneof![20 => 1u64..6, 1 => u64::MAX - 2..=u64::MAX];
    let name = prop::option::weighted(0.7, name());
    prop::collection::btree_map((0u32..4, counter), name, 0..8)
}

fn step() -> impl Strategy<Value = Step> {
    let edits = prop::collection::vec((prop::bool::weighted(0.7), name()), 0..6);
    let claim = prop::option::of(any::<Index>());
    prop_oneof![
        5 => (edits, any::<bool>()).prop_map(|(edits, one)| Step::Edit(edits, one)),
        6 => any::<Index>().prop_map(Step::Receive),
        4 => (0usize..3, claim).prop_map(|(from, claim)| Step::Answer(from, claim)),
        3 => record().prop_map(Step::Import),
        1 => any::<Index>().prop_map(Step::Twin),
        2 => (any::<Index>(), room()).prop_map(|(from, room)| Step::Restore(from, room)),
        2 => room().prop_map(Step::Limit),
    ]
}

/// How often the scripts came to each outcome.
#[derive(Debug, Default)]
struct Reached(RefCell<BTreeMap<String, usize>>);

impl Reached {
    fn note(&self, step: &str, outcome: &str) {
        let outcome = format!("{step}: {outcome}");
        *self.0.borrow_mut().entry(outcome).or_default() += 1;
    }

    /// Holds an outcome to that of the model, and returns both unless they refuse.
    fn agree<T, U>(&self, step: &str, actual: Outcome<T>, model: Outcome<U>) -> Option<(T, U)> {
        let (actual, model) = match (actual, model) {
            (Ok(actual), Ok(model)) => return Some((actual, model)),
            (actual, model) => (actual.err(), model.err()),
        };
        assert_eq!(actual, model, "{step}");
        let error = actual.unwrap();
        let (name, code) = (format!("{error:?}"), error.code());
        assert_eq!(name.split(' ').next(), Some(code));
        let refusal = match error {
            CollectionError::LimitExceeded { resource, .. } => format!("{resource:?}"),
            _ => code.into(),
        };
        self.note(step, &refusal);
        None
    }
}

fn run<O, R: Kept, F: Mark>(
    methods: &Methods<O, R, F>,
    start: &Record,
    script: Vec<(usize, u8, Step)>,
    reached: &Reached,
) {
    let row = |name: Name| methods.kind.row(name);
    // A new replica with nothing but this change, under a station that no script uses.
    let alone = |change: &Change<R, F>| {
        let mut owner = (methods.new)(Writer::assume_exclusive(9), open());
        (methods.receive)(&mut owner, change).unwrap();
        owner
    };
    let restore = |change: &Change<R, F>, who, limits| {
        let writer = Writer::assume_exclusive(who as u32);
        (methods.restore)(methods.whole(&alone(change)), writer, limits)
    };
    let start = Model::of(methods.kind, start);
    let first = methods.change(ID, &start);
    let mut owners = [0, 1, 2].map(|who| restore(&first, who, open()).unwrap());
    let mut models = [(); 3].map(|()| start.clone());
    let mut allowed = [open(); 3];
    let mut log = vec![(first, start)];
    for (who, stray, step) in script {
        let (owner, before) = (&mut owners[who], models[who].clone());
        let station = who as u32;
        // Now and then the scope differs in one coordinate.
        let id = match stray {
            0 => Scope { object: 18, ..ID },
            1 => Scope { domain: 24, ..ID },
            2 => Scope {
                generation: 5,
                ..ID
            },
            _ => ID,
        };
        let mismatch = CollectionError::ScopeMismatch {
            expected: ID,
            received: id,
        };
        let scope = if id == ID { Ok(()) } else { Err(mismatch) };
        match step {
            Step::Edit(edits, one) => {
                let edits = edits.into_iter().map(|(put, name)| (put, row(name)));
                let edits: Vec<Edit> = edits.collect();
                let expected = before.edit(station, &edits, allowed[who]);
                let draft = (methods.draft)(owner, edits.clone());
                // Whatever came of the draft, nothing has moved.
                methods.agrees(owner, &before);
                let actual = match &edits[..] {
                    [edit] if one => (methods.edit)(owner, edit.clone()),
                    _ => (methods.batch)(owner, edits.clone()),
                };
                assert_eq!(draft, actual.clone().map(|applied| applied.into_parts().0));
                if let Some((applied, (state, told, events))) =
                    reached.agree("edit", actual, expected)
                {
                    let (change, made) = applied.into_parts();
                    assert!(made.into_iter().map(dots).eq(events));
                    methods.same(&change, &told);
                    let fits = |edits| before.edit(station, edits, allowed[who]).is_ok();
                    let kind = if state == before {
                        "nothing"
                    } else if (1..edits.len()).all(|count| fits(&edits[..count])) {
                        "news"
                    } else {
                        "news, past a limit on the way"
                    };
                    reached.note("edit", kind);
                    models[who] = state;
                    log.push((change, told));
                }
            }
            Step::Receive(change) => {
                let (change, told) = change.get(&log);
                let expected = scope.and_then(|()| before.receive(told, station, allowed[who]));
                let actual = match id == ID {
                    true => (methods.receive)(owner, change),
                    false => (methods.receive)(owner, &methods.change(id, told)),
                };
                if let Some((receipt, state)) = reached.agree("receive", actual, expected) {
                    let changed = state != before;
                    assert_eq!(receipt, changed);
                    reached.note("receive", if changed { "news" } else { "nothing" });
                    models[who] = state;
                }
            }
            Step::Answer(from, claim) => {
                let (claimant, claim) = match claim.map(|claim| claim.get(&log)) {
                    Some((change, told)) => (told.alone(), (methods.claim)(&alone(change))),
                    None => (before.clone(), (methods.claim)(owner)),
                };
                assert_eq!(*claim.holdings().seen(), runs(&claimant.seen));
                let claim = Claim::new(id, claim.holdings().clone());
                let (state, by) = (&models[from], from as u32);
                let expected = scope.and_then(|()| state.answer(&claimant, by));
                let actual = (methods.answer)(&owners[from], &claim);
                if let Some((change, told)) = reached.agree("answer", actual, expected) {
                    methods.same(&change, &told);
                    assert!(state.is_told_by(&told, &claimant));
                    let kind = match (told.withheld.is_empty(), told.live.is_empty()) {
                        (false, _) => "prints",
                        (_, false) => "records",
                        _ if told.seen.is_empty() => "nothing",
                        _ => "removals",
                    };
                    reached.note("answer", kind);
                    log.push((change, told));
                }
            }
            Step::Import(record) => {
                let told = Model::of(methods.kind, &record);
                log.push((methods.change(ID, &told), told));
            }
            Step::Twin(from) => {
                let mut told = from.get(&log).1.clone();
                for row in told.live.values_mut().chain(told.withheld.values_mut()) {
                    // Another value under the same key, where there are values.
                    let part = match methods.kind {
                        Kind::Set => &mut row.key,
                        Kind::Register | Kind::Map => &mut row.value,
                    };
                    *part = [(part[0] + 1) % 3].into();
                }
                log.push((methods.change(ID, &told), told));
            }
            Step::Restore(from, room) => {
                let (change, told) = from.get(&log);
                let state = told.alone();
                let limits = limits(room, state.counts());
                let actual = restore(change, who, limits);
                if let Some((restored, ())) = reached.agree("restore", actual, state.check(limits))
                {
                    (*owner, allowed[who]) = (restored, limits);
                    models[who] = state;
                }
            }
            Step::Limit(room) => {
                let limits = limits(room, before.counts());
                let actual = (methods.set_limits)(owner, limits);
                if reached
                    .agree("limit", actual, before.check(limits))
                    .is_some()
                {
                    allowed[who] = limits;
                }
            }
        }
        methods.agrees(&owners[who], &models[who]);
        // A refused change of limits must not have altered them.
        assert_eq!((methods.limits)(&owners[who]), allowed[who]);
        // Room for none of a resource tells how much of it the owner counts.
        for (nth, count) in models[who].counts().into_iter().enumerate() {
            let mut room = [None; 5];
            room[nth] = Some(-(count as isize));
            let none = limits(room, models[who].counts());
            let actual = (methods.set_limits)(&mut owners[who], none);
            assert_eq!(actual, models[who].check(none));
        }
        (methods.set_limits)(&mut owners[who], allowed[who]).unwrap();
        if models[who] != before {
            let whole = methods.whole(&owners[who]).into();
            log.push((whole, models[who].clone()));
        }
    }
    // Replicas that tell each other all that they hold, and refuse none of it, agree.
    let mut agree = true;
    for (to, from) in [(0, 1), (0, 2), (1, 0), (2, 0)] {
        let whole = methods.whole(&owners[from]).into();
        (methods.set_limits)(&mut owners[to], open()).unwrap();
        let expected = models[to].receive(&models[from], to as u32, open());
        let actual = (methods.receive)(&mut owners[to], &whole);
        match reached.agree("end", actual, expected) {
            Some((_, state)) => models[to] = state,
            None => agree = false,
        }
        methods.agrees(&owners[to], &models[to]);
    }
    if agree {
        let claims = [0, 1, 2].map(|who| (methods.claim)(&owners[who]));
        for (who, claim) in [(0, &claims[1]), (1, &claims[2]), (2, &claims[0])] {
            // Rule 5: level replicas owe each other nothing, whatever was removed.
            assert!((methods.answer)(&owners[who], claim).unwrap().is_empty());
        }
        let [a, b, c] = owners.map(|owner| methods.whole(&owner));
        assert!(a == b && b == c);
        reached.note("end", "agreed");
    }
}

/// Runs the same scripts each time, which between them come to every outcome, and as many new
/// ones.
fn check<O, R: Kept, F: Mark>(methods: &Methods<O, R, F>, outcomes: usize) {
    let script = prop::collection::vec((0usize..3, 0u8..40, step()), 0..40);
    let scripts = (record(), script);
    let run_all = |mut runner: TestRunner| {
        let reached = Reached::default();
        let outcome = runner.run(&scripts, |(start, script)| {
            run(methods, &start, script, &reached);
            Ok(())
        });
        outcome.unwrap();
        reached.0.into_inner()
    };
    let config = ProptestConfig::with_cases(512);
    let same = TestRng::deterministic_rng(RngAlgorithm::ChaCha);
    let reached = run_all(TestRunner::new_with_rng(config.clone(), same));
    assert_eq!(reached.len(), outcomes, "{reached:#?}");
    // A failure is kept beside this file, to be tried first from then on.
    let source_file = Some(file!());
    run_all(TestRunner::new(ProptestConfig {
        source_file,
        ..config
    }));
}

// Edits, changes, restored states and new limits meet every limit. Beside those, there are one more
// refusal of an edit, three of a change and two of a claim, three ways to edit and two to receive,
// four kinds of answer, and three ends.
#[test]
fn a_register_does_as_its_model() {
    check(&REGISTER, 4 * 4 + 18);
}

#[test]
fn a_set_does_as_its_model() {
    check(&SET, 4 * 5 + 18);
}

#[test]
fn a_map_does_as_its_model() {
    check(&MAP, 4 * 5 + 18);
}

type Set = ObservedSet<Item>;
type Register = MultiValueRegister<Item>;
type Map = ObservedMap<Item, Item>;

fn set(station: u32) -> Set {
    ObservedSet::new(
        ID,
        Writer::assume_exclusive(station),
        CollectionLimits::default(),
    )
}

fn register(station: u32) -> Register {
    MultiValueRegister::new(
        ID,
        Writer::assume_exclusive(station),
        CollectionLimits::default(),
    )
}

fn map(station: u32) -> Map {
    ObservedMap::new(
        ID,
        Writer::assume_exclusive(station),
        CollectionLimits::default(),
    )
}

fn limited(change: impl FnOnce(&mut CollectionLimits)) -> CollectionLimits {
    let mut limits = CollectionLimits::default();
    change(&mut limits);
    limits
}

fn over(resource: Resource, limit: usize) -> CollectionError {
    CollectionError::LimitExceeded {
        resource,
        limit,
        required: limit + 1,
    }
}

/// The change of an edit that was made.
fn told<C>(applied: Outcome<Applied<C>>) -> C {
    applied.unwrap().into_parts().0
}

/// One insertion for each key.
fn inserts(keys: impl IntoIterator<Item = Item>) -> Vec<SetEdit<Item>> {
    keys.into_iter().map(SetEdit::Insert).collect()
}

/// The names of the keys present, or of the versions.
fn keys(set: &Set) -> Vec<u8> {
    set.iter().map(|key| key[0]).collect()
}

fn values(register: &Register) -> Vec<u8> {
    register.versions().map(|(_, value)| value[0]).collect()
}

/// Brings the first what the second knows, by one claim.
fn ask(asking: &mut Set, answering: &Set) -> bool {
    let answer = answering.changes_since(&asking.claim()).unwrap();
    asking.receive(&answer).unwrap()
}

/// The state of a set as a domain by itself, which trusts digests.
fn bare(set: &Set) -> Domain<Item> {
    let state = Change::from(set.snapshot());
    let records = domain::Change::from_parts(state.spans().clone(), state.told().clone());
    let mut domain = Domain::new(domain::DomainLimits::default());
    domain.preview(&records.unwrap()).unwrap().commit().unwrap();
    domain
}

/// A change that no edit makes: these dots are gone, and no other is told of.
fn burying(dots: impl IntoIterator<Item = At>) -> SetChange<Item> {
    let spans = dots.into_iter().map(dot).collect();
    let records = domain::Change::from_parts(spans, BTreeMap::new());
    Change::new(ID, records.unwrap())
}

/// Two keys whose digests are equal at the counters 1 and 2.
fn forged_pair() -> [Item; 2] {
    [
        b"approved".as_slice(),
        b"rejected\x9e\x4f\xab\x02\x11\x30\xf2\x51",
    ]
    .map(Item::from)
}

#[test]
fn what_a_lookup_finds_outlives_the_key_it_was_given() {
    let mut set = set(1);
    let mut map = ObservedMap::new(ID, Writer::assume_exclusive(1), CollectionLimits::default());
    set.insert(item(1)).unwrap();
    map.put(item(1), item(2)).unwrap();
    // Each key is gone at the end of its line.
    let additions = set.additions(&item(1).to_vec()[..]);
    let versions = map.versions(&item(1).to_vec()[..]);
    let (read, absent) = (map.get(&item(1).to_vec()[..]), map.get(&item(2)));
    assert_eq!(additions.collect::<Vec<_>>(), [dot((1, 1))]);
    assert_eq!(versions.collect::<Vec<_>>(), [(dot((1, 1)), &item(2))]);
    assert_eq!((read.value(), absent), (Some(&item(2)), Read::Empty));
}

#[test]
fn a_refusal_names_the_resource_as_its_field_is_named() {
    let refusal = over(Resource::Versions, 3);
    let message = "4 versions would exceed the limit of 3";
    assert_eq!(
        (refusal.to_string().as_str(), refusal.code()),
        (message, "LimitExceeded")
    );
}

#[test]
fn a_forged_pair_of_records_hides_no_removal() {
    let pair = forged_pair();
    let mut ada = set(1);
    let both = told(ada.apply_batch(inserts(pair.clone())));
    let [mut bea, mut cyd] = [2, 3].map(set);
    for (set, key) in [(&mut bea, &pair[0]), (&mut cyd, &pair[1])] {
        set.receive(&both).unwrap();
        set.remove(key).unwrap();
    }
    // Each removed the other's key, and nothing in their digests shows it.
    let digest = |set: &Set| set.claim().holdings().digests()[&1];
    assert_eq!(digest(&bea), digest(&cyd));

    // Domains that trust digests pass on the removals without what they removed.
    let (mut one, mut two) = (bare(&bea), bare(&cyd));
    for _ in 0..2 {
        let owed = two.changes_since(&one.claim());
        one.preview(&owed).unwrap().commit().unwrap();
        (one, two) = (two, one);
    }
    assert!(one != two && !one.is_behind(&two.claim()) && !two.is_behind(&one.claim()));

    assert!(ask(&mut bea, &cyd) && ask(&mut cyd, &bea));
    assert!(bea.is_empty() && bea.snapshot() == cyd.snapshot());
}

// Every edit is honest here. An event was lost with each replacement, so its loss shows, although
// the digests of what is live agree.
#[test]
fn a_forged_pair_of_records_hides_no_lost_replacement() {
    let [one, two] = forged_pair();
    let mut ada = set(1);
    let [put_one, put_two] = [&one, &two].map(|key| told(ada.insert(key.clone())));
    let [again_one, again_two] = [&one, &two].map(|key| told(ada.insert(key.clone())));
    let gone = [&one, &two].map(|key| told(ada.remove(key)));
    let [mut bea, mut cyd] = [2, 3].map(set);
    for (set, lucky) in [
        (&mut bea, [&put_one, &again_two]),
        (&mut cyd, [&put_two, &again_one]),
    ] {
        for change in lucky.into_iter().chain(&gone) {
            set.receive(change).unwrap();
        }
    }
    assert!(bea.contains(&one) && cyd.contains(&two));
    let digests = |set: &Set| set.claim().holdings().digests().clone();
    assert_eq!(digests(&bea), digests(&cyd));
    // They need nobody else.
    assert!(ask(&mut bea, &cyd) && ask(&mut cyd, &bea));
    assert!(bea.is_empty() && bea.snapshot() == cyd.snapshot());
    assert_eq!(bea.snapshot(), ada.snapshot());
}

// The premise that `receive` states. An edit ends nothing that others have without a dot of its own.
#[test]
fn a_change_built_by_hand_can_part_replicas_for_good() {
    let mut ada = set(1);
    let both = told(ada.apply_batch(inserts(forged_pair())));
    let [mut bea, mut cyd] = [2, 3].map(set);
    for (set, buried) in [(&mut bea, 1), (&mut cyd, 2)] {
        set.receive(&both).unwrap();
        assert!(set.receive(&burying([(1, buried)])).unwrap());
    }
    assert!(!ask(&mut bea, &cyd) && !ask(&mut cyd, &bea));
    assert_eq!(bea.claim(), cyd.claim());
    assert_ne!(bea.snapshot(), cyd.snapshot());

    // Unless digests were forged too, they show even that.
    assert!(ask(&mut ada, &bea) && ada.snapshot() == bea.snapshot());
}

#[test]
fn a_lost_middle_edit_leaves_no_superseded_version() {
    let mut ada = register(1);
    let first = told(ada.assign(item(1)));
    let _lost = ada.assign(item(2)).unwrap();
    let third = told(ada.assign(item(3)));
    let _lost = ada.assign(item(4)).unwrap();
    let cleared = told(ada.clear());
    for (order, left) in [
        ([&first, &third], vec![3]),
        ([&third, &first], vec![3]),
        ([&first, &cleared], vec![]),
        ([&cleared, &third], vec![]),
    ] {
        let mut bea = register(2);
        for change in order {
            bea.receive(change).unwrap();
        }
        assert_eq!(values(&bea), left);
    }
}

// Nothing is there to remove a second time, so that change is empty and cannot make up for the
// first.
#[test]
fn a_lost_removal_is_made_up_by_a_claim_and_not_by_another() {
    fn check<O, R: Kept, F: Mark>(methods: &Methods<O, R, F>) {
        let [mut ada, mut bea] =
            [1, 2].map(|station| (methods.new)(Writer::assume_exclusive(station), open()));
        let mut edit = |put| told((methods.edit)(&mut ada, (put, methods.kind.row((1, 1)))));
        let [put, _lost, again] = [true, false, false].map(&mut edit);
        (methods.receive)(&mut bea, &put).unwrap();
        assert!(!(methods.receive)(&mut bea, &again).unwrap());
        assert_eq!(methods.model(&bea).live.len(), 1);
        let answer = (methods.answer)(&ada, &(methods.claim)(&bea)).unwrap();
        (methods.receive)(&mut bea, &answer).unwrap();
        assert!(methods.model(&bea).live.is_empty());
    }
    check(&REGISTER);
    check(&SET);
    check(&MAP);
}

// A change names what its own edit replaced, so only the lost one says that the first is gone.
#[test]
fn what_a_lost_edit_replaced_shows_until_a_claim_is_answered() {
    fn check<O, R: Kept, F: Mark>(methods: &Methods<O, R, F>) {
        let [mut ada, mut bea, mut cyd] =
            [1, 2, 3].map(|station| (methods.new)(Writer::assume_exclusive(station), open()));
        let mut edit = |put, value| {
            let edit = (put, methods.kind.row((1, value)));
            told((methods.edit)(&mut ada, edit))
        };
        let [first, lost, third] = [1, 2, 3].map(|value| edit(true, value));
        let gone = edit(false, 0);
        // What each still has is also what it reads as.
        let shown = |owner: &O| methods.model(owner).live.into_keys().collect::<Vec<_>>();
        for change in [&first, &third] {
            (methods.receive)(&mut bea, change).unwrap();
        }
        assert_eq!(shown(&bea), [(1, 1), (1, 5)]);
        (methods.receive)(&mut bea, &gone).unwrap();
        assert_eq!(shown(&bea), [(1, 1)]);
        // Whoever has the lost change can tell, even without knowing of the removal.
        for change in [&first, &lost] {
            (methods.receive)(&mut cyd, change).unwrap();
        }
        let answer = (methods.answer)(&cyd, &(methods.claim)(&bea)).unwrap();
        (methods.receive)(&mut bea, &answer).unwrap();
        assert!(shown(&bea).is_empty());
    }
    check(&SET);
    check(&MAP);
}

#[test]
fn a_put_brings_a_key_back_with_its_value_alone_if_a_removal_missed_it() {
    let [mut ada, mut bea] = [1, 2].map(map);
    bea.receive(&told(ada.put(item(1), item(1)))).unwrap();
    let gone = told(ada.remove(&item(1)));
    let put = told(bea.put(item(1), item(2)));
    assert!(!ada.contains(&item(1)));
    ada.receive(&put).unwrap();
    bea.receive(&gone).unwrap();
    for map in [&ada, &bea] {
        let (dot, value) = (dot((2, 2)), &item(2));
        assert_eq!(map.get(&item(1)), Read::One { dot, value });
    }
    assert_eq!(ada.snapshot(), bea.snapshot());
}

/// One lowercase letter, so most bytes spell none.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Letter(u8);

impl domain::Record for Letter {
    fn fingerprint(&self) -> Fingerprint {
        Fingerprint::of(&[self.0])
    }
}

impl Canonical for Letter {
    fn encode(&self, out: &mut Vec<u8>) {
        out.push(self.0);
    }

    fn decode(bytes: &[u8]) -> Option<Self> {
        match bytes {
            [letter @ b'a'..=b'z'] => Some(Self(*letter)),
            _ => None,
        }
    }
}

#[test]
fn an_entry_has_one_spelling_and_reads_no_other() {
    let spelled = |entry: &Entry<Vec<u8>, Vec<u8>>| {
        // It is added to what is there.
        let mut out = b"before".to_vec();
        entry.encode(&mut out);
        let spelling = out.split_off(6);
        assert_eq!(
            (&out[..], entry.fingerprint()),
            (&b"before"[..], Fingerprint::of(&spelling))
        );
        spelling
    };
    let entry = |key: &[u8], value: &[u8]| Entry {
        key: key.to_vec(),
        value: value.to_vec(),
    };
    assert_eq!(spelled(&entry(b"a", b"bc")), b"\0\0\0\x01abc");
    assert_eq!(spelled(&entry(b"ab", b"c")), b"\0\0\0\x02abc");
    assert_eq!(spelled(&entry(&[7; 258], b""))[..4], [0, 0, 1, 2]);
    // Every length that the key can be said to have, before every number of bytes.
    let bytes = *b"abcdef";
    for length in [0, 1, 2, 3, 4, 5, 6, 7, 1 << 8, 1 << 24, u32::MAX] {
        for count in 0..=bytes.len() {
            let spelling = [&length.to_be_bytes(), &bytes[..count]].concat();
            let read = Entry::<Vec<u8>, Vec<u8>>::decode(&spelling);
            assert_eq!(read.is_some(), length as usize <= count);
            assert!(read.is_none_or(|entry| spelled(&entry) == spelling));
        }
        for cut in 0..4 {
            assert_eq!(
                Entry::<Vec<u8>, Vec<u8>>::decode(&length.to_be_bytes()[..cut]),
                None
            );
        }
    }
    // Neither part may be one that its own type refuses.
    let letters = |spelling: &[u8]| Entry::<Letter, Letter>::decode(spelling);
    let both = Entry {
        key: Letter(b'k'),
        value: Letter(b'v'),
    };
    assert_eq!(letters(b"\0\0\0\x01kv"), Some(both));
    for wrong in [
        &b"\0\0\0\x01Kv"[..],
        b"\0\0\0\x01kV",
        b"\0\0\0\0kv",
        b"\0\0\0\x02kv",
        b"\0\0\0\x01kvv",
    ] {
        assert_eq!(letters(wrong), None);
    }
}

// Without the length, both of these would be `abc`.
#[test]
fn entries_whose_bytes_run_together_are_told_apart() {
    let [one, other] = [("a", "bc"), ("ab", "c")]
        .map(|(key, value)| [key, value].map(|part| Item::from(part.as_bytes())));
    let [mut ada, mut twin, mut bea] = [1, 1, 2].map(map);
    let put = |map: &mut Map, [key, value]: &[Item; 2]| told(map.put(key.clone(), value.clone()));
    let [ours, theirs] = [put(&mut ada, &one), put(&mut twin, &other)];
    assert_ne!(ada.claim(), twin.claim());
    bea.receive(&ours).unwrap();
    let conflict = CollectionError::Conflict { dot: dot((1, 1)) };
    assert_eq!(bea.receive(&theirs), Err(conflict));
    put(&mut bea, &other);
    for [key, value] in [&one, &other] {
        assert!(matches!(bea.get(key), Read::One { value: held, .. } if held == value));
    }
}

#[test]
fn a_gap_costs_one_run_however_much_is_beyond_it() {
    let mut ada = set(1);
    let mut bea = set(2);
    bea.set_limits(limited(|limits| limits.max_runs = 1))
        .unwrap();
    let lost = told(ada.insert(item(0)));
    let nine = told(ada.apply_batch(inserts((1..=9).map(item))));
    let _lost = ada.insert(item(0)).unwrap();
    let last = told(ada.insert(item(10)));
    bea.receive(&nine).unwrap();
    let before = bea.snapshot();
    assert_eq!(bea.receive(&last), Err(over(Resource::Runs, 1)));
    assert_eq!(bea.snapshot(), before);
    // What fills a gap costs nothing.
    bea.receive(&lost).unwrap();
    assert_eq!(bea.claim().holdings().seen().run_count(), 1);
}

#[test]
fn a_change_is_judged_by_the_state_it_leads_to() {
    let tight = limited(|limits| (limits.max_live, limits.max_runs) = (2, 1));
    let mut ada = set(1);
    let mut bea = ObservedSet::new(ID, Writer::assume_exclusive(2), tight);
    let three = told(ada.apply_batch(inserts([0, 1, 2].map(item))));
    assert_eq!(bea.receive(&three), Err(over(Resource::Live, 2)));
    let cut = told(ada.remove(&item(1)));
    // By itself it has two runs, and here it has two as well.
    assert_eq!(cut.spans().run_count(), 2);
    assert_eq!(bea.receive(&cut), Err(over(Resource::Runs, 1)));

    // The same changes fit once the state that they lead to does.
    bea.receive(&ada.snapshot().into()).unwrap();
    assert_eq!(three.told().len(), 3);
    assert!(!bea.receive(&three).unwrap() && !bea.receive(&cut).unwrap());
    assert_eq!(bea.snapshot(), ada.snapshot());
}

#[test]
fn an_answer_may_have_more_runs_than_either_replica_may_hold() {
    let tight = limited(|limits| limits.max_runs = 1);
    let [mut ada, mut bea] =
        [1, 2].map(|station| ObservedSet::new(ID, Writer::assume_exclusive(station), tight));
    let eight = told(ada.apply_batch(inserts((0..8).map(item))));
    bea.receive(&eight).unwrap();
    // One unbroken history, in which gone and live dots take turns.
    for name in [0, 2, 4, 6] {
        ada.remove(&item(name)).unwrap();
    }
    assert_eq!(ada.claim().holdings().seen().run_count(), 1);
    let answer = ada.changes_since(&bea.claim()).unwrap();
    // Four gone keys apart, and the four removals together.
    assert_eq!((answer.spans().run_count(), answer.told().len()), (5, 0));
    assert!(bea.receive(&answer).unwrap());
    assert_eq!(keys(&bea), [1, 3, 5, 7]);
    assert_eq!(bea.snapshot(), ada.snapshot());
}

#[test]
fn an_insertion_replaces_the_additions_it_saw_and_no_others() {
    let (mut ada, mut bea) = (set(1), set(2));
    for _ in 0..3 {
        ada.insert(item(1)).unwrap();
    }
    let apart = told(bea.insert(item(1)));
    ada.receive(&apart).unwrap();
    let names = |set: &Set| set.additions(&item(1)).map(at).collect::<Vec<_>>();
    assert_eq!(names(&ada), [(1, 5), (2, 1)]);
    let change = told(ada.insert(item(1)));
    let spans = [(1, 5), (1, 6), (1, 7), (2, 1)].into();
    assert_eq!(*change.spans(), runs(&spans));
    assert_eq!(names(&ada), [(1, 7)]);
}

// Why a newer addition does not retire an older one of its station. Only one of these has seen both,
// and would then know of a removal of which neither has seen the event.
#[test]
fn replicas_that_lack_the_same_event_hold_the_same_records() {
    let [mut ada, mut bea, mut cyd] = [1, 2, 3].map(set);
    let first = told(ada.insert(item(1)));
    let _lost = ada.remove(&item(1)).unwrap();
    let again = told(ada.insert(item(1)));
    let gone = told(ada.remove(&item(1)));
    for change in [&first, &again, &gone] {
        bea.receive(change).unwrap();
    }
    for change in [&first, &gone] {
        cyd.receive(change).unwrap();
    }
    assert_eq!(bea.claim().holdings().seen(), cyd.claim().holdings().seen());
    assert_eq!(bea.snapshot(), cyd.snapshot());
    assert!(ask(&mut bea, &ada) && ask(&mut cyd, &ada));
    assert!(bea.is_empty() && cyd.is_empty());
}

/// The counters of the events of each edit.
fn counters<C>(applied: &Applied<C>) -> Vec<Vec<u64>> {
    let counters = |run| dots(run).into_iter().map(|at| at.1).collect();
    applied.events().iter().copied().map(counters).collect()
}

#[test]
fn an_insertion_of_a_present_key_is_a_removal_and_an_insertion() {
    let [mut one, mut two] = [1, 1].map(set);
    for set in [&mut one, &mut two] {
        set.insert(item(1)).unwrap();
    }
    let put = SetEdit::Insert(item(1));
    let at_once = one.insert(item(1)).unwrap();
    let in_turn = two.apply_batch(vec![SetEdit::Remove(item(1)), put.clone()]);
    let in_turn = in_turn.unwrap();
    assert_eq!(at_once.change(), in_turn.change());
    assert_eq!(one.snapshot(), two.snapshot());
    // The same events, of one edit or of two.
    assert_eq!(counters(&at_once), [[2, 3]]);
    assert_eq!(counters(&in_turn), [[2], [3]]);
}

#[test]
fn an_edit_that_leaves_all_as_it_was_makes_no_event() {
    fn check<O, R: Kept, F: Mark>(methods: &Methods<O, R, F>) {
        // Its writer has no counter left, and there is no room for its station.
        let limits = limits([Some(0); 5], [1, 1, 0, 0, 0]);
        let mut spent = after(methods, (1, u64::MAX), 1, open());
        let mut full = after(methods, (2, 1), 1, open());
        (methods.set_limits)(&mut full, limits).unwrap();
        for owner in [&mut spent, &mut full] {
            let before = methods.whole(owner);
            let cut = (false, methods.kind.row((1, 1)));
            let one = (methods.edit)(owner, cut.clone()).unwrap();
            let two = (methods.batch)(owner, vec![cut.clone(), cut]).unwrap();
            let none = (methods.batch)(owner, vec![]).unwrap();
            assert_eq!(
                [&one, &two, &none].map(|made| made.events().len()),
                [1, 2, 0]
            );
            for made in [one, two, none] {
                assert!(made.change().is_empty() && made.events().iter().all(Option::is_none));
            }
            assert_eq!(methods.whole(owner), before);
        }
    }
    check(&REGISTER);
    check(&SET);
    check(&MAP);
    // Among others it still has its place.
    let mut ada = set(1);
    let [cut, put] = [SetEdit::Remove(item(2)), SetEdit::Insert(item(1))];
    let made = ada.apply_batch(vec![cut.clone(), put, cut]).unwrap();
    assert_eq!(counters(&made), [vec![], vec![1], vec![]]);
}

// It never left the writer, so nobody can miss its end.
#[test]
fn what_a_batch_adds_and_removes_again_ends_without_an_event() {
    let mut ada = set(1);
    ada.insert(item(1)).unwrap();
    let [put, cut] = [SetEdit::Insert(item(1)), SetEdit::Remove(item(1))];
    // The first event ends what was there before.
    let made = ada.apply_batch(vec![put.clone(), put.clone(), put.clone(), cut.clone()]);
    let made = made.unwrap();
    assert_eq!(counters(&made), [vec![2, 3], vec![4], vec![5], vec![]]);
    assert_eq!(made.change().spans().len(), 5);
    assert!(ada.is_empty() && made.change().told().is_empty());
    // Its dots are spent all the same, so that no other record can have them.
    let made = ada.apply_batch(vec![put.clone(), cut]).unwrap();
    assert_eq!(counters(&made), [vec![6], vec![]]);
    assert!(!made.change().is_empty() && made.change().told().is_empty());
    assert_eq!(counters(&ada.insert(item(1)).unwrap()), [[7]]);

    let mut one = register(1);
    one.assign(item(1)).unwrap();
    let made = one.apply_batch(vec![RegisterEdit::Assign(item(2)), RegisterEdit::Clear]);
    assert_eq!(counters(&made.unwrap()), [vec![2], vec![]]);
    assert_eq!(one.read(), Read::Empty);
}

#[test]
fn an_insertion_of_a_present_key_needs_two_counters() {
    let mut ada = after(&SET, (1, u64::MAX - 2), 1, open());
    ada.insert(item(1)).unwrap();
    let before = ada.snapshot();
    let put = SetEdit::Insert(item(1));
    let spent = CollectionError::CounterExhausted { station: 1 };
    assert_eq!(ada.insert(item(1)), Err(spent));
    assert_eq!(ada.apply_batch(vec![put.clone()]), Err(spent));
    assert_eq!(ada.prepare(vec![put]).unwrap_err(), spent);
    assert_eq!(ada.snapshot(), before);
    assert_eq!(counters(&ada.remove(&item(1)).unwrap()), [[u64::MAX]]);
    assert!(ada.is_empty());
}

#[test]
fn an_answer_suits_its_claimant_and_a_snapshot_anyone() {
    let mut ada = set(1);
    let [mut bea, mut cyd, mut dee] = [2, 3, 4].map(set);
    bea.receive(&told(ada.insert(item(1)))).unwrap();
    ada.insert(item(2)).unwrap();
    let answer = ada.changes_since(&bea.claim()).unwrap();
    for set in [&mut bea, &mut cyd] {
        set.receive(&answer).unwrap();
    }
    dee.receive(&ada.snapshot().into()).unwrap();
    assert_eq!(
        [&bea, &cyd, &dee].map(keys),
        [vec![1, 2], vec![2], vec![1, 2]]
    );
    // Whoever got it by mistake still knows that it lacks something.
    assert!(ask(&mut cyd, &ada) && cyd.snapshot() == ada.snapshot());
}

#[test]
fn a_state_that_withholds_a_record_is_no_snapshot() {
    let mut ada = set(1);
    ada.insert(item(1)).unwrap();
    let whole = Change::from(ada.snapshot());
    assert_eq!(Snapshot::new(whole.clone()), Some(ada.snapshot()));
    let withheld = [(dot((1, 1)), Told::Withheld(item(1).fingerprint()))];
    let records = domain::Change::from_parts(whole.spans().clone(), withheld.into());
    let part: SetChange<Item> = Change::new(ID, records.unwrap());
    assert_eq!(Snapshot::new(part), None);
}

// Why the answers of one replica are not to be passed on to another.
#[test]
fn an_answer_in_the_wrong_hands_can_tell_of_a_removal_and_not_of_what_it_removed() {
    let [mut ada, mut bea, mut cyd, mut dee] = [1, 2, 3, 4].map(set);
    let put = told(ada.insert(item(1)));
    for set in [&mut bea, &mut cyd, &mut dee] {
        set.receive(&put).unwrap();
    }
    cyd.receive(&told(bea.remove(&item(1)))).unwrap();
    bea.insert(item(2)).unwrap();
    // It knows all that is known here, and more of its own station, which is all that is told.
    let answer = cyd.changes_since(&bea.claim()).unwrap();
    assert_eq!(*answer.spans(), runs(&[(2, 1)].into()));
    dee.receive(&answer).unwrap();
    // Now it has seen every event and still shows the key, so only the digests help.
    assert_eq!(dee.claim().holdings().seen(), cyd.claim().holdings().seen());
    assert!(cyd.is_empty() && dee.contains(&item(1)));
    assert!(ask(&mut dee, &cyd) && dee.is_empty());
}

#[test]
fn a_peer_with_more_history_than_the_limits_allow_is_answered() {
    let tight = limited(|limits| (limits.max_stations, limits.max_runs) = (1, 1));
    let mut ada = ObservedSet::new(ID, Writer::assume_exclusive(1), tight);
    let mut bea = set(2);
    ada.insert(item(1)).unwrap();
    for station in 3..6 {
        let mut other = set(station);
        other.insert(item(2)).unwrap();
        bea.receive(&told(other.insert(item(3)))).unwrap();
    }
    assert!(ada.receive(&bea.snapshot().into()).is_err());
    assert!(ask(&mut bea, &ada) && bea.contains(&item(1)));
}

#[test]
fn a_peer_that_knows_the_writer_better_is_refused() {
    let mut ada = set(1);
    let old = ada.snapshot();
    let first = told(ada.insert(item(1)));
    let mut stale = ObservedSet::restore(
        old,
        Writer::assume_exclusive(1),
        CollectionLimits::default(),
    );
    let stale = stale.as_mut().unwrap();
    let ahead = CollectionError::WriterBehind {
        station: 1,
        held: 0,
        incoming: 1,
    };
    assert_eq!(stale.changes_since(&ada.claim()), Err(ahead));
    assert_eq!(stale.receive(&first), Err(ahead));
    // Under another station the same state is a peer like any other.
    let mut other = set(2);
    assert!(other.receive(&first).is_ok() && stale.changes_since(&set(2).claim()).is_ok());
}

#[test]
fn each_ceiling_of_keys_and_versions_refuses_before_anything_moves() {
    let two = |limits: &mut CollectionLimits| (limits.max_keys, limits.max_versions) = (2, 2);
    let mut ada = ObservedSet::new(ID, Writer::assume_exclusive(1), limited(two));
    ada.apply_batch(inserts([1, 2].map(item))).unwrap();
    let mut others = [2, 3].map(set);
    let changes = others.each_mut().map(|set| told(set.insert(item(1))));
    ada.receive(&changes[0]).unwrap();
    let crowded = ada.snapshot();
    assert_eq!(ada.receive(&changes[1]), Err(over(Resource::Versions, 2)));
    let third = told(others[0].insert(item(3)));
    assert_eq!(ada.receive(&third), Err(over(Resource::Keys, 2)));
    assert_eq!(ada.insert(item(3)), Err(over(Resource::Keys, 2)));
    assert_eq!(ada.snapshot(), crowded);
    // An insertion resolves the crowd.
    ada.insert(item(1)).unwrap();
    ada.receive(&changes[1]).unwrap();
    assert_eq!(keys(&ada), [1, 2]);

    let mut one = MultiValueRegister::new(ID, Writer::assume_exclusive(1), limited(two));
    let mut others = [2, 3, 4].map(register);
    let [first, second, third] = others.each_mut().map(|other| told(other.assign(item(1))));
    one.receive(&first).unwrap();
    one.receive(&second).unwrap();
    assert_eq!(one.receive(&third), Err(over(Resource::Versions, 2)));
    assert_eq!(values(&one), [1, 1]);
}

#[test]
fn a_batch_may_pass_a_limit_on_its_way_to_a_state_that_fits() {
    let [insert, remove] = [SetEdit::Insert(item(3)), SetEdit::Remove(item(1))];
    for (resource, full) in [
        (Resource::Live, limited(|limits| limits.max_live = 2)),
        (Resource::Keys, limited(|limits| limits.max_keys = 2)),
    ] {
        for batch in [[&insert, &remove], [&remove, &insert]] {
            let mut ada = ObservedSet::new(ID, Writer::assume_exclusive(1), full);
            ada.apply_batch(inserts([1, 2].map(item))).unwrap();
            assert_eq!(ada.insert(item(3)), Err(over(resource, 2)));
            ada.apply_batch(batch.map(Clone::clone).into()).unwrap();
            assert_eq!(keys(&ada), [2, 3]);
        }
    }
    // Nothing need be left at all.
    let mut none = register(1);
    none.set_limits(limited(|limits| limits.max_live = 0))
        .unwrap();
    let assign = RegisterEdit::Assign(item(1));
    let refused = none.apply_batch(vec![RegisterEdit::Clear, assign.clone()]);
    assert_eq!(refused, Err(over(Resource::Live, 0)));
    none.apply_batch(vec![assign, RegisterEdit::Clear]).unwrap();
}

/// Edits of a batch, and another order of them that keeps the edits of each key in order.
fn orders() -> impl Strategy<Value = [Vec<Edit>; 2]> {
    let edits = prop::collection::vec((any::<bool>(), (0u8..5, 0u8..3)), 0..8);
    let both = edits.prop_flat_map(|edits| (Just(edits.clone()), Just(edits).prop_shuffle()));
    both.prop_map(|(edits, turns)| {
        let mut left = edits.clone();
        let turns = turns.into_iter().map(|(_, (key, _))| {
            let next = left.iter().position(|edit| edit.1.0 == key);
            left.remove(next.unwrap())
        });
        let other = turns.collect();
        [edits, other].map(|edits| {
            let edits = edits.into_iter();
            edits
                .map(|(put, name)| (put, Kind::Map.row(name)))
                .collect()
        })
    })
}

// Only the edits of one key depend on each other, so nothing else can tell the orders apart.
#[test]
fn the_order_of_edits_to_different_keys_decides_nothing() {
    let room = prop::array::uniform5(prop::option::weighted(0.4, 0isize..3));
    // The same edits each time, which come to every way below.
    let same = TestRng::deterministic_rng(RngAlgorithm::ChaCha);
    let ways = RefCell::new([0; 3]);
    let outcome = TestRunner::new_with_rng(ProptestConfig::with_cases(1_024), same).run(
        &(record(), orders(), room),
        |(start, both, room)| {
            let mut whole = (MAP.new)(Writer::assume_exclusive(9), open());
            let start = Model::of(Kind::Map, &start);
            whole.receive(&MAP.change(ID, &start)).unwrap();
            let limits = limits(room, start.counts());
            let [one, other] = both.each_ref().map(|edits| {
                let writer = Writer::assume_exclusive(1);
                let mut map = ObservedMap::restore(whole.snapshot(), writer, limits).unwrap();
                let made = (MAP.batch)(&mut map, edits.clone())?;
                let values = |key| map.versions(key).map(|(_, value)| value.clone());
                let left = map
                    .keys()
                    .map(|key| (key.clone(), values(key).collect::<Vec<_>>()));
                let seen = map.claim().holdings().seen().clone();
                Ok::<_, CollectionError>((
                    left.collect::<Vec<_>>(),
                    made.change().spans().clone(),
                    seen,
                ))
            });
            assert_eq!(one, other);
            // Whether an order would be refused if every edit had to fit.
            let stops = |edits: &Vec<Edit>| {
                (1..edits.len()).any(|count| start.edit(1, &edits[..count], limits).is_err())
            };
            let way = match one {
                Err(_) => 0,
                Ok(_) if stops(&both[0]) == stops(&both[1]) => 1,
                Ok(_) => 2,
            };
            ways.borrow_mut()[way] += 1;
            Ok(())
        },
    );
    outcome.unwrap();
    assert!(ways.into_inner().into_iter().all(|count| count > 0));
}

/// A writer that goes on after this one run of dots, all of them gone.
fn after<O, R: Kept, F: Mark>(
    methods: &Methods<O, R, F>,
    (station, last): At,
    writer: u32,
    limits: CollectionLimits,
) -> O {
    let run = Run::new(dot((station, 1)), dot((station, last))).unwrap();
    let past = domain::Change::from_parts([run].into_iter().collect(), BTreeMap::new());
    let mut owner = (methods.new)(Writer::assume_exclusive(9), open());
    (methods.receive)(&mut owner, &Change::new(ID, past.unwrap())).unwrap();
    let writer = Writer::assume_exclusive(writer);
    (methods.restore)(methods.whole(&owner), writer, limits).unwrap()
}

/// Room for this many stations and runs, and one record.
fn narrow(stations: usize) -> CollectionLimits {
    limits([Some(0); 5], [stations, stations, 1, 1, 1])
}

#[test]
fn a_long_history_is_never_walked() {
    fn check<O, R: Kept, F: Mark>(methods: &Methods<O, R, F>) {
        let mut alice = after(methods, (7, u64::MAX), 1, narrow(2));
        let mut bob = (methods.new)(Writer::assume_exclusive(2), narrow(2));
        let answer = |alice: &O, bob: &O| (methods.answer)(alice, &(methods.claim)(bob)).unwrap();
        let row = |name| methods.kind.row((name, name));
        let level = |alice: &O, bob: &O| {
            assert_eq!(methods.whole(alice), methods.whole(bob));
            assert!(answer(alice, bob).is_empty());
        };
        (methods.edit)(&mut alice, (true, row(1))).unwrap();
        let old = answer(&alice, &bob);
        (methods.receive)(&mut bob, &old).unwrap();
        level(&alice, &bob);
        // The old state again, then a new one, now that both hold the long history.
        let gone = told((methods.edit)(&mut alice, (false, row(1))));
        (methods.receive)(&mut bob, &gone).unwrap();
        assert!(!(methods.receive)(&mut bob, &old).unwrap());
        level(&alice, &bob);
        (methods.edit)(&mut alice, (true, row(2))).unwrap();
        let new = answer(&alice, &bob);
        (methods.receive)(&mut bob, &new).unwrap();
        level(&alice, &bob);
    }
    let (done, wait) = mpsc::channel();
    thread::spawn(move || {
        check(&REGISTER);
        check(&SET);
        check(&MAP);
        let _ = done.send(());
    });
    wait.recv_timeout(Duration::from_secs(5)).unwrap();
}

#[test]
fn a_refused_edit_uses_no_counter_and_the_last_counter_is_used_once() {
    fn check<O, R: Kept, F: Mark>(methods: &Methods<O, R, F>) {
        // One unbroken history, which no model can list.
        let mut none = narrow(1);
        (none.max_live, none.max_keys, none.max_versions) = (0, 0, 0);
        let mut owner = after(methods, (1, u64::MAX - 1), 1, none);
        // The same edits in one call, in a batch, and as a draft.
        let refused = |owner: &mut O, edits: &[Edit], error: CollectionError| {
            let before = methods.whole(owner);
            if let [edit] = edits {
                assert_eq!((methods.edit)(owner, edit.clone()).unwrap_err(), error);
            }
            let batch = (methods.batch)(owner, edits.to_vec());
            assert_eq!(batch.unwrap_err(), error);
            let draft = (methods.draft)(owner, edits.to_vec());
            assert_eq!(draft.unwrap_err(), error);
            assert_eq!(methods.whole(owner), before);
        };
        let spent = CollectionError::CounterExhausted { station: 1 };
        let row = |name| methods.kind.row((name, name));
        let [put, cut] = [true, false].map(|put| (put, row(7)));
        refused(&mut owner, slice::from_ref(&put), over(Resource::Live, 0));
        (methods.set_limits)(&mut owner, narrow(1)).unwrap();
        // The first of these fits, and the second has no counter left.
        refused(&mut owner, &[put.clone(), put.clone()], spent);
        let last = (methods.edit)(&mut owner, put).unwrap();
        assert_eq!(counters(&last), [[u64::MAX]]);
        // Another key is over the limit as well, but no limit can help a spent writer.
        refused(&mut owner, &[(true, row(9))], spent);
        refused(&mut owner, &[cut], spent);
    }
    check(&REGISTER);
    check(&SET);
    check(&MAP);
}

#[test]
fn a_prepared_edit_moves_nothing_until_it_commits() {
    let mut ada = set(1);
    ada.insert(item(1)).unwrap();
    let before = ada.snapshot();
    let edits = vec![SetEdit::Remove(item(1)), SetEdit::Insert(item(2))];
    let dropped = ada.prepare(edits.clone()).unwrap().change().clone();
    assert_eq!((ada.snapshot(), keys(&ada)), (before, vec![1]));
    // Its dots were not spent.
    let edit = ada.prepare(edits).unwrap();
    assert_eq!(edit.change(), &dropped);
    let announced = edit.events().to_vec();
    let applied = edit.commit();
    assert_eq!(applied.change(), &dropped);
    assert_eq!(applied.events(), announced);
    assert_eq!(counters(&applied), [[2], [3]]);
    assert_eq!(keys(&ada), [2]);
}

#[test]
fn bytes_have_one_spelling_in_every_container() {
    fn check<T: Canonical + Ord + Clone + Debug>(claims: &mut Vec<Claim<collections::Set>>) {
        let mut set =
            ObservedSet::new(ID, Writer::assume_exclusive(1), CollectionLimits::default());
        for bytes in [&b""[..], b"\0", b"eightlong", b"\xff"] {
            let (item, mut spelling) = (T::decode(bytes).unwrap(), Vec::new());
            item.encode(&mut spelling);
            assert_eq!(
                (&spelling[..], item.fingerprint()),
                (bytes, Fingerprint::of(bytes))
            );
            set.insert(item).unwrap();
        }
        claims.push(set.claim());
    }
    let mut claims = Vec::new();
    check::<Vec<u8>>(&mut claims);
    check::<Box<[u8]>>(&mut claims);
    check::<Rc<[u8]>>(&mut claims);
    check::<Arc<[u8]>>(&mut claims);
    assert!(claims.iter().all(|claim| *claim == claims[0]));
}

#[test]
fn an_edit_costs_the_same_in_any_set() {
    let costs = [100, 10_000_u32].map(|count| {
        let key = |at: u32| Item::from(at.to_be_bytes());
        let (mut ada, mut bea) = (set(1), set(2));
        let all = inserts((0..count).map(key));
        bea.receive(&told(ada.apply_batch(all))).unwrap();
        assert_eq!(bea.len(), count as usize);
        // Some of these split a tree node, so look at the worst of many.
        let worst = (0..64).map(|at| {
            let usage = allocation_counter::measure(|| {
                bea.receive(&told(ada.insert(key(count + at)))).unwrap();
                bea.receive(&told(ada.insert(key(at)))).unwrap();
                bea.receive(&told(ada.remove(&key(at)))).unwrap();
                assert!(!ask(&mut bea, &ada));
            });
            (usage.count_total, usage.bytes_total)
        });
        worst.max().unwrap()
    });
    for (count, bytes) in costs {
        assert!(count < 100 && bytes < 32 * 1024, "{costs:?}");
    }
}

#[test]
fn an_assignment_copies_its_value_once_and_never_an_older_one() {
    const LEN: usize = 1 << 20;
    let mut ada = MultiValueRegister::new(ID, Writer::assume_exclusive(1), open());
    for byte in [1, 2] {
        let value = vec![byte; LEN];
        let copied = allocation_counter::measure(|| drop(ada.assign(value).unwrap()));
        let copied = copied.bytes_total as usize;
        assert!((LEN..LEN + LEN / 2).contains(&copied), "{copied}");
    }
}

#[test]
fn replicas_and_changes_of_shared_items_cross_threads() {
    fn check<T: Send + Sync + 'static>() {}
    type Shared = Arc<[u8]>;
    check::<(MultiValueRegister<Shared>, ObservedSet<Shared>)>();
    check::<(
        ObservedMap<Shared, Shared>,
        MapChange<Shared, Shared>,
        Claim<collections::Register>,
    )>();
}

#[test]
fn a_key_gives_back_the_room_of_additions_that_it_lost() {
    const STATIONS: u32 = 256;
    let heap = |build: &dyn Fn() -> Set| {
        let mut kept = None;
        let usage = allocation_counter::measure(|| kept = Some(build()));
        (kept.unwrap(), usage.bytes_current)
    };
    for left in [1, 8] {
        // One key after another is contested, and then settled but for the first few additions.
        let (grown, held) = heap(&|| {
            let mut ada = set(1);
            for key in 1..=64 {
                let rows = (2..2 + STATIONS).map(|by| (dot((by, key)), item(key as u8)));
                let rows: BTreeMap<_, _> = rows.map(|(dot, key)| (dot, Told::Live(key))).collect();
                let spans = rows.keys().copied().collect();
                let records = domain::Change::from_parts(spans, rows).unwrap();
                ada.receive(&Change::new(ID, records)).unwrap();
                let settled = (2 + left..2 + STATIONS).map(|by| (by, key));
                ada.receive(&burying(settled)).unwrap();
            }
            ada
        });
        let state = grown.snapshot();
        let (_, needed) =
            heap(&|| Set::restore(state.clone(), Writer::assume_exclusive(1), open()).unwrap());
        assert!(held < needed * 2, "{left}: {held} for {needed}");
    }
}

/// What a claimant makes of its digests.
#[derive(Clone, Copy, Debug)]
enum Forgery {
    None,
    /// They are those of the answerer, which hides all that they could show.
    Agree,
    Arbitrary(u64, u64),
}

/// One step of replicas that only edit and exchange.
#[derive(Clone, Debug)]
enum Op {
    Edit(Vec<(bool, Name)>),
    /// Delivers any earlier change, so changes are lost, late and repeated.
    Deliver(Index),
    /// Keeps a claim, to be answered later or never.
    Claim,
    /// Answers a claim kept by some replica, and gives the answer to it or to this one.
    Answer(Index, Forgery, bool),
}

fn op() -> impl Strategy<Value = Op> {
    let forgery = prop_oneof![
        Just(Forgery::None),
        Just(Forgery::Agree),
        (0u64..4, any::<u64>()).prop_map(|(live, sum)| Forgery::Arbitrary(live, sum)),
    ];
    let edits = prop::collection::vec((prop::bool::weighted(0.6), name()), 1..4);
    prop_oneof![
        5 => edits.prop_map(Op::Edit),
        4 => any::<Index>().prop_map(Op::Deliver),
        2 => Just(Op::Claim),
        3 => (any::<Index>(), forgery, prop::bool::weighted(0.1))
            .prop_map(|(claim, forgery, astray)| Op::Answer(claim, forgery, astray)),
    ]
}

/// Holds an answer to a claim, with these digests, to all that the whole state tells. All of them
/// cross as frames.
///
/// Digests matter only to a claimant that has seen every event. Then they are left alone, unless
/// `exact` says that it has seen every retirement too.
fn repairs<O, R: Kept, F: Mark>(
    methods: &Methods<O, R, F>,
    (asking, station): (&O, u32),
    answering: &O,
    claim: &Claim<F>,
    (forgery, exact): (Forgery, bool),
) -> Change<R, F> {
    let theirs = (methods.claim)(answering);
    let level = claim.holdings().seen().covers(theirs.holdings().seen());
    let forgery = if level && !exact {
        Forgery::None
    } else {
        forgery
    };
    let digests = match forgery {
        Forgery::None => claim.holdings().digests().clone(),
        Forgery::Agree => theirs.holdings().digests().clone(),
        Forgery::Arbitrary(live, sum) => {
            let stations = claim.holdings().seen().runs().map(|run| run.station());
            stations.map(|at| (at, Digest::new(live, sum))).collect()
        }
    };
    let seen = claim.holdings().seen().clone();
    let mut claim = Claim::new(ID, Holdings::from_parts(seen, digests));
    if let Forgery::None = forgery {
        // No frame carries digests that nobody can have, as forged ones may be.
        claim = methods.asked(&claim);
    }
    let answer = methods.sent(&(methods.answer)(answering, &claim).unwrap());
    let whole = methods.kept(answering).into();
    let [one, two] = [&answer, &whole].map(|change| {
        let writer = Writer::assume_exclusive(station);
        let mut copy = (methods.restore)(methods.kept(asking), writer, open()).unwrap();
        (methods.receive)(&mut copy, change).unwrap();
        methods.whole(&copy)
    });
    assert_eq!(one, two, "{forgery:?}");
    answer
}

/// Runs replicas that lose, repeat and reorder changes, and know of each other by frames alone. One
/// claim must always bring everything.
fn converge<O, R: Kept, F: Mark>(methods: &Methods<O, R, F>, script: Vec<(usize, Op)>) {
    let mut owners = [0, 1, 2].map(|at| (methods.new)(Writer::assume_exclusive(at), open()));
    let (mut changes, mut claims) = (Vec::new(), Vec::new());
    // An answer in the wrong hands can tell of a retirement without all that it retired.
    let mut exact = true;
    for (who, op) in script {
        match op {
            Op::Edit(edits) => {
                let edits = edits
                    .into_iter()
                    .map(|(put, name)| (put, methods.kind.row(name)));
                let change = told((methods.batch)(&mut owners[who], edits.collect()));
                changes.push(methods.sent(&change));
            }
            Op::Deliver(change) if !changes.is_empty() => {
                (methods.receive)(&mut owners[who], change.get(&changes)).unwrap();
            }
            Op::Claim => claims.push((who, (methods.claim)(&owners[who]))),
            Op::Answer(claim, forgery, stray) if !claims.is_empty() => {
                let (from, claim) = claim.get(&claims);
                let asking = (&owners[*from], *from as u32);
                let answer = repairs(methods, asking, &owners[who], claim, (forgery, exact));
                let to = if stray { (*from + 1) % 3 } else { *from };
                exact &= to == *from;
                (methods.receive)(&mut owners[to], &answer).unwrap();
            }
            Op::Deliver(_) | Op::Answer(..) => {}
        }
        let states = owners.each_ref().map(|owner| methods.model(owner));
        for (one, other) in [(0, 1), (0, 2), (1, 2), (1, 0), (2, 0), (2, 1)] {
            assert!(!exact || states[one].follows(&states[other]));
        }
    }
    for (from, to) in [(0, 1), (0, 2), (1, 2), (1, 0), (2, 0), (2, 1)] {
        let claim = (methods.claim)(&owners[to]);
        let asking = (&owners[to], to as u32);
        for forgery in [Forgery::None, Forgery::Agree, Forgery::Arbitrary(1, 0)] {
            repairs(methods, asking, &owners[from], &claim, (forgery, exact));
        }
    }
}

/// Runs this many new scripts. A failure is kept beside this file, to be tried first from then on.
fn converges<O, R: Kept, F: Mark>(methods: &Methods<O, R, F>, scripts: u32) {
    let script = prop::collection::vec((0usize..3, op()), 0..40);
    let config = ProptestConfig {
        source_file: Some(file!()),
        ..ProptestConfig::with_cases(scripts)
    };
    let outcome = TestRunner::new(config).run(&script, |script| {
        converge(methods, script);
        Ok(())
    });
    outcome.unwrap();
}

#[test]
fn one_claim_brings_a_register_all_it_lost() {
    converges(&REGISTER, 1_024);
}

#[test]
fn one_claim_brings_a_set_all_it_lost() {
    converges(&SET, 1_024);
}

#[test]
fn one_claim_brings_a_map_all_it_lost() {
    converges(&MAP, 1_024);
}

#[test]
fn empty_register_clear_and_empty_batch_skip_seen_clone() {
    let mut reg = MultiValueRegister::<Vec<u8>>::new(ID, Writer::assume_exclusive(1), open());
    // Accumulate retired history across many stations so cloning `seen` would allocate many nodes.
    let mut spans = DotRuns::new();
    for station in 2..=201 {
        spans.insert(dot((station, 1)).into());
    }
    let retired = Change::new(
        ID,
        domain::Change::from_parts(spans, BTreeMap::new()).unwrap(),
    );
    assert!(reg.receive(&retired).unwrap());
    assert_eq!(reg.read(), Read::Empty);

    // An empty batch on a register with retired history allocates nothing at all.
    let batch_usage = allocation_counter::measure(|| {
        let applied = reg.apply_batch(Vec::new()).unwrap();
        assert!(applied.change().is_empty());
        assert!(applied.events().is_empty());
    });
    assert_eq!(batch_usage.count_total, 0, "{batch_usage:?}");

    // Clearing an empty register allocates only the 1-element `events` Vec, never cloning `seen`.
    let clear_usage = allocation_counter::measure(|| {
        let applied = reg.clear().unwrap();
        assert!(applied.change().is_empty());
        assert_eq!(applied.events(), &[None]);
    });
    assert!(
        clear_usage.count_total <= 1,
        "clear on empty register should not clone retired history: {clear_usage:?}"
    );

    let batch_clear_usage = allocation_counter::measure(|| {
        let applied = reg.apply_batch(vec![RegisterEdit::Clear]).unwrap();
        assert!(applied.change().is_empty());
        assert_eq!(applied.events(), &[None]);
    });
    assert!(
        batch_clear_usage.count_total <= 2,
        "clear batch on empty register should not clone retired history: {batch_clear_usage:?}"
    );
}

#[test]
#[ignore = "takes a minute"]
fn one_claim_brings_all_that_was_lost_in_many_more_scripts() {
    converges(&REGISTER, 20_000);
    converges(&SET, 20_000);
    converges(&MAP, 20_000);
}
