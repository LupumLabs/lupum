//! The causal domain, checked against Minerva's merge and a derived-removal rule.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use minerva::metis::{Dot, DotFun, DotSet, Dotted};
use proptest::prelude::*;
use proptest::test_runner::TestRunner;
use rhapsody::domain::{
    Atom, Change, Claim, Digest, Domain, DomainError, DomainLimits, DotRuns, Effect, Fingerprint,
    Holdings, Preview, Record, Resource, Run, Standing, Told, Uncovered, Writer,
};

const TOP: u64 = u64::MAX;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Toy {
    Item(u64),
    Note { on: Dot },
}

impl Record for Toy {
    fn fingerprint(&self) -> Fingerprint {
        Fingerprint::of(format!("{self:?}").as_bytes())
    }
}

/// Its print is its value. It is not `Clone`, so stores hold it in an `Arc`.
#[derive(Debug, PartialEq, Eq)]
struct Sealed(u64);

impl Record for Sealed {
    fn fingerprint(&self) -> Fingerprint {
        Fingerprint::from_bits(self.0)
    }
}

type Store = Domain<Toy>;

fn dot(station: u32, counter: u64) -> Dot {
    Dot::from_parts(station, counter).unwrap()
}

fn span(station: u32, first: u64, last: u64) -> Run {
    Run::new(dot(station, first), dot(station, last)).unwrap()
}

/// These records are live and the rest of the runs are gone.
fn change<const R: usize, const L: usize>(runs: [Run; R], live: [(Dot, Toy); L]) -> Change<Toy> {
    let live = live.map(|(dot, toy)| (dot, Told::Live(toy)));
    let mut spans = DotRuns::from_iter(runs);
    spans.extend(&live.iter().map(|&(dot, _)| dot).collect());
    Change::from_parts(spans, live.into()).unwrap()
}

fn limited(set: impl FnOnce(&mut DomainLimits)) -> DomainLimits {
    let mut limits = DomainLimits::default();
    set(&mut limits);
    limits
}

fn store() -> Store {
    Domain::new(DomainLimits::default())
}

fn apply(store: &mut Store, change: &Change<Toy>) -> Effect<Toy> {
    store.preview(change).unwrap().commit().unwrap()
}

/// Commits one write and returns what to ship.
fn write<V: Record + Clone>(store: &mut Domain<V>, station: u32, record: V) -> (Dot, Change<V>) {
    let writer = Writer::assume_exclusive(station);
    let (dot, preview) = store.write(&writer, record, []).unwrap();
    let change = preview.change();
    assert_eq!(preview.commit().map(|effect| effect.added), Ok(vec![dot]));
    (dot, change)
}

fn retire<V: Record + Clone>(store: &mut Domain<V>, dot: Dot) -> Change<V> {
    let preview = store.retire([dot]).unwrap();
    let change = preview.change();
    preview.commit().unwrap();
    change
}

fn store_of(changes: &[&Change<Toy>]) -> Store {
    let mut store = store();
    for change in changes {
        apply(&mut store, change);
    }
    store
}

/// One more than there is room for.
const fn over(resource: Resource, limit: usize) -> DomainError {
    DomainError::LimitExceeded {
        resource,
        limit,
        required: limit + 1,
    }
}

fn refused(store: &mut Store, change: &Change<Toy>, error: DomainError) {
    let before = store.clone();
    let refusal = store.preview(change).and_then(Preview::commit).err();
    assert_eq!(refusal, Some(error));
    assert_eq!(store, &before);
}

fn claim_of<V: Record>(store: &Domain<V>, abridge: bool) -> Claim {
    if abridge {
        store.abridged_claim()
    } else {
        store.claim()
    }
}

fn assert_silent(one: &Store, two: &Store) {
    assert_eq!(one, two);
    for (one, two) in [(one, two), (two, one)] {
        for claim in [one.claim(), one.abridged_claim()] {
            assert!(two.changes_since(&claim).is_empty());
            assert!(!two.is_behind(&claim));
        }
    }
}

fn every_order<T: Clone>(items: &[T]) -> Vec<Vec<T>> {
    if items.is_empty() {
        return vec![Vec::new()];
    }
    let each = (0..items.len()).flat_map(|at| {
        let mut rest = items.to_vec();
        let head = rest.remove(at);
        let tails = every_order(&rest).into_iter();
        tails.map(move |tail| [vec![head.clone()], tail].concat())
    });
    each.collect()
}

/// Every note after what it is on.
type Notes = BTreeSet<(Dot, Dot)>;

fn notes_in<'a>(records: impl Iterator<Item = (Dot, &'a Toy)>) -> Notes {
    let pair = |(dot, toy): (Dot, &Toy)| match *toy {
        Toy::Note { on } => Some((on, dot)),
        Toy::Item(_) => None,
    };
    records.filter_map(pair).collect()
}

/// A replica whose notes die with what they are on, which may be another note.
#[derive(Debug)]
struct Board {
    domain: Store,
    notes: Notes,
}

impl Board {
    fn new() -> Self {
        Self::over(store())
    }

    /// Takes a store without notes.
    fn over(domain: Store) -> Self {
        let notes = Notes::new();
        Self { domain, notes }
    }

    fn write(&mut self, station: u32, toy: Toy, replaces: Option<Dot>) -> (Dot, Change<Toy>) {
        let writer = Writer::assume_exclusive(station);
        let (dot, preview) = self.domain.write(&writer, toy, replaces).unwrap();
        (dot, settle(&mut self.notes, preview).0)
    }

    fn retire(&mut self, dot: Dot) -> Change<Toy> {
        settle(&mut self.notes, self.domain.retire([dot]).unwrap()).0
    }

    fn receive(&mut self, change: &Change<Toy>) -> usize {
        let preview = self.domain.preview(change).unwrap();
        settle(&mut self.notes, preview).1
    }

    /// One round trip: a claim, its answer, and a claim in return if there is
    /// more to learn.
    fn exchange(&mut self, peer: &mut Self, abridge: bool) {
        let claim = claim_of(&self.domain, abridge);
        let answer = peer.domain.changes_since(&claim);
        let lags = peer.domain.is_behind(&claim);
        let counter = lags.then(|| claim_of(&peer.domain, abridge));
        self.receive(&answer);
        if let Some(counter) = counter {
            peer.receive(&self.domain.changes_since(&counter));
        }
    }

    fn assert_sound(&self) {
        assert_eq!(self.notes, notes_in(self.domain.live()));
        let gone = |&(on, _): &(Dot, Dot)| self.domain.standing(on) == Standing::Gone;
        assert!(!self.notes.iter().any(gone));
        // A restored store digests its records afresh.
        assert_eq!(store_of(&[&self.domain.snapshot()]), self.domain);
    }
}

/// Retires every note whose subject would be gone, brings the index in step, and
/// commits. Returns what to tell peers and how many removals the rule derived.
fn settle(notes: &mut Notes, mut preview: Preview<'_, Toy>) -> (Change<Toy>, usize) {
    let arriving = notes_in(preview.added());
    let mut gone: Vec<Run> = preview.learned().runs().collect();
    gone.extend(preview.removed().map(|(dot, _)| Run::from(dot)));
    gone.extend(arriving.iter().map(|&(on, _)| Run::from(on)));
    let mut derived = 0;
    while let Some(run) = gone.pop() {
        let on_it = (run.first(), dot(0, 1))..=(run.last(), dot(u32::MAX, TOP));
        for &(on, note) in notes.range(on_it.clone()).chain(arriving.range(on_it)) {
            if preview.standing(on) == Standing::Gone && preview.retire(note) {
                derived += 1;
                gone.push(note.into());
            }
        }
    }
    let change = preview.change();
    let ready = preview.ready().unwrap();
    notes.extend(notes_in(ready.added()));
    for note in notes_in(ready.removed()) {
        assert!(notes.remove(&note));
    }
    ready.commit();
    (change, derived)
}

#[test]
fn a_refusal_changes_nothing() {
    let ada = Writer::assume_exclusive(1);
    let mut store = Domain::new(limited(|limits| {
        limits.max_live = 2;
        limits.max_stations = 2;
        limits.max_runs = 3;
    }));
    write(&mut store, 1, Toy::Item(1));
    write(&mut store, 1, Toy::Item(2));
    let conflict = DomainError::Conflict { dot: dot(1, 2) };
    // The rest of each change is sound, and must not slip through.
    let clash = change([span(2, 1, 9)], [(dot(1, 2), Toy::Item(9))]);
    refused(&mut store, &clash, conflict);
    let told = [(dot(1, 2), Told::Withheld(Toy::Item(9).fingerprint()))];
    let withheld = Change::from_parts(DotRuns::from_iter([span(1, 1, 2)]), told.into());
    refused(&mut store, &withheld.unwrap(), conflict);
    let stations = change([1, 2, 3].map(|station| span(station, 1, 1)), []);
    refused(&mut store, &stations, over(Resource::Stations, 2));
    let runs = change([1, 4, 6, 8].map(|at| span(1, at, at)), []);
    refused(&mut store, &runs, over(Resource::Runs, 3));

    let before = store.clone();
    let unseen = DomainError::Unseen { dot: dot(1, 3) };
    let dots = [dot(1, 1), dot(1, 3)];
    assert_eq!(store.retire(dots).err(), Some(unseen));
    // A writer cannot replace the dot it is about to mint.
    let refusal = store.write(&ada, Toy::Item(3), dots).err();
    assert_eq!(refusal, Some(unseen));
    let (minted, full) = store.write(&ada, Toy::Item(3), []).unwrap();
    assert_eq!((minted, full.live_len()), (dot(1, 3), 3));
    let refusal = Some(over(Resource::Live, 2));
    assert_eq!(full.ready().err(), refusal);
    let (_, full) = store.write(&ada, Toy::Item(3), []).unwrap();
    assert_eq!(full.commit().err(), refusal);
    assert_eq!(store, before);

    // Neither does a preview that is dropped, narrowed or not.
    let sound = change([span(1, 1, 1)], [(dot(2, 2), Toy::Item(3))]);
    let mut dropped = store.preview(&sound).unwrap();
    assert!(dropped.retire(dot(2, 2)) && dropped.retire(dot(1, 2)));
    drop(dropped);
    assert_eq!(store, before);

    let told = [(dot(1, 4), Told::Live(Toy::Item(1)))].into();
    let uncovered = Change::from_parts(DotRuns::from_iter([span(1, 2, 3)]), told);
    assert_eq!(uncovered, Err(Uncovered { dot: dot(1, 4) }));
}

#[test]
fn a_stray_digest_is_harmless() {
    let gap = change(
        [span(1, 3, 4)],
        [(dot(1, 1), Toy::Item(1)), (dot(2, 1), Toy::Item(2))],
    );
    let store = store_of(&[&gap]);
    // It names a station that only this store knows, and one that nobody does.
    let honest = store_of(&[&change([span(1, 3, 4)], [(dot(1, 1), Toy::Item(1))])]).holdings();
    let mut digests = honest.digests().clone();
    digests.insert(5, Digest::default());
    let idle = Holdings::from_parts(honest.seen().clone(), digests.clone());
    digests.extend([(2, Digest::new(0, 1)), (3, Digest::new(1, 0))]);
    let stray = Holdings::from_parts(honest.seen().clone(), digests);
    let answer = store.changes_beyond(&honest);
    assert_eq!(answer.spans(), &DotRuns::from_iter([dot(2, 1)]));
    assert_eq!(store.changes_beyond(&stray), answer);
    // Taking the sender at its word costs one claim in return.
    let lags = [honest, idle, stray].map(|holdings| store.is_behind(&Claim::Exact(holdings)));
    assert_eq!(lags, [false, false, true]);
}

#[test]
fn a_note_wins_over_a_concurrent_removal_but_dies_with_its_target() {
    let (mut ada, mut bea) = (Board::new(), Board::new());
    let (item, written) = ada.write(1, Toy::Item(1), None);
    let note = Toy::Note { on: item };
    let (first, noted) = ada.write(1, note.clone(), None);
    bea.receive(&written);
    bea.receive(&noted);

    // Bea writes the note again while Ada removes the one she knows.
    let (second, renewed) = bea.write(2, note.clone(), Some(first));
    let removal = ada.retire(first);
    ada.receive(&renewed);
    bea.receive(&removal);
    assert_eq!(ada.domain, bea.domain);
    assert_eq!(ada.domain.standing(second), Standing::Live(&note));

    // Ada retires the item before hearing of one more note, and of a note on that.
    let (third, late) = bea.write(2, note, None);
    let (_, nested) = bea.write(2, Toy::Note { on: third }, None);
    let retired = ada.retire(item);
    assert_eq!(retired.removed(), DotRuns::from_iter([item, second]));
    assert_eq!([&late, &nested].map(|change| ada.receive(change)), [1, 1]);
    bea.receive(&retired);
    assert_eq!(bea.domain.live_len(), 0);
    assert_silent(&ada.domain, &bea.domain);

    let history = [
        &written, &noted, &renewed, &removal, &late, &nested, &retired,
    ];
    for order in every_order(&history) {
        let mut eve = Board::new();
        for change in order {
            eve.receive(change);
        }
        assert_eq!(eve.domain, ada.domain);
    }
}

#[test]
fn one_old_survivor_does_not_make_repair_cost_its_history() {
    const HISTORY: u64 = 1 << 40;
    let first = change([], [(dot(1, 1), Toy::Item(1))]);
    let retired = change([span(1, 2, HISTORY)], []);
    let ahead = store_of(&[&first, &retired]);

    // One peer has the survivor and missed the rest. The other has nothing.
    for (mut peer, survivor_known) in [(store_of(&[&first]), true), (store(), false)] {
        let usage = allocation_counter::measure(|| {
            let answer = ahead.changes_since(&peer.claim());
            assert_eq!(answer.atoms().count(), 1 + usize::from(!survivor_known));
            assert_eq!(answer.split(1, |_| 1).len(), answer.atoms().count());
            assert_eq!(answer.removed(), DotRuns::from_iter([span(1, 2, HISTORY)]));
            apply(&mut peer, &answer);
            assert_eq!(answer.spans().run_count(), 1);
        });
        assert!(usage.count_total < 64, "{usage:?}");
        assert!(usage.bytes_total < 32 * 1024, "{usage:?}");
        assert_eq!(peer.seen().run_count(), 1);
        assert_silent(&peer, &ahead);
    }
    // Disputing the survivor costs one run, and one print if it may be a twin.
    let history = Atom::Gone(span(1, 2, HISTORY));
    let survivor = Atom::Withheld(dot(1, 1), Toy::Item(1).fingerprint());
    let twin = change([], [(dot(1, 1), Toy::Item(2))]);
    let without = change([span(1, 1, 1)], []);
    for (other, atoms) in [(without, &[history][..]), (twin, &[survivor, history])] {
        let claim = store_of(&[&other, &retired]).claim();
        assert!(
            ahead
                .changes_since(&claim)
                .atoms()
                .eq(atoms.iter().copied())
        );
    }
}

#[test]
fn a_change_splits_into_independent_parts() {
    let item = |counter| (dot(1, counter), Toy::Item(counter));
    let base = change([], [item(1), item(2), item(9), (dot(2, 3), Toy::Item(3))]);
    let mut old = store_of(&[&base]);
    let mut new = old.clone();
    // A removal on either side leaves the counts equal, which a twin would too.
    retire(&mut old, dot(1, 9));
    let news = change([span(1, 2, 4), span(2, 1, 6)], [item(5), item(7)]);
    apply(&mut new, &news);
    let whole = new.changes_since(&old.claim());
    let expected = [
        Atom::Withheld(dot(1, 1), Toy::Item(1).fingerprint()),
        Atom::Gone(span(1, 2, 4)),
        Atom::Live(dot(1, 5), &Toy::Item(5)),
        Atom::Live(dot(1, 7), &Toy::Item(7)),
        Atom::Withheld(dot(1, 9), Toy::Item(9).fingerprint()),
        Atom::Gone(span(2, 1, 6)),
    ];
    assert!(whole.atoms().eq(expected));

    let parts = whole.split(1, |_| 1);
    assert!(parts.iter().flat_map(Change::atoms).eq(expected));
    assert!(expected.map(Change::from).iter().eq(&parts));
    assert_eq!(parts.len(), expected.len());
    for order in every_order(&parts) {
        for base in [&old, &store()] {
            let (mut at_once, mut peer) = (base.clone(), base.clone());
            apply(&mut at_once, &whole);
            for part in &order {
                apply(&mut peer, part);
            }
            assert_eq!(peer, at_once);
        }
    }
    let merged = store_of(&[&old.snapshot(), &whole]);
    for lost in 0..1_u32 << parts.len() {
        for abridge in [false, true] {
            let [mut peer, mut new] = [&old, &new].map(|store| Board::over(store.clone()));
            for (at, part) in parts.iter().enumerate() {
                if lost >> at & 1 == 0 {
                    peer.receive(part);
                }
            }
            peer.exchange(&mut new, abridge);
            assert_eq!(peer.domain, merged);
            assert_silent(&peer.domain, &new.domain);
        }
    }

    // Packing is greedy, and an atom over the maximum travels alone.
    let mut costs = [2, 3, 9, 1, 4, 1].into_iter();
    let parts = whole.split(5, |_| costs.next().unwrap());
    let counts = parts.iter().map(|part| part.atoms().count());
    assert_eq!(counts.collect::<Vec<_>>(), [2, 1, 2, 1]);
    assert_eq!(whole.split(usize::MAX, |_| usize::MAX / 2).len(), 3);
    assert_eq!(whole.split(0, |_| 0), std::slice::from_ref(&whole));
    assert!(Change::<Toy>::default().split(0, |_| 1).is_empty());
}

#[test]
fn joining_rescues_parts_that_exceed_a_limit() {
    let mut store = Domain::new(limited(|limits| {
        limits.max_live = 1;
        limits.max_runs = 2;
    }));
    let item = |at| (dot(1, at), Toy::Item(at));
    apply(&mut store, &change([span(1, 1, 1)], [item(3)]));
    let whole = change([1, 3, 5].map(|at| span(1, at, at)), [item(2)]);
    let parts = whole.split(2, |_| 1);
    let limits = [(Resource::Live, 1), (Resource::Runs, 2)];
    assert_eq!(parts.len(), limits.len());
    for (part, (resource, max)) in parts.iter().zip(limits) {
        refused(&mut store, part, over(resource, max));
    }
    assert_eq!(Change::join(parts).as_ref(), Ok(&whole));
    apply(&mut store, &whole);
    assert_eq!(store.live().next(), Some((dot(1, 2), &Toy::Item(2))));
}

#[test]
fn a_retired_twin_joins_in_every_order() {
    let twin = |at, toy| change([], [(dot(1, at), Toy::Item(toy))]);
    let gone = change([span(1, 1, 1)], []);
    let settled = [twin(1, 7), twin(1, 8), gone.clone()];
    for order in every_order(&settled) {
        assert_eq!(Change::join(order).as_ref(), Ok(&gone));
    }
    // The first conflict that remains is named, whichever arrives first.
    let conflict = Err(DomainError::Conflict { dot: dot(1, 2) });
    let twins = [twin(3, 7), twin(3, 8), twin(2, 7), twin(2, 8)];
    for order in every_order(&twins) {
        assert_eq!(
            Change::join(order.into_iter().chain(settled.clone())),
            conflict
        );
    }
}

#[test]
fn an_answer_to_a_stale_claim_buries_nothing() {
    let mut ada = store_of(&[&change([], [1, 2, 3].map(|at| (dot(1, at), Toy::Item(at))))]);
    let mut lost = ada.clone();
    retire(&mut lost, dot(1, 3));
    retire(&mut ada, dot(1, 2));
    let answer = ada.changes_since(&lost.claim());
    let withheld = |at| Atom::Withheld(dot(1, at), Toy::Item(at).fingerprint());
    let gone = Atom::Gone(span(1, 2, 2));
    assert!(answer.atoms().eq([withheld(1), gone, withheld(3)]));

    // The claimant has since lost everything.
    let (mut ada, mut bea) = (Board::over(ada), Board::new());
    let preview = bea.domain.preview(&answer).unwrap();
    assert_eq!(preview.added().count(), 0);
    assert_eq!(preview.learned(), &DotRuns::from_iter([dot(1, 2)]));
    preview.commit().unwrap();
    assert_eq!(bea.domain.standing(dot(1, 1)), Standing::Unseen);
    bea.exchange(&mut ada, false);
    let kept = Toy::Item(1);
    assert_eq!(bea.domain.standing(dot(1, 1)), Standing::Live(&kept));
    assert_silent(&ada.domain, &bea.domain);
}

#[test]
fn an_abridged_claim_is_owed_only_what_it_left_out() {
    let item = |at| change([], [(dot(1, at), Toy::Item(at))]);
    let elsewhere = change([span(2, 4, 6)], [(dot(2, 7), Toy::Item(0))]);
    let mut store = store_of(&[&item(1), &item(2), &item(3), &item(4), &elsewhere]);
    let mut peer = store_of(&[&item(1), &item(2), &item(4), &elsewhere]);
    let claim = peer.abridged_claim();
    let expected = Claim::Abridged {
        part: store_of(&[&item(1), &item(2)]).holdings(),
        whole: peer.holdings().fingerprint(),
    };
    assert_eq!(claim, expected);

    // Its digests match its floors, so nothing below them is spoken for.
    let owed = store.changes_since(&claim);
    let beyond = DotRuns::from_iter([span(1, 3, 4), span(2, 4, 7)]);
    assert_eq!(owed.spans(), &beyond);
    let live = |told: &Told<Toy>| matches!(told, Told::Live(_));
    assert!(owed.told().values().all(live));
    apply(&mut peer, &owed);
    assert_silent(&peer, &store);

    // A digest that differs brings in what is gone below the floor as well.
    retire(&mut store, dot(1, 1));
    let owed = store.changes_since(&peer.abridged_claim());
    let known = DotRuns::from_iter([span(1, 1, 1), span(2, 4, 7)]);
    assert_eq!(owed.spans(), &known);
    apply(&mut peer, &owed);
    assert_silent(&peer, &store);
}

thread_local! {
    static CALLS: Cell<usize> = const { Cell::new(0) };
}

/// Counts every way that a domain can run its caller's code.
#[derive(Debug, Eq)]
struct Probe(u64);

impl Probe {
    fn called(&self) -> u64 {
        CALLS.set(CALLS.get() + 1);
        self.0
    }
}

impl Clone for Probe {
    fn clone(&self) -> Self {
        Self(self.called())
    }
}

impl PartialEq for Probe {
    fn eq(&self, other: &Self) -> bool {
        self.called() == other.0
    }
}

impl Drop for Probe {
    fn drop(&mut self) {
        self.called();
    }
}

impl Record for Probe {
    fn fingerprint(&self) -> Fingerprint {
        Fingerprint::from_bits(self.called())
    }
}

fn numbered<V: Record + Clone>(count: u64, record: fn(u64) -> V) -> Domain<V> {
    let mut store = Domain::new(DomainLimits::default());
    for value in 0..count {
        write(&mut store, 1, record(value));
    }
    store
}

#[test]
fn a_lagging_reader_owes_a_busy_writer_only_its_removals() {
    let mut reader = numbered(4_000, Toy::Item);
    let mut writer = reader.clone();
    write(&mut writer, 1, Toy::Item(0));
    for claim in [writer.claim(), writer.abridged_claim()] {
        let usage = allocation_counter::measure(|| {
            assert_eq!(reader.changes_since(&claim).atoms().count(), 0);
        });
        assert!(usage.bytes_total < 1024, "{usage:?}");
        assert!(reader.is_behind(&claim));
    }
    for at in [10, 11, 4_000] {
        retire(&mut reader, dot(1, at));
    }
    let owed = reader.changes_since(&writer.claim());
    let gone = [span(1, 10, 11), span(1, 4_000, 4_000)];
    assert!(owed.atoms().eq(gone.map(Atom::Gone)));
    let (mut reader, mut writer) = (Board::over(reader), Board::over(writer));
    writer.exchange(&mut reader, false);
    assert_silent(&reader.domain, &writer.domain);
}

#[test]
fn one_lost_retirement_costs_no_print() {
    let (stale, mut store) = (numbered(4_000, Toy::Item), numbered(4_000, Toy::Item));
    let lost = Atom::Gone(span(1, 7, 7));
    retire(&mut store, dot(1, 7));
    for abridge in [false, true] {
        let claims = [&stale, &store].map(|store| claim_of(store, abridge));
        assert!(store.changes_since(&claims[0]).atoms().eq([lost]));
        // Asked the other way round, the claim in return fetches it.
        assert!(stale.changes_since(&claims[1]).is_empty() && stale.is_behind(&claims[1]));
    }
}

#[test]
fn a_retirement_shows_even_if_its_mix_is_zero() {
    // The first record's mix is zero. The rest of the station varies.
    for (others, abridge) in [(0, false), (0, true), (1, false), (1, true)] {
        let mut stale = Domain::new(DomainLimits::default());
        let (first, _) = write(&mut stale, 1, Arc::new(Sealed(0x9e37_79b9_7f4a_7c15)));
        for value in 0..others {
            write(&mut stale, 1, Arc::new(Sealed(value)));
        }
        let mut store = stale.clone();
        retire(&mut store, first);
        let sums = [&stale, &store].map(|store| {
            let digests = store.holdings().digests().clone();
            digests.into_values().map(Digest::sum).sum::<u64>()
        });
        assert_eq!(sums[0], sums[1]);
        let claims = [&stale, &store].map(|store| claim_of(store, abridge));
        assert!(store.is_behind(&claims[0]) && stale.is_behind(&claims[1]));
        let owed = store.changes_since(&claims[0]);
        stale.preview(&owed).unwrap().commit().unwrap();
        assert_eq!(stale, store);
    }
}

#[test]
fn records_need_not_be_clone() {
    let (mut store, mut peer) = (
        Domain::new(DomainLimits::default()),
        Domain::new(DomainLimits::default()),
    );
    let (first, change) = write(&mut store, 1, Arc::new(Sealed(1)));
    peer.preview(&change).unwrap().commit().unwrap();
    assert!(Arc::ptr_eq(
        store.get(first).unwrap(),
        peer.get(first).unwrap()
    ));
    write(&mut store, 1, Arc::new(Sealed(2)));
    let owed = store.changes_since(&peer.claim());
    peer.preview(&owed).unwrap().commit().unwrap();
    assert_eq!(peer, store);

    // What copies no record asks for no `Clone` either.
    let mut local = Domain::new(DomainLimits::default());
    let writer = Writer::assume_exclusive(1);
    let (first, preview) = local.write(&writer, Sealed(1), []).unwrap();
    preview.commit().unwrap();
    let effect = local.retire([first]).unwrap().ready().unwrap().commit();
    assert_eq!(effect.removed, [(first, Sealed(1))]);
}

#[test]
fn equal_stores_stay_silent() {
    assert_silent(&store(), &store());
    let gap = change([span(1, 3, 4), span(3, 2, 2)], [(dot(1, 7), Toy::Item(1))]);
    let rest = change([span(2, 1, 9)], [(dot(1, 1), Toy::Item(1))]);
    let live = store_of(&[&gap, &rest]);
    assert_silent(&live, &store_of(&[&rest, &gap]));
    // Seeing the same is not enough.
    let mut retired = live.clone();
    retire(&mut retired, dot(1, 1));
    for claim in [live.claim(), live.abridged_claim()] {
        assert!(retired.is_behind(&claim) && !retired.changes_since(&claim).is_empty());
    }

    let store = numbered(10_000, Probe);
    let claims = [store.claim(), store.abridged_claim()];
    let before = CALLS.get();
    let usage = allocation_counter::measure(|| {
        for claim in &claims {
            assert!(store.changes_since(claim).is_empty() && !store.is_behind(claim));
        }
    });
    assert_eq!(CALLS.get(), before);
    assert_eq!(usage.count_total, 0, "{usage:?}");
}

#[test]
fn a_commit_runs_no_caller_code() {
    let mut store = numbered(100, Probe);
    let writer = Writer::assume_exclusive(2);
    let replaced = (10..20).map(|at| dot(1, at));
    let (minted, mut preview) = store.write(&writer, Probe(0), replaced).unwrap();
    assert!(preview.retire(dot(1, 50)));
    let before = CALLS.get();
    let effect = preview.ready().unwrap().commit();
    assert_eq!(CALLS.get(), before);
    assert_eq!((effect.added, effect.removed.len()), (vec![minted], 11));
}

#[test]
fn a_small_change_costs_the_same_against_any_store() {
    let costs = [100, 10_000].map(|count| {
        let mut store = numbered(count, Probe);
        let writer = Writer::assume_exclusive(2);
        // Some of these split a tree node, so look at the worst of many.
        let worst = (1..=64).map(|at| {
            let fresh = dot(1, count + at);
            let told = [(fresh, Told::Live(Probe(at)))].into();
            let change = Change::from_parts(DotRuns::from_iter([fresh]), told).unwrap();
            let usage = allocation_counter::measure(|| {
                store.preview(&change).unwrap().commit().unwrap();
                store.retire([dot(1, at)]).unwrap().commit().unwrap();
                let (_, preview) = store.write(&writer, Probe(at), []).unwrap();
                preview.commit().unwrap();
            });
            (usage.count_total, usage.bytes_total)
        });
        worst.max().unwrap()
    });
    for (count, bytes) in costs {
        assert!(count < 32 && bytes < 8 * 1024, "{costs:?}");
    }
}

#[test]
fn a_store_that_lacks_a_dot_is_behind_without_a_look_at_its_records() {
    let mut store = Domain::new(DomainLimits::default());
    apply(&mut store, &numbered(10_000, Toy::Item).snapshot());
    let theirs = DotRuns::from_iter([dot(9, 1)]);
    let claim = Claim::Exact(Holdings::from_parts(theirs, BTreeMap::new()));
    let usage = allocation_counter::measure(|| assert!(store.is_behind(&claim)));
    assert_eq!(usage.count_total, 0, "{usage:?}");
}

#[test]
fn a_restore_moves_records_into_an_empty_store() {
    let snapshot = numbered(10_000, Probe).snapshot();
    let mut store = Domain::new(DomainLimits::default());
    let ready = store.preview(&snapshot).unwrap().ready().unwrap();
    let usage = allocation_counter::measure(|| drop(ready.commit()));
    // The effect, and one row of digests.
    assert!(usage.count_total < 4, "{usage:?}");
    assert_eq!(store.snapshot(), snapshot);
}

#[test]
fn a_twice_minted_dot_is_reported_on_every_path() {
    let base = store_of(&[&change([], [(dot(1, 1), Toy::Item(0))])]);
    let (mut one, mut two) = (base.clone(), base);
    let (minted, _) = write(&mut one, 1, Toy::Item(10));
    let (twin, sent) = write(&mut two, 1, Toy::Item(20));
    assert_eq!((minted, twin), (dot(1, 2), dot(1, 2)));
    assert_eq!(one.seen(), two.seen());
    let conflict = DomainError::Conflict { dot: twin };
    refused(&mut one, &sent, conflict);
    refused(&mut one, &two.snapshot(), conflict);
    // Repair finds it by print, with no record on the wire.
    for claim in [one.claim(), one.abridged_claim()] {
        let owed = two.changes_since(&claim);
        let withheld = |told: &Told<Toy>| matches!(told, Told::Withheld(_));
        assert!(two.is_behind(&claim) && owed.told().values().all(withheld));
        refused(&mut one, &owed, conflict);
    }

    // A twin whose writer is ahead comes to light with the claim in return.
    let mut ahead = two.clone();
    write(&mut ahead, 1, Toy::Item(30));
    assert!(one.changes_since(&ahead.claim()).is_empty() && one.is_behind(&ahead.claim()));
    let reply = ahead.changes_since(&one.claim());
    refused(&mut one, &reply, conflict);

    // Lost removals can hide a twin for one round trip, during which it is behind.
    for abridge in [false, true] {
        let (mut one, mut two) = (Board::over(one.clone()), Board::over(two.clone()));
        one.retire(dot(1, 1));
        let claim = claim_of(&one.domain, abridge);
        assert!(two.domain.changes_since(&claim).is_empty());
        // A sum without its count finds it at once.
        let part = one.domain.holdings();
        let own = two.domain.holdings_within(part.seen()).digests()[&1];
        let bare = [(1, Digest::new(own.live(), part.digests()[&1].sum()))];
        let bare = Holdings::from_parts(part.seen().clone(), bare.into());
        let owed = two.domain.changes_beyond(&bare);
        refused(&mut one.domain, &owed, conflict);

        one.exchange(&mut two, abridge);
        assert_eq!(two.domain.live_len(), 1);
        let claims = [&one, &two].map(|board| claim_of(&board.domain, abridge));
        assert!(two.domain.is_behind(&claims[0]) && one.domain.is_behind(&claims[1]));
        let owed = two.domain.changes_since(&claims[0]);
        refused(&mut one.domain, &owed, conflict);
    }

    // Retiring the dot settles both sides, and then nothing is left to detect.
    let settled = retire(&mut one, twin);
    apply(&mut two, &settled);
    apply(&mut one, &sent);
    assert_silent(&one, &two);
}

#[test]
fn a_derived_removal_reaches_the_additions_of_its_own_preview() {
    let mut store = store_of(&[&change([span(1, 1, 1)], [(dot(1, 2), Toy::Item(2))])]);
    let incoming = change(
        [span(2, 1, 1)],
        [(dot(2, 2), Toy::Item(3)), (dot(2, 3), Toy::Item(4))],
    );
    let mut preview = store.preview(&incoming).unwrap();
    assert_eq!(preview.standing(dot(2, 2)), Standing::Live(&Toy::Item(3)));
    assert!(preview.retire(dot(2, 2)) && preview.retire(dot(1, 2)));
    // Gone already, by history, by this change, or by the line above.
    for at in [dot(1, 1), dot(2, 1), dot(2, 2), dot(1, 2)] {
        assert!(!preview.retire(at) && preview.standing(at) == Standing::Gone);
    }
    let unseen = dot(2, 4);
    assert!(!preview.retire(unseen) && preview.standing(unseen) == Standing::Unseen);
    assert_eq!(preview.live_len(), 1);
    assert_eq!(preview.learned(), &DotRuns::from_iter([span(2, 1, 3)]));
    let told = preview.change();
    let expected = change([span(1, 2, 2), span(2, 1, 2)], [(dot(2, 3), Toy::Item(4))]);
    assert_eq!(told, expected);

    let effect = preview.commit().unwrap();
    // What was never live here is not reported as removed.
    assert_eq!(effect.added, [dot(2, 3)]);
    assert_eq!(effect.removed, [(dot(1, 2), Toy::Item(2))]);
    assert_silent(&store_of(&[&store.snapshot()]), &store);
}

#[test]
fn a_derived_rule_needs_a_fixed_point() {
    // A note on a note, which sorts before the one it is on.
    let (item, outer, inner) = (dot(3, 1), dot(2, 1), dot(1, 1));
    let notes = [(inner, outer), (outer, item)];
    let written = [
        change([], [(item, Toy::Item(1))]),
        change([], [(outer, Toy::Note { on: item })]),
        change([], [(inner, Toy::Note { on: outer })]),
    ];
    let retired = change([span(3, 1, 1)], []);
    let late: Vec<_> = written.iter().chain([&retired]).collect();
    let early: Vec<_> = [&retired].into_iter().chain(&written).collect();
    let run = |order: &[&Change<Toy>], again: bool| {
        let mut store = store();
        for change in order {
            let mut preview = store.preview(change).unwrap();
            loop {
                let mut found = false;
                for (note, on) in notes {
                    found |= preview.standing(on) == Standing::Gone && preview.retire(note);
                }
                if !(again && found) {
                    break;
                }
            }
            preview.commit().unwrap();
        }
        store
    };
    assert_eq!(run(&late, true), run(&early, true));
    // One pass leaves the inner note, since it is judged before the outer one goes.
    assert_eq!(run(&early, false).live_len(), 0);
    assert_eq!(run(&late, false).get(inner), Some(&Toy::Note { on: outer }));
}

#[test]
fn narrowing_rescues_a_commit_over_the_live_cap() {
    let mut store = Domain::new(limited(|limits| limits.max_live = 2));
    let two_items = |station| change([], [1, 2].map(|at| (dot(station, at), Toy::Item(at))));
    apply(&mut store, &two_items(1));
    for retired in [[dot(1, 1), dot(1, 2)], [dot(2, 1), dot(1, 1)]] {
        let mut store = store.clone();
        let mut preview = store.preview(&two_items(2)).unwrap();
        assert!(preview.retire(retired[0]));
        assert_eq!(preview.live_len(), 3);
        assert!(preview.retire(retired[1]));
        let ready = preview.ready().unwrap();
        assert_eq!((ready.live_len(), ready.before().live_len()), (2, 2));
        assert_eq!(ready.live().count(), 2);
        ready.commit();
        assert_eq!(store.live_len(), 2);
    }
    // A write that replaces needs no room of its own.
    let writer = Writer::assume_exclusive(3);
    let (_, preview) = store.write(&writer, Toy::Item(3), [dot(1, 1)]).unwrap();
    preview.commit().unwrap();
    assert_eq!(store.live_len(), 2);
}

#[test]
fn a_write_mints_past_every_gap_in_its_station() {
    // The gap may hold this writer's own dots, still on their way back.
    let held = change([span(1, 1, 2), span(1, 5, 6), span(2, 9, 9)], []);
    let mut store = store_of(&[&held]);
    let minted = [1, 1, 3].map(|station| write(&mut store, station, Toy::Item(0)).0);
    assert_eq!(minted, [dot(1, 7), dot(1, 8), dot(3, 1)]);
}

#[test]
fn the_last_counter_is_spent_once() {
    const LAST: u32 = u32::MAX;
    let mut store = store_of(&[&change([span(LAST, 1, TOP - 1)], [])]);
    assert_eq!(write(&mut store, LAST, Toy::Item(1)).0, dot(LAST, TOP));
    let before = store.clone();
    let writer = Writer::assume_exclusive(LAST);
    let refusal = store.write(&writer, Toy::Item(2), []).err();
    assert_eq!(
        refusal,
        Some(DomainError::CounterExhausted { station: LAST })
    );
    assert_eq!(store, before);

    // Whole stations and lone last counters pass through every operation.
    let top = |station| (dot(station, TOP), Toy::Item(u64::from(station)));
    let wide = [span(0, 1, TOP), span(1, 1, TOP - 2), span(2, 1, TOP)];
    let wide = change(wide, [top(2)]);
    let lone = change([span(1, TOP - 1, TOP - 1)], [top(1), top(3)]);
    let mut ahead = store_of(&[&wide, &lone, &store.snapshot()]);
    assert_eq!(ahead.seen().len(), 4 * u128::from(TOP) + 1);
    assert_eq!((ahead.seen().run_count(), ahead.live_len()), (5, 4));
    let parts = ahead.snapshot().split(1, |_| 1);
    assert_eq!(store_of(&parts.iter().collect::<Vec<_>>()), ahead);
    for (base, abridge) in [(&lone, false), (&lone, true), (&wide, false), (&wide, true)] {
        let mut boards = [store_of(&[base]), ahead.clone()].map(Board::over);
        let [peer, ahead] = &mut boards;
        peer.exchange(ahead, abridge);
        assert_silent(&peer.domain, &ahead.domain);
    }
    let all = [0, 1, 2, 3].map(|station| span(station, 1, TOP));
    apply(&mut ahead, &change(all, []));
    assert_eq!((ahead.seen().run_count(), ahead.live_len()), (5, 1));
}

#[test]
fn limits_count_what_the_merge_would_hold() {
    let base = change([span(1, 1, 2), span(1, 5, 6)], []);
    // Its first run joins the two held here, which makes room for one more.
    let more = change([span(1, 3, 4), span(2, 3, 9), span(3, 2, 2)], []);
    for (max_runs, max_stations, exceeded) in [
        (3, 3, None),
        (3, 2, Some(Resource::Stations)),
        (2, 3, Some(Resource::Runs)),
    ] {
        let mut store = Domain::new(limited(|limits| {
            limits.max_runs = max_runs;
            limits.max_stations = max_stations;
        }));
        apply(&mut store, &base);
        let refusal = exceeded.map(|resource| over(resource, 2));
        assert_eq!(store.preview(&more).err(), refusal);
    }
}

#[test]
fn a_refusal_names_what_there_is_no_room_for() {
    for (resource, name) in [
        (Resource::Live, "live"),
        (Resource::Stations, "stations"),
        (Resource::Runs, "runs"),
    ] {
        assert_eq!(resource.name(), name);
        let told = format!("3 {name} would exceed the limit of 2");
        assert_eq!(over(resource, 2).to_string(), told);
    }
}

#[test]
fn an_unbounded_domain_admits_what_the_defaults_refuse() {
    let defaults = DomainLimits::default();
    assert_eq!(defaults.max_live, 16_384);
    let wide = (1..=1_024 + 3).map(|station| dot(station, 1));
    let gappy = (1..=65_536 + 3).map(|at| dot(1, 2 * at));
    for (spans, resource, limit) in [
        (wide.collect(), Resource::Stations, defaults.max_stations),
        (gappy.collect(), Resource::Runs, defaults.max_runs),
    ] {
        let change = Change::from_parts(spans, BTreeMap::new()).unwrap();
        let refusal = DomainError::LimitExceeded {
            resource,
            limit,
            required: limit + 3,
        };
        refused(&mut store(), &change, refusal);
        apply(&mut Domain::new(DomainLimits::UNBOUNDED), &change);
    }
    assert_eq!(DomainLimits::UNBOUNDED.max_live, usize::MAX);
}

/// Peers compare these. A change here is a change of every consumer's protocol.
#[test]
fn prints_and_digests_are_frozen() {
    for (bytes, print) in [
        (&b""[..], 0),
        (b"a", 0x54cd_a58f_ef23_226f),
        (b"12345678", 0xa38d_c147_0772_55e7),
        (b"rhapsode domain", 0x933a_a0e9_7b26_f69e),
    ] {
        assert_eq!(Fingerprint::of(bytes), Fingerprint::from_bits(print));
    }
    let printed = Fingerprint::from_bits(0xab).to_string();
    assert_eq!(printed, "00000000000000ab");
    let empty = Holdings::default().fingerprint();
    assert_eq!(empty.to_bits(), 0x70a7_c970_e486_936c);

    let live = [(dot(7, 1), 10), (dot(7, 2), 20), (dot(9, TOP), 30)];
    let live = live.map(|(at, value)| (at, Toy::Item(value)));
    let mut store = store_of(&[&change([span(7, 5, 6)], live)]);
    let held = store.holdings();
    let digests = BTreeMap::from([
        (7, Digest::new(2, 0xd238_8e63_e8a9_b206)),
        (9, Digest::new(1, 0xeadc_6041_81f0_5f96)),
    ]);
    assert_eq!(held.digests(), &digests);
    assert_eq!(held.fingerprint().to_bits(), 0x85b1_98a4_20bb_cf8e);
    assert_eq!(Holdings::from_parts(held.seen().clone(), digests), held);

    retire(&mut store, dot(7, 2));
    retire(&mut store, dot(9, TOP));
    let one = Digest::new(1, 0x5226_d5d8_7ad4_e709);
    assert_eq!(store.holdings().digests(), &BTreeMap::from([(7, one)]));
}

/// Tallies what generated cases reach, so that a weak generator fails.
#[derive(Default)]
struct Reached(RefCell<BTreeMap<&'static str, u32>>);

impl Reached {
    fn note(&self, name: &'static str, hit: bool) {
        *self.0.borrow_mut().entry(name).or_default() += u32::from(hit);
    }

    fn assert_each(&self, least: u32) {
        let reached = self.0.borrow();
        assert!(reached.values().all(|&count| count >= least), "{reached:?}");
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Say {
    Live,
    // A second record under the same dot.
    Twin,
    Gone,
    Withheld,
}

type Statements = BTreeMap<(u32, u64), Say>;

fn statements() -> impl Strategy<Value = Statements> {
    let say = prop_oneof![
        8 => Just(Say::Live),
        3 => Just(Say::Twin),
        5 => Just(Say::Gone),
        3 => Just(Say::Withheld),
    ];
    // Few dots, so that histories overlap, and several stations with gaps.
    prop::collection::btree_map((0u32..2, 1u64..10), say, 0..10)
}

fn histories() -> impl Strategy<Value = Vec<Statements>> {
    prop::collection::vec(statements(), 0..7)
}

fn spell(statements: &Statements) -> Change<Toy> {
    let mut told = BTreeMap::new();
    let dots = statements.iter().map(|(&(station, counter), &say)| {
        let at = dot(station, counter);
        let item = Toy::Item(counter);
        match say {
            Say::Live => told.insert(at, Told::Live(item)),
            Say::Twin => told.insert(at, Told::Live(Toy::Item(100 + counter))),
            Say::Withheld => told.insert(at, Told::Withheld(item.fingerprint())),
            Say::Gone => None,
        };
        at
    });
    let spans = dots.collect();
    Change::from_parts(spans, told).unwrap()
}

type Reference = Dotted<DotFun<Toy>>;

/// What Minerva would merge, or the first dot whose records differ.
fn model_of(change: &Change<Toy>, held: &Reference) -> Result<Reference, Dot> {
    let (mut live, mut context) = (DotFun::new(), DotSet::new());
    for atom in change.atoms() {
        let (at, toy, print) = match atom {
            Atom::Gone(run) => {
                let counters = run.first().counter()..=run.last().counter();
                counters.for_each(|at| assert!(context.insert(dot(run.station(), at))));
                continue;
            }
            Atom::Live(at, toy) => (at, Some(toy), toy.fingerprint()),
            // Minerva cannot withhold, so spell out what is known.
            Atom::Withheld(at, print) => (at, held.store().get(at), print),
        };
        let known = held.store().get(at);
        if known.is_some_and(|known| known.fingerprint() != print) {
            return Err(at);
        }
        if let Some(toy) = toy {
            assert!(live.insert(at, toy.clone()) && context.insert(at));
        }
    }
    Ok(Dotted::try_new(live, context).unwrap())
}

/// Where every dot that the histories use stands, spelled out.
fn states<'a>(of: impl Fn(Dot) -> Standing<'a, Toy>) -> Vec<String> {
    let dots = (0..5).flat_map(|station| (1..12).map(move |at| dot(station, at)));
    dots.map(|dot| format!("{:?}", of(dot))).collect()
}

/// Applies a change to both, checking the preview against what then happens.
fn step(store: &mut Store, model: &mut Reference, change: &Change<Toy>, reached: &Reached) {
    let before = store.clone();
    let incoming = model_of(change, model);
    reached.note("conflict", incoming.is_err());
    let conflicts: Vec<_> = store.conflicts(change).collect();
    assert_eq!(incoming.as_ref().err(), conflicts.first());
    let incoming = match incoming {
        Ok(incoming) => incoming,
        Err(dot) => {
            refused(store, change, DomainError::Conflict { dot });
            // Nothing but these dots stands in the way, and each of them does.
            let mut settled = store.clone();
            for dot in conflicts {
                assert!(settled.preview(change).is_err());
                retire(&mut settled, dot);
            }
            assert!(settled.preview(change).is_ok());
            return;
        }
    };
    let bare = change.clone().without_withheld();
    let kept = |atom: &Atom<'_, Toy>| !matches!(atom, Atom::Withheld(..));
    assert!(bare.atoms().eq(change.atoms().filter(kept)));
    model.merge_from(&incoming);

    let preview = store.preview(change).unwrap();
    let pairs = |(dot, toy): (Dot, &Toy)| (dot, toy.clone());
    let added: Vec<_> = preview.added().map(pairs).collect();
    let removed: Vec<_> = preview.removed().map(pairs).collect();
    let live: Vec<_> = preview.live().map(pairs).collect();
    let (learned, live_len) = (preview.learned().clone(), preview.live_len());
    let shown = states(|dot| preview.standing(dot));
    let (told, empty) = (preview.change(), preview.is_empty());
    assert_eq!(preview.before(), &before);
    let effect = preview.commit().unwrap();

    assert!(store.live().eq(model.store().iter()));
    assert!(store.live().map(pairs).eq(live));
    assert_eq!(
        Ok(store.seen()),
        DotRuns::try_from(model.context()).as_ref()
    );
    assert_eq!(shown, states(|dot| store.standing(dot)));
    assert_eq!((store.live_len(), *store == before), (live_len, empty));
    assert_eq!(learned, store.seen().difference(before.seen()));
    let fresh = store
        .live()
        .filter(|&(dot, _)| !before.seen().contains(dot));
    assert!(fresh.map(pairs).eq(added.iter().cloned()));
    let lost = before
        .live()
        .filter(|&(dot, _)| store.standing(dot) == Standing::Gone);
    assert!(lost.map(pairs).eq(removed.iter().cloned()));
    assert!(added.iter().map(|(dot, _)| dot).eq(&effect.added));
    assert_eq!(removed, effect.removed);
    // A peer in the old state that hears of the effect ends up here too.
    let mut peer = before.clone();
    apply(&mut peer, &told);
    assert_eq!((&peer, told.is_empty()), (&*store, empty));
    // So does one that hears nothing of what the change withholds.
    let mut peer = before.clone();
    apply(&mut peer, &bare);
    assert_eq!(peer, *store);

    let withheld = |known: bool| {
        let known = |dot| before.seen().contains(dot) == known;
        let mut atoms = change.atoms();
        atoms.any(|atom| matches!(atom, Atom::Withheld(dot, _) if known(dot)))
    };
    let seen = store.seen();
    let stations = change.spans().station_count();
    reached.note("gap", seen.run_count() > seen.station_count());
    reached.note("stations", stations > 1 && !removed.is_empty());
    reached.note("withheld known", withheld(true));
    reached.note("withheld unknown", withheld(false));
    reached.note("learned gone", learned.len() > added.len() as u128);
    reached.note("stale", !change.is_empty() && empty);
}

/// Applies a peer's answer, and returns whether it reported a twin. It must do so
/// if the claim leaves the twin out, or if the peer has seen all that the claim
/// has of the station and counts as many live dots there.
fn ask(
    store: &mut Store,
    model: &mut Reference,
    peer: &Store,
    abridge: bool,
    reached: &Reached,
    leg: &'static str,
) -> bool {
    let claim = claim_of(store, abridge);
    let (Claim::Exact(part) | Claim::Abridged { part, .. }) = &claim;
    let twin = |&(dot, toy): &(Dot, &Toy)| peer.get(dot).is_some_and(|twin| twin != toy);
    let twins: Vec<_> = store.live().filter(twin).map(|(dot, _)| dot).collect();
    let exposed = twins.iter().find(|dot| {
        let claimed: DotRuns = part.seen().runs_of(dot.station()).collect();
        let among = |&(dot, _): &(Dot, &Toy)| claimed.contains(dot);
        let [ours, theirs] = [&*store, peer].map(|store| store.live().filter(among).count());
        !claimed.contains(**dot) || peer.seen().covers(&claimed) && ours == theirs
    });
    // Until a twin is reported or a removal arrives, someone is behind.
    let gone = |(dot, _)| store.standing(dot) == Standing::Gone;
    let level = peer.seen().covers(store.seen()) && !peer.live().any(gone);
    assert!(peer.is_behind(&claim) || level && twins.is_empty());

    let owed = peer.changes_since(&claim);
    step(store, model, &owed, reached);
    let conflict = exposed.map(|&dot| DomainError::Conflict { dot });
    assert_eq!(store.preview(&owed).err(), conflict);
    reached.note(leg, conflict.is_some());
    conflict.is_some()
}

#[test]
fn merging_is_minervas_causal_merge() {
    let reached = Reached::default();
    let strategy = (histories(), histories(), any::<bool>());
    let property = |(ours, theirs, abridge): (Vec<Statements>, Vec<Statements>, bool)| {
        let mut sides = [&ours, &theirs].map(|history| {
            let (mut store, mut model) = (store(), Reference::new());
            for statements in history {
                step(&mut store, &mut model, &spell(statements), &reached);
            }
            // Digests are maintained, so a restored store must find the same.
            assert_eq!(store_of(&[&store.snapshot()]), store);
            (store, model)
        });
        let [(one, model), (two, other)] = &mut sides;
        // Admitting only to some dots is having heard of no others.
        let hidden = one.seen().difference(two.seen());
        let shared = one.seen().difference(&hidden);
        let told = one.live().filter(|&(dot, _)| shared.contains(dot));
        let told: Vec<_> = told.collect();
        assert!(one.live_in(two.seen()).eq(told.iter().copied()));
        let told = told.into_iter();
        let told = told.map(|(dot, toy)| (dot, Told::Live(toy.clone())));
        let shared = Change::from_parts(shared, told.collect()).unwrap();
        assert_eq!(one.changes_about(two.seen()), shared);
        let within = one.holdings_within(two.seen());
        assert_eq!(within, store_of(&[&shared]).holdings());

        let mut merged = model.clone();
        let theirs = other.clone();
        if ask(one, model, two, abridge, &reached, "twin in the answer")
            || ask(two, other, one, abridge, &reached, "twin in the reply")
        {
            return Ok(());
        }
        // One round trip leaves no difference but twins, and the next finds those.
        assert_eq!(one.seen(), two.seen());
        let twins = one != two;
        assert_eq!(
            ask(
                one,
                model,
                two,
                abridge,
                &reached,
                "twin in the next answer"
            ),
            twins
        );
        if !twins {
            merged.merge_from(&theirs);
            assert_eq!([&*model, &*other], [&merged; 2]);
            assert_silent(one, two);
        }
        Ok(())
    };
    let mut runner = TestRunner::new(ProptestConfig::with_cases(2048));
    runner.run(&strategy, property).unwrap();
    reached.assert_each(20);
}

#[test]
fn joining_changes_is_applying_them_all() {
    let reached = Reached::default();
    let strategy = (histories(), prop::array::uniform3(statements()));
    let property = |(history, changes): (Vec<Statements>, [Statements; 3])| {
        let mut base = store();
        for statements in &history {
            // A refusal leaves the base as it was.
            let _ = base.preview(&spell(statements)).map(Preview::commit);
        }
        let changes = changes.each_ref().map(spell);
        let joined = Change::join(changes.clone());
        let [one, two, three] = &changes;
        assert_eq!(Change::join([one.clone(), one.clone()]).as_ref(), Ok(one));

        // Prints tell whether the tellings of a dot agree.
        let print = |change: &Change<Toy>, dot| match change.told().get(&dot)? {
            Told::Live(toy) => Some(toy.fingerprint()),
            Told::Withheld(print) => Some(*print),
        };
        let mut clashes = BTreeSet::new();
        for &dot in changes.iter().flat_map(|change| change.told().keys()) {
            let retired = changes.iter().any(|change| change.removed().contains(dot));
            let mut prints = changes.iter().filter_map(|change| print(change, dot));
            let first = prints.next();
            let differs = prints.any(|print| Some(print) != first);
            reached.note("settled", differs && retired);
            if differs && !retired {
                clashes.insert(dot);
            }
        }
        reached.note("conflict", !clashes.is_empty());
        let conflict = clashes.first().map(|&dot| DomainError::Conflict { dot });
        assert_eq!(joined.as_ref().err(), conflict.as_ref());

        let apply = |changes: &[Change<Toy>]| {
            let mut store = base.clone();
            for change in changes {
                store.preview(change)?.commit()?;
            }
            Ok::<_, DomainError>(store)
        };
        for order in every_order(&changes) {
            assert_eq!(Change::join(order.clone()), joined);
            if let Ok(joined) = &joined {
                let each = apply(&order);
                reached.note("applied", each.is_ok());
                assert!(each.is_err() || each == apply(std::slice::from_ref(joined)));
            }
        }
        let steps = Change::join([one.clone(), two.clone()])
            .and_then(|joined| Change::join([joined, three.clone()]));
        reached.note("in steps", steps.is_ok());
        assert!(steps.is_err() || steps == joined);
        if let Ok(joined) = joined {
            let atoms = joined.atoms().map(Change::from);
            assert_eq!(Change::join(atoms).as_ref(), Ok(&joined));
            assert_eq!(Change::join(joined.split(1, |_| 1)), Ok(joined));
        }
        Ok(())
    };
    let mut runner = TestRunner::new(ProptestConfig::with_cases(1024));
    runner.run(&strategy, property).unwrap();
    reached.assert_each(20);
}

proptest! {
    #[test]
    fn one_round_trip_repairs_any_loss(
        ours in histories(), theirs in histories(), abridge in any::<bool>(),
    ) {
        let [mut one, mut two] = [ours, theirs].map(|history| {
            let mut store = store();
            for mut statements in history {
                statements.retain(|_, say| *say != Say::Twin);
                apply(&mut store, &spell(&statements));
            }
            Board::over(store)
        });
        let mut merged = one.domain.clone();
        apply(&mut merged, &two.domain.snapshot());
        one.exchange(&mut two, abridge);
        prop_assert_eq!(&one.domain, &merged);
        assert_silent(&one.domain, &two.domain);
    }
}

#[derive(Clone, Debug)]
enum Op {
    Write { replaces: bool },
    // On any dot written so far, whether or not the writer has seen it.
    Note,
    Retire,
    // Repeats and reorders freely. What is never picked is lost.
    Deliver,
    // The answer joins the log, so it may be applied much later or elsewhere.
    Answer { asking: usize, abridge: bool },
}

fn script() -> impl Strategy<Value = Vec<(Op, usize, usize)>> {
    let op = prop_oneof![
        2 => any::<bool>().prop_map(|replaces| Op::Write { replaces }),
        3 => Just(Op::Note),
        3 => Just(Op::Retire),
        6 => Just(Op::Deliver),
        3 => (0usize..3, any::<bool>()).prop_map(|(asking, abridge)| Op::Answer { asking, abridge }),
    ];
    prop::collection::vec((op, 0usize..3, any::<usize>()), 0..50)
}

#[test]
fn replicas_with_a_derived_rule_converge() {
    let reached = Reached::default();
    let order = prop::collection::vec(any::<u32>(), 64);
    let strategy = (script(), order, any::<bool>());
    let property = |(script, order, abridge): (Vec<(Op, usize, usize)>, Vec<u32>, bool)| {
        // All know a few items, so that several can retire of one station.
        let known = [1, 2, 3, 4].map(|at| dot(3, at));
        let mut written = known.to_vec();
        let mut log = vec![change([], known.map(|dot| (dot, Toy::Item(0))))];
        let mut boards = [(); 3].map(|()| Board::over(store_of(&[&log[0]])));
        for (op, at, pick) in script {
            let live = |board: &Board| {
                let dots: Vec<_> = board.domain.live().map(|(dot, _)| dot).collect();
                dots.get(pick % dots.len().max(1)).copied()
            };
            let change = match op {
                Op::Write { replaces } => {
                    let replaced = live(&boards[at]).filter(|_| replaces);
                    let toy = Toy::Item(pick as u64);
                    let (dot, change) = boards[at].write(at as u32, toy, replaced);
                    written.push(dot);
                    change
                }
                Op::Note => {
                    let Some(&on) = written.get(pick % written.len().max(1)) else {
                        continue;
                    };
                    let unseen = boards[at].domain.standing(on) == Standing::Unseen;
                    reached.note("note before its subject", unseen);
                    let (dot, change) = boards[at].write(at as u32, Toy::Note { on }, None);
                    written.push(dot);
                    change
                }
                Op::Retire => {
                    let Some(dot) = live(&boards[at]) else {
                        continue;
                    };
                    let change = boards[at].retire(dot);
                    reached.note("removal takes notes along", change.removed().len() > 1);
                    change
                }
                Op::Deliver => {
                    if let Some(change) = log.get(pick % log.len().max(1)) {
                        let added = boards[at].domain.preview(change).unwrap().added().count();
                        let derived = boards[at].receive(change);
                        reached.note("derived on arrival", derived > 0);
                        reached.note("own addition retired", derived > 0 && added > 0);
                        boards[at].assert_sound();
                    }
                    continue;
                }
                Op::Answer { asking, abridge } => {
                    let claim = claim_of(&boards[asking].domain, abridge);
                    let answer = boards[at].domain.changes_since(&claim);
                    let withholds = |told: &Told<Toy>| matches!(told, Told::Withheld(_));
                    reached.note("withheld", answer.told().values().any(withholds));
                    answer
                }
            };
            let parts = change.split(1 + pick % 3, |_| 1);
            reached.note("split", parts.len() > 1);
            log.extend(parts);
        }
        let gap = |board: &Board| {
            let seen = board.domain.seen();
            seen.run_count() > seen.station_count()
        };
        reached.note("gap", boards.iter().any(gap));

        // Everything shipped, twice over and in any order.
        let mut late = Board::new();
        let mut shuffled: Vec<_> = log.iter().chain(&log).zip(order.iter().cycle()).collect();
        shuffled.sort_by_key(|&(_, key)| key);
        for (change, _) in shuffled {
            late.receive(change);
        }
        late.assert_sound();

        let [ada, bea, eve] = &mut boards;
        ada.exchange(bea, abridge);
        assert_eq!(ada.domain, bea.domain);
        bea.exchange(eve, abridge);
        eve.exchange(ada, abridge);
        for board in [ada, bea, eve] {
            board.assert_sound();
            assert_silent(&board.domain, &late.domain);
        }
        Ok(())
    };
    let mut runner = TestRunner::new(ProptestConfig::with_cases(1024));
    runner.run(&strategy, property).unwrap();
    reached.assert_each(20);
}

#[test]
fn preview_refuses_station_and_run_limits_before_cloning_or_fingerprinting_records() {
    // Store already at max_stations = 1 with one live dot (1, 1).
    let limits = DomainLimits::UNBOUNDED
        .with_max_stations(1)
        .with_max_runs(2);
    let mut store = Domain::new(limits);
    let (dot1, preview) = store
        .write(&Writer::assume_exclusive(1), Probe(1), [])
        .unwrap();
    preview.commit().unwrap();

    // Incoming change from a new station with 100 Probe records exceeds max_stations = 1.
    let over_stations = Change::from_parts(
        DotRuns::from_iter([span(2, 1, 100)]),
        (1..=100)
            .map(|c| (dot(2, c), Told::Live(Probe(c))))
            .collect(),
    )
    .unwrap();
    let calls_before = CALLS.get();
    let err = store.preview(&over_stations).unwrap_err();
    assert_eq!(
        err,
        DomainError::LimitExceeded {
            resource: Resource::Stations,
            limit: 1,
            required: 2,
        }
    );
    assert_eq!(
        CALLS.get(),
        calls_before,
        "over-station preview must not clone or fingerprint records"
    );

    // Incoming change on station 1 with 2 gaps exceeds max_runs = 2 (total 3 runs).
    let over_runs = Change::from_parts(
        DotRuns::from_iter([dot(1, 3), dot(1, 5)]),
        BTreeMap::from([
            (dot(1, 3), Told::Live(Probe(3))),
            (dot(1, 5), Told::Live(Probe(5))),
        ]),
    )
    .unwrap();
    let calls_before = CALLS.get();
    let err = store.preview(&over_runs).unwrap_err();
    assert_eq!(
        err,
        DomainError::LimitExceeded {
            resource: Resource::Runs,
            limit: 2,
            required: 3,
        }
    );
    assert_eq!(
        CALLS.get(),
        calls_before,
        "over-run preview must not clone or fingerprint records"
    );

    // Conflict still takes precedence over station/run limit refusals.
    let conflict_and_over_stations = Change::from_parts(
        DotRuns::from_iter([span(1, 1, 1), span(2, 1, 5)]),
        BTreeMap::from([
            (dot1, Told::Live(Probe(999))),
            (dot(2, 1), Told::Live(Probe(10))),
        ]),
    )
    .unwrap();
    assert_eq!(
        store.preview(&conflict_and_over_stations).unwrap_err(),
        DomainError::Conflict { dot: dot1 }
    );
}

#[test]
fn is_behind_exact_handles_zero_digests_and_avoids_disputed_map_allocation() {
    let mut one = Domain::new(DomainLimits::default());
    let (d1, p1) = one
        .write(&Writer::assume_exclusive(1), Toy::Item(1), [])
        .unwrap();
    p1.commit().unwrap();
    let mut two = one.clone();

    // Explicit default (zero) digest for a station without live dots is equivalent to absent.
    let mut digests = one.holdings().digests().clone();
    digests.insert(99, Digest::default());
    let with_zero = Claim::Exact(Holdings::from_parts(one.seen().clone(), digests));
    let zero_check = allocation_counter::measure(|| {
        assert!(!one.is_behind(&with_zero));
        assert!(one.changes_since(&with_zero).is_empty());
    });
    assert_eq!(zero_check.count_total, 0, "{zero_check:?}");

    // Same seen dots, differing digests: `is_behind(Exact)` returns true with zero allocations.
    two.retire([d1]).unwrap().commit().unwrap();
    let claim_two = two.claim();
    let behind_check = allocation_counter::measure(|| {
        assert!(one.is_behind(&claim_two));
    });
    assert_eq!(behind_check.count_total, 0, "{behind_check:?}");
}

#[test]
fn changes_about_disjoint_allocates_nothing_and_matches_intersection() {
    let store = numbered(500, Toy::Item);
    let disjoint = DotRuns::from_iter([span(9, 1, 100), span(10, 5, 20)]);
    let usage = allocation_counter::measure(|| {
        assert!(store.changes_about(&disjoint).is_empty());
    });
    assert_eq!(usage.count_total, 0, "{usage:?}");

    let query = DotRuns::from_iter([span(1, 10, 12), span(1, 499, 505), span(2, 1, 3)]);
    let about = store.changes_about(&query);
    assert_eq!(
        about.spans(),
        &DotRuns::from_iter([span(1, 10, 12), span(1, 499, 500)])
    );
    assert_eq!(about.told().len(), 5);
}

#[test]
fn join_satisfies_lattice_laws_across_all_six_permutations() {
    let d = dot(1, 1);
    let d2 = dot(1, 2);
    let val_a = Toy::Item(10);
    let val_b = Toy::Item(20);
    let fp_a = val_a.fingerprint();

    let mk = |told: Option<Told<Toy>>| {
        let map = told.into_iter().map(|t| (d, t)).collect();
        Change::from_parts(DotRuns::from_iter([d]), map).unwrap()
    };

    let perms: [[usize; 3]; 6] = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];

    // 1. [Withheld(fp_a), Live(val_a), Gone] -> Gone in all 6 permutations.
    let triple_valid = [
        mk(Some(Told::Withheld(fp_a))),
        mk(Some(Told::Live(val_a.clone()))),
        mk(None),
    ];
    let expected_gone = mk(None);
    for p in perms {
        let joined = Change::join(p.into_iter().map(|i| triple_valid[i].clone())).unwrap();
        assert_eq!(joined, expected_gone, "perm {p:?}");
    }

    // 2. [Live(val_a), Live(val_b), Gone] -> Gone in all 6 permutations (retirement dominates conflict).
    let triple_conflict = [
        mk(Some(Told::Live(val_a.clone()))),
        mk(Some(Told::Live(val_b.clone()))),
        mk(None),
    ];
    for p in perms {
        let joined = Change::join(p.into_iter().map(|i| triple_conflict[i].clone())).unwrap();
        assert_eq!(joined, expected_gone, "perm {p:?}");
    }

    // 3. [Withheld(fp_a), Live(val_a)] -> Live(val_a) in both orders.
    for pair in [
        [
            mk(Some(Told::Withheld(fp_a))),
            mk(Some(Told::Live(val_a.clone()))),
        ],
        [
            mk(Some(Told::Live(val_a.clone()))),
            mk(Some(Told::Withheld(fp_a))),
        ],
    ] {
        assert_eq!(
            Change::join(pair).unwrap(),
            mk(Some(Told::Live(val_a.clone())))
        );
    }

    // 4. Surviving conflict on d2 while d is retired reports Conflict { dot: d2 }.
    let c1 = Change::from_parts(
        DotRuns::from_iter([d, d2]),
        BTreeMap::from([
            (d, Told::Live(val_a.clone())),
            (d2, Told::Live(val_a.clone())),
        ]),
    )
    .unwrap();
    let c2 = Change::from_parts(
        DotRuns::from_iter([d, d2]),
        BTreeMap::from([
            (d, Told::Live(val_b.clone())),
            (d2, Told::Live(val_b.clone())),
        ]),
    )
    .unwrap();
    let retire_d = mk(None);
    for p in perms {
        let parts = [&c1, &c2, &retire_d];
        let err = Change::join(p.into_iter().map(|i| parts[i].clone())).unwrap_err();
        assert_eq!(err, DomainError::Conflict { dot: d2 }, "perm {p:?}");
    }

    // 5. Change::removed() fast paths: all-told (0 allocs), all-gone, and mixed.
    let all_told = c1.clone();
    let usage = allocation_counter::measure(|| {
        assert!(all_told.removed().is_empty());
    });
    assert_eq!(usage.count_total, 0, "{usage:?}");
    assert_eq!(expected_gone.removed(), DotRuns::from_iter([d]));
    let mixed = Change::from_parts(
        DotRuns::from_iter([span(1, 1, 3)]),
        BTreeMap::from([(dot(1, 2), Told::Live(val_a))]),
    )
    .unwrap();
    assert_eq!(mixed.removed(), DotRuns::from_iter([dot(1, 1), dot(1, 3)]));
}

#[test]
fn explicit_default_digest_row_matches_absent_in_is_behind_and_changes_beyond() {
    let mut store = Domain::new(DomainLimits::default());
    let (d1, p1) = store
        .write(&Writer::assume_exclusive(1), Toy::Item(1), [])
        .unwrap();
    p1.commit().unwrap();
    let (d2, p2) = store
        .write(&Writer::assume_exclusive(2), Toy::Item(2), [])
        .unwrap();
    p2.commit().unwrap();
    store.retire([d2]).unwrap().commit().unwrap();

    // Peer has seen both d1 and d2, holds d1 live, and includes an explicit zero Digest row
    // for station 2 (retired) and station 77 (unseen). Neither should look disputed.
    let mut digests = store.holdings().digests().clone();
    digests.insert(2, Digest::default());
    digests.insert(77, Digest::default());
    let holdings_with_zeros = Holdings::from_parts(store.seen().clone(), digests.clone());
    assert!(!store.is_behind(&Claim::Exact(holdings_with_zeros.clone())));
    assert!(store.changes_beyond(&holdings_with_zeros).is_empty());

    // When peer is also missing a new dot (3, 1) on station 3, explicit zero Digest rows on
    // stations 2 and 77 must not cause retired station 2 spans to be re-sent as disputed.
    let (d3, p3) = store
        .write(&Writer::assume_exclusive(3), Toy::Item(3), [])
        .unwrap();
    p3.commit().unwrap();
    let delta = store.changes_beyond(&holdings_with_zeros);
    assert_eq!(delta.spans(), &DotRuns::from_iter([d3]));
    assert_eq!(delta.told().len(), 1);
    assert_eq!(delta.told().get(&d3), Some(&Told::Live(Toy::Item(3))));
    assert!(!delta.spans().contains(d1));
    assert!(!delta.spans().contains(d2));
}
