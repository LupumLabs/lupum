//! Dot sets held as maximal runs of consecutive counters.

use alloc::collections::BTreeMap;
use alloc::collections::btree_map::Range;
use core::num::NonZeroU64;
use core::ops::Bound;
use core::{fmt, iter, mem};

use minerva::metis::{Dot, DotSet, HaveSetEncodeError};

// A search costs about as much as walking past this many runs.
const SEARCH: usize = 8;

/// Consecutive dots of one station. Never empty.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Run {
    first: Dot,
    last: Dot,
}

/// The station, then the first and last counter: `(1, 4..=9)`.
impl fmt::Display for Run {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (first, last) = (self.first.counter(), self.last.counter());
        write!(f, "({}, {first}..={last})", self.station())
    }
}

impl Run {
    /// The dots from `first` through `last`, unless they are reversed or
    /// belong to two stations.
    #[must_use]
    pub const fn new(first: Dot, last: Dot) -> Option<Self> {
        if first.station() == last.station() && first.counter() <= last.counter() {
            Some(Self { first, last })
        } else {
            None
        }
    }

    /// The earliest dot.
    #[must_use]
    pub const fn first(self) -> Dot {
        self.first
    }

    /// The latest dot, itself a member.
    #[must_use]
    pub const fn last(self) -> Dot {
        self.last
    }

    /// The station of every dot.
    #[must_use]
    pub const fn station(self) -> u32 {
        self.first.station()
    }

    /// The number of dots. Counters are one-based, so it always fits.
    #[must_use]
    pub const fn width(self) -> u64 {
        self.last.counter() - self.first.counter() + 1
    }

    /// Every dot, in order.
    pub fn dots(self) -> impl DoubleEndedIterator<Item = Dot> {
        (self.first.counter()..=self.last.counter()).map(move |counter| {
            Dot::from_parts(self.station(), counter).expect("run counters are one-based")
        })
    }

    // Whether a run that starts no earlier overlaps this one or follows on it.
    const fn meets(self, later: Self) -> bool {
        self.station() == later.station() && later.first.counter() - 1 <= self.last.counter()
    }

    /// The dots that order before this one, which can be of any station.
    #[must_use]
    pub fn before(self, dot: Dot) -> Option<Self> {
        if self.last < dot {
            return Some(self);
        }
        Self::new(self.first, previous(dot)?)
    }

    /// The dots that order after this one, which can be of any station.
    #[must_use]
    pub fn after(self, dot: Dot) -> Option<Self> {
        if dot < self.first {
            return Some(self);
        }
        Self::new(next(dot)?, self.last)
    }

    /// The parts outside ascending cuts.
    pub(crate) fn outside(
        self,
        cuts: impl IntoIterator<Item = Self>,
    ) -> impl Iterator<Item = Self> {
        let mut cuts = cuts.into_iter();
        let mut rest = Some(self);
        iter::from_fn(move || {
            loop {
                let run = rest.take()?;
                let Some(cut) = cuts.next() else {
                    return Some(run);
                };
                rest = run.after(cut.last);
                if let Some(part) = run.before(cut.first) {
                    return Some(part);
                }
            }
        })
    }
}

impl From<Dot> for Run {
    fn from(dot: Dot) -> Self {
        Self {
            first: dot,
            last: dot,
        }
    }
}

/// The station's following dot, unless the counter is spent.
pub(crate) fn next(dot: Dot) -> Option<Dot> {
    let counter = dot.counter_nonzero().checked_add(1)?;
    Some(Dot::new(dot.station(), counter))
}

fn previous(dot: Dot) -> Option<Dot> {
    Dot::from_parts(dot.station(), dot.counter() - 1).ok()
}

/// A set of dots whose cost follows its runs, not its members.
///
/// Runs are disjoint and never adjacent, so equal sets have equal
/// representations. Every counter up to `u64::MAX` is allowed.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct DotRuns {
    // First, since comparing most unequal sets can stop here.
    dots: u128,
    stations: usize,
    // The first and last dot of each run.
    runs: BTreeMap<Dot, Dot>,
}

impl DotRuns {
    /// The empty set.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            dots: 0,
            stations: 0,
            runs: BTreeMap::new(),
        }
    }

    /// The number of dots, not runs.
    #[must_use]
    pub const fn len(&self) -> u128 {
        self.dots
    }

    /// Whether the set has no dots.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.dots == 0
    }

    /// The number of maximal runs.
    #[must_use]
    pub fn run_count(&self) -> usize {
        self.runs.len()
    }

    /// The number of stations with at least one dot.
    #[must_use]
    pub const fn station_count(&self) -> usize {
        self.stations
    }

    /// Every station with a dot, in ascending order. Each takes one search, however many runs it
    /// has.
    pub fn stations(&self) -> impl Iterator<Item = u32> + '_ {
        let first = self.runs.keys().next().map(|dot| dot.station());
        iter::successors(first, |&station| {
            let past = Bound::Excluded(Dot::new(station, NonZeroU64::MAX));
            let (dot, _) = self.runs.range((past, Bound::Unbounded)).next()?;
            Some(dot.station())
        })
    }

    /// Every maximal run in ascending dot order.
    pub fn runs(&self) -> impl Iterator<Item = Run> + '_ {
        self.runs.iter().map(run)
    }

    /// One station's maximal runs in ascending order.
    pub fn runs_of(&self, station: u32) -> impl DoubleEndedIterator<Item = Run> + '_ {
        let [least, greatest] = [NonZeroU64::MIN, NonZeroU64::MAX];
        self.runs
            .range(Dot::new(station, least)..=Dot::new(station, greatest))
            .map(run)
    }

    /// One station's latest dot.
    #[must_use]
    pub fn latest(&self, station: u32) -> Option<Dot> {
        self.runs_of(station).next_back().map(Run::last)
    }

    /// Whether the set has this dot.
    #[must_use]
    pub fn contains(&self, dot: Dot) -> bool {
        self.intersects(dot.into())
    }

    /// Whether the set has any dot of the run.
    #[must_use]
    pub fn intersects(&self, run: Run) -> bool {
        self.run_before(run.last)
            .is_some_and(|held| held.last >= run.first)
    }

    /// Whether the set has every dot of the other.
    #[must_use]
    pub fn covers(&self, other: &Self) -> bool {
        if other.is_empty() {
            return true;
        }
        if other.len() > self.len() || other.station_count() > self.station_count() {
            return false;
        }
        other.beyond(self).next().is_none()
    }

    /// Whether the set has every dot of the run.
    pub(crate) fn holds(&self, run: Run) -> bool {
        self.run_before(run.first)
            .is_some_and(|held| held.last >= run.last)
    }

    pub(crate) fn dots(&self) -> impl Iterator<Item = Dot> + '_ {
        self.runs().flat_map(Run::dots)
    }

    /// Adds a run, joining every run it overlaps or touches.
    pub fn insert(&mut self, mut run: Run) {
        // Most runs arrive in order.
        if self.push(run) {
            return;
        }
        let before = self.run_before(run.first);
        if let Some(held) = before.filter(|held| held.meets(run)) {
            if held.last >= run.last {
                return;
            }
            // The run held grows in place.
            run.first = held.first;
            self.dots -= u128::from(held.width());
        }
        let known = before.is_some() || self.latest(run.station()).is_some();
        let reach = next(run.last).unwrap_or(run.last);
        let later = (Bound::Excluded(run.first), Bound::Included(reach));
        while let Some((&first, &last)) = self.runs.range(later).next() {
            self.runs.remove(&first);
            self.dots -= u128::from(Run { first, last }.width());
            run.last = run.last.max(last);
        }
        self.append(run, known);
    }

    // Takes out every dot of the run.
    fn remove(&mut self, cut: Run) {
        let mut found = false;
        while let Some(held) = self.run_before(cut.last)
            && held.last >= cut.first
        {
            found = true;
            self.runs.remove(&held.first);
            self.dots -= u128::from(held.width());
            for part in held.outside([cut]) {
                self.append(part, true);
            }
        }
        if found && self.latest(cut.station()).is_none() {
            self.stations -= 1;
        }
    }

    /// Appends a run in canonical order. Refuses one that is out of order or
    /// mergeable with its predecessor, so a decoder accepts one spelling.
    #[must_use = "a refused run is not in the set"]
    pub fn push(&mut self, run: Run) -> bool {
        let last = self.runs.last_key_value().map(|(_, &last)| last);
        let known = last.is_some_and(|last| last.station() == run.station());
        let follows = last.is_none_or(|last| {
            if known {
                last.counter() < run.first.counter() - 1
            } else {
                last.station() < run.station()
            }
        });
        if follows {
            self.append(run, known);
        }
        follows
    }

    // Takes a run that touches no other, except that it may replace a shorter one
    // with the same start. `known` says its station has dots.
    fn append(&mut self, run: Run, known: bool) {
        self.dots += u128::from(run.width());
        self.stations += usize::from(!known);
        self.runs.insert(run.first, run.last);
    }

    /// Adds every dot of the other set.
    pub fn extend(&mut self, other: &Self) {
        if other.runs.len() <= 1 || other.runs.len() < self.runs.len() / SEARCH {
            other.runs().for_each(|run| self.insert(run));
        } else {
            *self = self.union(other.runs());
        }
    }

    /// [`Self::extend`] by a set of any size, which may take its place.
    pub(crate) fn absorb(&mut self, mut other: Self) {
        if self.runs.len() < other.runs.len() {
            mem::swap(self, &mut other);
        }
        self.extend(&other);
    }

    /// The union with ascending runs, by walking both.
    pub(crate) fn union(&self, others: impl Iterator<Item = Run>) -> Self {
        Self::from_canonical(coalesce(merge(self.runs(), others)))
    }

    /// Members of `self` that `other` lacks, without walking shared dots.
    #[must_use]
    pub fn difference(&self, other: &Self) -> Self {
        // Cutting a copy pays only while few of its runs change.
        let few = self.runs.len() / SEARCH;
        let mut cut = other
            .runs()
            .flat_map(|cut| self.runs.range(cut.first..=cut.last));
        if other.runs.len() <= few && cut.nth(few).is_none() {
            let mut rest = self.clone();
            other.runs().for_each(|run| rest.remove(run));
            return rest;
        }
        // Replicas mostly compare equal histories, which needs no walk.
        if self == other {
            return Self::default();
        }
        Self::from_canonical(self.beyond(other))
    }

    /// Members common to both sets, without walking shared dots.
    #[must_use]
    pub(crate) fn intersection(&self, other: &Self) -> Self {
        if self.is_empty() || other.is_empty() {
            return Self::new();
        }
        if self == other {
            return self.clone();
        }
        let (small, large) = if self.runs.len() <= other.runs.len() {
            (self, other)
        } else {
            (other, self)
        };
        let (mut held, mut probe) = (small.runs(), large.cursor());
        let mut rest = None::<Run>;
        let overlap = iter::from_fn(move || {
            loop {
                let run = rest.take().or_else(|| held.next())?;
                let cut = probe.seek(run.first)?;
                if cut.first > run.last {
                    continue;
                }
                let start = run.first.max(cut.first);
                let end = run.last.min(cut.last);
                rest = run.after(end);
                return Some(Run {
                    first: start,
                    last: end,
                });
            }
        });
        Self::from_canonical(overlap)
    }

    // The runs of the difference.
    pub(crate) fn beyond(&self, other: &Self) -> impl Iterator<Item = Run> {
        let (mut held, mut cuts) = (self.runs(), other.cursor());
        let mut rest = None::<Run>;
        iter::from_fn(move || {
            loop {
                let run = rest.take().or_else(|| held.next())?;
                let Some(cut) = cuts.seek(run.first).filter(|cut| cut.first <= run.last) else {
                    return Some(run);
                };
                rest = run.after(cut.last);
                if let Some(part) = run.before(cut.first) {
                    return Some(part);
                }
            }
        })
    }

    pub(crate) fn cursor(&self) -> Cursor<'_> {
        let mut rest = self.runs.range(..);
        Cursor {
            head: rest.next().map(run),
            rest,
            set: self,
        }
    }

    // Builds the set of runs that ascend and never touch, without searching.
    fn from_canonical(mut runs: impl Iterator<Item = Run>) -> Self {
        let Some(first) = runs.next() else {
            return Self::new();
        };
        let (mut dots, mut stations, mut last) = (u128::from(first.width()), 1, first);
        let mut rest = runs
            .inspect(|run| {
                debug_assert!(last.first < run.first && !last.meets(*run));
                dots += u128::from(run.width());
                stations += usize::from(last.station() != run.station());
                last = *run;
            })
            .map(|run| (run.first, run.last));
        let mut runs = BTreeMap::new();
        if let Some(second) = rest.next() {
            let all = [(first.first, first.last), second].into_iter().chain(rest);
            runs = all.collect();
        } else {
            // Most sets have one run, which needs no buffer.
            runs.insert(first.first, first.last);
        }
        Self {
            dots,
            stations,
            runs,
        }
    }

    /// The run and station counts of the union with a disjoint set, without
    /// building it.
    pub(crate) fn counts_with(&self, fresh: &Self) -> (usize, usize) {
        let (mut runs, mut stations) = (self.runs.len() + fresh.runs.len(), self.stations);
        let mut station = None;
        for run in fresh.runs() {
            // Neither set has adjacent runs, so each contact joins two of them.
            let ends = [previous(run.first), next(run.last)];
            let contacts = ends.into_iter().flatten();
            runs -= contacts.filter(|&dot| self.contains(dot)).count();
            if station.replace(run.station()) != Some(run.station()) {
                stations += usize::from(self.latest(run.station()).is_none());
            }
        }
        (runs, stations)
    }

    // The station's run starting at or before `at`.
    fn run_before(&self, at: Dot) -> Option<Run> {
        self.runs
            .range(..=at)
            .next_back()
            .map(run)
            .filter(|held| held.station() == at.station())
    }
}

/// Looks up dots in ascending order.
///
/// It walks past a few runs and searches past many, so the cost follows the dots
/// asked for or the runs held, whichever are fewer.
pub(crate) struct Cursor<'a> {
    // The first run not passed.
    head: Option<Run>,
    rest: Range<'a, Dot, Dot>,
    set: &'a DotRuns,
}

impl Cursor<'_> {
    pub(crate) fn contains(&mut self, dot: Dot) -> bool {
        self.seek(dot).is_some_and(|run| run.first <= dot)
    }

    // The first run that ends at this dot or later.
    fn seek(&mut self, dot: Dot) -> Option<Run> {
        let mut passed = 0;
        while self.head.is_some_and(|run| run.last < dot) {
            passed += 1;
            if passed == SEARCH {
                let near = self.set.run_before(dot).map_or(dot, Run::first);
                self.rest = self.set.runs.range(near..);
            }
            self.head = self.rest.next().map(run);
        }
        self.head
    }
}

fn run((&first, &last): (&Dot, &Dot)) -> Run {
    Run { first, last }
}

// Interleaves runs that ascend on both sides.
fn merge(
    ours: impl Iterator<Item = Run>,
    theirs: impl Iterator<Item = Run>,
) -> impl Iterator<Item = Run> {
    let (mut ours, mut theirs) = (ours.peekable(), theirs.peekable());
    iter::from_fn(move || match (ours.peek(), theirs.peek()) {
        (Some(our), Some(their)) if their.first < our.first => theirs.next(),
        (Some(_), _) => ours.next(),
        (None, _) => theirs.next(),
    })
}

// Joins each run with those after it, for as long as they ascend and meet.
fn coalesce(runs: impl Iterator<Item = Run>) -> impl Iterator<Item = Run> {
    let mut runs = runs.peekable();
    iter::from_fn(move || {
        let mut run = runs.next()?;
        while let Some(more) = runs.next_if(|more| run.first <= more.first && run.meets(*more)) {
            run.last = run.last.max(more.last);
        }
        Some(run)
    })
}

/// Any order will do. Ascending runs cost least.
impl FromIterator<Run> for DotRuns {
    fn from_iter<I: IntoIterator<Item = Run>>(runs: I) -> Self {
        let mut set = Self::default();
        coalesce(runs.into_iter()).for_each(|run| set.insert(run));
        set
    }
}

impl FromIterator<Dot> for DotRuns {
    fn from_iter<I: IntoIterator<Item = Dot>>(dots: I) -> Self {
        dots.into_iter().map(Run::from).collect()
    }
}

/// The cost follows the number of stations and of runs above gaps, however long they are. The
/// [`DotSet`] stores as much, so what bounds it bounds this.
///
/// It lends its runs only as its version 1 frame, whose bytes Minerva never changes.
///
/// # Errors
///
/// When the set has no such frame, as with more than `usize::MAX` dots above gaps.
impl TryFrom<&DotSet> for DotRuns {
    type Error = HaveSetEncodeError;

    fn try_from(set: &DotSet) -> Result<Self, Self::Error> {
        fn take<const N: usize>(bytes: &mut &[u8]) -> [u8; N] {
            let (taken, rest) = bytes.split_first_chunk().expect("frames are whole");
            *bytes = rest;
            *taken
        }
        let frame = set.encode_v1()?;
        // A version, then the number of stations.
        let mut rest = &frame.as_bytes()[1 + size_of::<u32>()..];
        let mut held = Self::default();
        while !rest.is_empty() {
            let station = u32::from_be_bytes(take(&mut rest));
            let floor = u64::from_be_bytes(take(&mut rest));
            let above = u32::from_be_bytes(take(&mut rest));
            let above = (0..above).map(|_| [(); 2].map(|()| u64::from_be_bytes(take(&mut rest))));
            for [first, width] in iter::once([1, floor]).chain(above) {
                let ends = [first, first - 1 + width].map(|at| Dot::from_parts(station, at));
                // Only a floor can be zero, which is no run.
                if let [Ok(first), Ok(last)] = ends {
                    let ascends = held.push(Run { first, last });
                    debug_assert!(ascends, "frames hold maximal runs in order");
                }
            }
        }
        Ok(held)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::collections::BTreeSet;
    use proptest::prelude::*;
    use std::vec;
    use std::vec::Vec;

    fn dot(station: u32, counter: u64) -> Dot {
        Dot::from_parts(station, counter).unwrap()
    }

    fn span(station: u32, first: u64, last: u64) -> Run {
        Run::new(dot(station, first), dot(station, last)).unwrap()
    }

    fn runs() -> impl Strategy<Value = Vec<(u32, u64, u64)>> {
        prop::collection::vec((0u32..3, 1u64..40, 0u64..8), 0..24)
    }

    // Mostly far more runs than `SEARCH`, one of them the last station's only one.
    fn many() -> impl Strategy<Value = Vec<(u32, u64, u64)>> {
        let run = (0u32..3, 1u64..200, 0u64..2);
        let run = run.prop_map(|(at, first, extra)| (2 * at, first, extra));
        prop::collection::vec(run, 0..120).prop_map(|mut runs| {
            runs.push((5, 2, 1));
            runs
        })
    }

    fn few() -> impl Strategy<Value = Vec<(u32, u64, u64)>> {
        let run = prop_oneof![
            4 => (0u32..5, 1u64..200, 0u64..60),
            1 => (Just(5), 1u64..4, 0u64..3),
        ];
        prop::collection::vec(run, 0..4)
    }

    fn build(input: &[(u32, u64, u64)]) -> (DotRuns, BTreeSet<Dot>) {
        let (mut set, mut model) = (DotRuns::default(), BTreeSet::new());
        for &(station, first, extra) in input {
            set.insert(span(station, first, first + extra));
            model.extend((first..=first + extra).map(|counter| dot(station, counter)));
        }
        (set, model)
    }

    // Pushing accepts only canonical order, so a rebuild proves maximality.
    fn check(set: &DotRuns, model: &BTreeSet<Dot>) {
        assert!(set.dots().eq(model.iter().copied()));
        assert_eq!(set.len(), model.len() as u128);
        assert_eq!(set.is_empty(), model.is_empty());
        let mut rebuilt = DotRuns::default();
        assert!(set.runs().all(|run| rebuilt.push(run)));
        assert_eq!(&rebuilt, set);
        assert_eq!(&model.iter().copied().collect::<DotRuns>(), set);
        assert_eq!(&model.iter().rev().copied().collect::<DotRuns>(), set);
        let mut plain = DotSet::new();
        for &dot in model {
            let _ = plain.insert(dot);
        }
        assert_eq!(DotRuns::try_from(&plain).as_ref(), Ok(set));
        let stations: BTreeSet<_> = model.iter().map(|dot| dot.station()).collect();
        assert_eq!(set.station_count(), stations.len());
        assert!(set.stations().eq(stations));
        for station in 0..6 {
            let of = |dot: &&Dot| dot.station() == station;
            assert_eq!(set.latest(station), model.iter().rfind(of).copied());
            let named = set.runs().filter(|run| run.station() == station);
            assert!(set.runs_of(station).eq(named));
        }
    }

    proptest! {
        #[test]
        fn run_algebra_matches_an_explicit_set(
            left in runs(), right in runs(), probe in (0u32..3, 1u64..48, 0u64..8),
        ) {
            let (a, a_model) = build(&left);
            let (b, b_model) = build(&right);
            check(&a, &a_model);
            let fresh = b.difference(&a);
            check(&fresh, &(&b_model - &a_model));
            let mut union = a.clone();
            union.extend(&b);
            check(&union, &(&a_model | &b_model));
            let mut absorbed = a.clone();
            absorbed.absorb(b.clone());
            prop_assert_eq!(&absorbed, &union);
            prop_assert_eq!(
                a.counts_with(&fresh),
                (union.run_count(), union.station_count()),
            );
            prop_assert_eq!(a.covers(&b), b_model.is_subset(&a_model));
            prop_assert!(union.covers(&a) && union.covers(&b));
            // One run beside many takes the paths that search.
            let (one, one_model) = build(&[probe]);
            check(&a.difference(&one), &(&a_model - &one_model));
            check(&one.difference(&a), &(&one_model - &a_model));
            check(&a.intersection(&b), &(&a_model & &b_model));
            check(&b.intersection(&a), &(&a_model & &b_model));
            check(&a.intersection(&one), &(&a_model & &one_model));
            check(&one.intersection(&a), &(&a_model & &one_model));
            prop_assert_eq!(a.covers(&one), one_model.is_subset(&a_model));
            prop_assert_eq!(one.covers(&a), a_model.is_subset(&one_model));
            for (mut grown, more) in [(a.clone(), &one), (one.clone(), &a)] {
                grown.extend(more);
                check(&grown, &(&a_model | &one_model));
            }
            let (station, first, extra) = probe;
            let mut counters = first..=first + extra;
            prop_assert_eq!(a.contains(dot(station, first)), a_model.contains(&dot(station, first)));
            prop_assert_eq!(
                a.intersects(span(station, first, first + extra)),
                counters.any(|counter| a_model.contains(&dot(station, counter))),
            );
        }
    }

    proptest! {
        #[test]
        fn a_dot_of_any_station_parts_a_run(
            (first, extra) in (1u64..12, 0u64..6), (at, counter) in (0u32..3, 1u64..20),
        ) {
            let (run, dot) = (span(1, first, first + extra), dot(at, counter));
            let part = |side: Option<Run>| side.into_iter().flat_map(Run::dots).collect::<Vec<_>>();
            let of = |keep: fn(&Dot, &Dot) -> bool| {
                run.dots().filter(|other| keep(other, &dot)).collect::<Vec<_>>()
            };
            prop_assert_eq!(part(run.before(dot)), of(Dot::lt));
            prop_assert_eq!(part(run.after(dot)), of(Dot::gt));
        }
    }

    proptest! {
        // One side is searched and the other walked.
        #[test]
        fn a_few_runs_beside_many_match_an_explicit_set(
            many in many(), few in few(),
            asked in prop::collection::btree_set((0u32..6, 1u64..210), 0..12),
        ) {
            let ((many, many_model), (few, few_model)) = (build(&many), build(&few));
            check(&few.difference(&many), &(&few_model - &many_model));
            check(&many.difference(&few), &(&many_model - &few_model));
            check(&few.intersection(&many), &(&few_model & &many_model));
            check(&many.intersection(&few), &(&many_model & &few_model));
            let model = &many_model | &few_model;
            for (one, two) in [(&many, &few), (&few, &many)] {
                let [mut extended, mut absorbed] = [one.clone(), one.clone()];
                extended.extend(two);
                check(&extended, &model);
                absorbed.absorb(two.clone());
                prop_assert_eq!(absorbed, extended);
            }
            prop_assert_eq!(many.covers(&few), few_model.is_subset(&many_model));
            let mut cursor = many.cursor();
            for (station, counter) in asked {
                let dot = dot(station, counter);
                prop_assert_eq!(cursor.contains(dot), many_model.contains(&dot));
            }
        }
    }

    // Whoever decodes a `DotSet` bounds what it stores, not its dots.
    #[test]
    fn endless_runs_convert_at_one_step_each() {
        const TOP: u64 = u64::MAX;
        // Each station's floor, then the ends of its runs above gaps.
        let set = |rows: &[(u32, u64, &[[u64; 2]])]| {
            let mut bytes = vec![1];
            bytes.extend((rows.len() as u32).to_be_bytes());
            for (station, floor, above) in rows {
                bytes.extend(station.to_be_bytes());
                bytes.extend(floor.to_be_bytes());
                bytes.extend((above.len() as u32).to_be_bytes());
                for [first, last] in *above {
                    bytes.extend([*first, last - first + 1].map(u64::to_be_bytes).concat());
                }
            }
            let budget = minerva::metis::HaveSetDecodeBudget::new(usize::MAX);
            DotSet::from_bytes_with_budget(&bytes, budget).unwrap()
        };
        let sparse = set(&[
            (1, TOP, &[]),
            (2, TOP - 2, &[[TOP, TOP]]),
            (4, 0, &[[2, 3], [5, usize::MAX as u64 - 9], [TOP, TOP]]),
        ]);
        let mut runs = Ok(DotRuns::default());
        let usage = allocation_counter::measure(|| runs = DotRuns::try_from(&sparse));
        let expected = [
            span(1, 1, TOP),
            span(2, 1, TOP - 2),
            span(2, TOP, TOP),
            span(4, 2, 3),
            span(4, 5, usize::MAX as u64 - 9),
            span(4, TOP, TOP),
        ];
        let runs = runs.unwrap();
        assert!(runs.runs().eq(expected));
        assert_eq!(
            (runs.station_count(), runs),
            (3, expected.into_iter().collect())
        );
        assert!(usage.bytes_total < 2 * 1024, "{usage:?}");

        // Nothing can count the dots above the gaps of both.
        let long = [[2, usize::MAX as u64]];
        let both = set(&[(1, 0, &long)]).merge(&set(&[(2, 0, &long)]));
        assert!(matches!(
            DotRuns::try_from(&both),
            Err(HaveSetEncodeError::TooManyExceptions { station: 2 })
        ));
    }

    #[test]
    fn a_run_that_covers_many_is_not_cut_from_a_copy() {
        let gappy: DotRuns = (1..=4_096).map(|at| dot(1, 2 * at)).collect();
        let whole = DotRuns::from_iter([span(1, 1, 8_192)]);
        let mut rest = whole.clone();
        let usage = allocation_counter::measure(|| rest = gappy.difference(&whole));
        assert!(rest.is_empty());
        assert_eq!(usage.count_total, 0, "{usage:?}");
    }

    #[test]
    fn a_set_of_one_run_costs_one_allocation() {
        let (whole, end) = (
            DotRuns::from_iter([span(1, 1, 9)]),
            DotRuns::from_iter([dot(1, 9)]),
        );
        let mut parts = Vec::with_capacity(2);
        let usage = allocation_counter::measure(|| {
            parts.push(whole.difference(&end));
            parts.push(whole.clone());
            // It grows where it is.
            parts[1].insert(span(1, 5, 20));
        });
        assert_eq!(usage.count_total, 2, "{usage:?}");
        let expected = [8, 20].map(|last| DotRuns::from_iter([span(1, 1, last)]));
        assert_eq!(parts, expected);
    }

    #[test]
    fn push_refuses_unordered_and_mergeable_runs() {
        let mut set = DotRuns::default();
        assert!(set.push(span(1, 4, 6)));
        let before = set.clone();
        for run in [
            span(0, 9, 9),
            span(1, 2, 2),
            span(1, 6, 8),
            span(1, 7, 8),
            span(1, 1, 1),
        ] {
            assert!(!set.push(run));
            assert_eq!(set, before);
        }
        assert!(set.push(span(1, 8, 8)));
        assert!(set.push(span(2, 1, 1)));
        assert_eq!(set.run_count(), 3);
        assert_eq!(set.station_count(), 2);
        assert_eq!(Run::new(dot(1, 2), dot(1, 1)), None);
        assert_eq!(Run::new(dot(1, 1), dot(2, 1)), None);
    }

    #[test]
    fn the_counter_ceiling_is_an_ordinary_dot() {
        const TOP: u64 = u64::MAX;
        let whole = span(1, 1, TOP);
        assert_eq!(whole.width(), TOP);
        assert_eq!(whole.after(dot(1, TOP)), None);
        assert_eq!(whole.before(dot(1, 1)), None);
        let last = DotRuns::from_iter([dot(1, TOP), dot(2, 1)]);
        assert!(last.stations().eq([1, 2]));

        let mut set = DotRuns::from_iter([span(1, TOP, TOP), span(1, 1, TOP - 2), span(2, 1, TOP)]);
        assert_eq!(set.run_count(), 3);
        assert_eq!(set.latest(1), Some(dot(1, TOP)));
        let gap = DotRuns::from_iter([dot(1, TOP - 1)]);
        assert_eq!(set.counts_with(&gap), (2, 2));
        set.insert(span(1, TOP - 1, TOP));
        assert_eq!(set, DotRuns::from_iter([whole, span(2, 1, TOP)]));
        assert_eq!(set.len(), 2 * u128::from(TOP));
        assert!(!set.push(span(2, TOP, TOP)) && set.push(span(3, TOP, TOP)));
        assert!(set.difference(&set).is_empty());
        let sides = [span(1, 1, TOP - 2), span(1, TOP, TOP), span(2, 1, TOP)];
        let last = DotRuns::from_iter([dot(3, TOP)]);
        let rest = set.difference(&gap).difference(&last);
        assert!(rest.runs().eq(sides));
        assert!(DotRuns::from_iter([whole]).difference(&set).is_empty());
        assert_eq!(set.intersection(&gap), gap);
        assert_eq!(
            DotRuns::from_iter([whole]).intersection(&set),
            DotRuns::from_iter([whole])
        );
        assert_eq!(
            DotRuns::from_iter([whole]).intersection(&DotRuns::from_iter([span(2, 1, TOP)])),
            DotRuns::new()
        );
    }
}
