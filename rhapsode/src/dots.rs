//! Dot sets held as maximal runs of consecutive counters.

use alloc::collections::BTreeMap;
use core::iter;
use core::num::NonZeroU64;

use minerva::metis::{Dot, DotSet};

/// Consecutive dots of one station. Never empty.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Run {
    first: Dot,
    last: Dot,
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

    /// The part before a dot of the same station.
    pub(crate) fn before(self, dot: Dot) -> Option<Self> {
        Self::new(self.first, self.last.min(previous(dot)?))
    }

    /// The part after a dot of the same station.
    pub(crate) fn after(self, dot: Dot) -> Option<Self> {
        Self::new(self.first.max(next(dot)?), self.last)
    }

    /// The parts outside ascending cuts of the same station.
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
    // The first and last dot of each run.
    runs: BTreeMap<Dot, Dot>,
    stations: usize,
    dots: u128,
}

impl DotRuns {
    /// The empty set.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            runs: BTreeMap::new(),
            stations: 0,
            dots: 0,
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
        other.runs().all(|run| self.holds(run))
    }

    /// Whether the set has every dot of the run.
    pub(crate) fn holds(&self, run: Run) -> bool {
        self.run_before(run.first)
            .is_some_and(|held| held.last >= run.last)
    }

    pub(crate) fn dots(&self) -> impl Iterator<Item = Dot> + '_ {
        self.runs().flat_map(|run| {
            (run.first.counter()..=run.last.counter()).map(move |counter| {
                Dot::from_parts(run.station(), counter).expect("run counters are one-based")
            })
        })
    }

    /// Adds a run, joining every run it overlaps or touches.
    pub fn insert(&mut self, mut run: Run) {
        if let Some(held) = self.run_before(run.first)
            && held.last.counter() >= run.first.counter() - 1
        {
            if held.last >= run.last {
                return;
            }
            run.first = held.first;
        }
        let known = self.latest(run.station()).is_some();
        let reach = next(run.last).unwrap_or(run.last);
        while let Some((&first, &last)) = self.runs.range(run.first..=reach).next() {
            self.runs.remove(&first);
            self.dots -= u128::from(Run { first, last }.width());
            run.last = run.last.max(last);
        }
        self.append(run, known);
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

    // Takes a run that touches no other. `known` says its station has dots.
    fn append(&mut self, run: Run, known: bool) {
        self.dots += u128::from(run.width());
        self.stations += usize::from(!known);
        self.runs.insert(run.first, run.last);
    }

    /// Adds every dot of the other set.
    pub fn extend(&mut self, other: &Self) {
        for run in other.runs() {
            self.insert(run);
        }
    }

    /// Members of `self` that `other` lacks, without walking shared dots.
    #[must_use]
    pub fn difference(&self, other: &Self) -> Self {
        let mut kept = Self::default();
        // Replicas mostly compare equal histories, which needs no search.
        if self == other {
            return kept;
        }
        for held in self.runs() {
            let from = other
                .run_before(held.first)
                .map_or(held.first, |cut| cut.first);
            let cuts = other.runs.range(from..=held.last).map(run);
            kept.extend_canonical(held.outside(cuts));
        }
        kept
    }

    // Takes runs that ascend past every other without touching.
    fn extend_canonical(&mut self, runs: impl IntoIterator<Item = Run>) {
        for run in runs {
            let appended = self.push(run);
            debug_assert!(appended, "the runs ascend and stay apart");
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

fn run((&first, &last): (&Dot, &Dot)) -> Run {
    Run { first, last }
}

impl FromIterator<Run> for DotRuns {
    fn from_iter<I: IntoIterator<Item = Run>>(runs: I) -> Self {
        let mut set = Self::default();
        for run in runs {
            set.insert(run);
        }
        set
    }
}

impl FromIterator<Dot> for DotRuns {
    fn from_iter<I: IntoIterator<Item = Dot>>(dots: I) -> Self {
        dots.into_iter().map(Run::from).collect()
    }
}

/// Costs the set's floors and the dots above its gaps.
#[doc(hidden)]
impl From<&DotSet> for DotRuns {
    fn from(set: &DotSet) -> Self {
        let mut runs = Self::default();
        let mut above = set.exceptions().peekable();
        for row in set.stations() {
            let floor = Dot::from_parts(row.station(), row.floor()).ok();
            let least = Dot::new(row.station(), NonZeroU64::MIN);
            let mut open = floor.and_then(|floor| Run::new(least, floor));
            while let Some(dot) = above.next_if(|dot| dot.station() == row.station()) {
                match &mut open {
                    Some(run) if next(run.last) == Some(dot) => run.last = dot,
                    _ => runs.extend_canonical(open.replace(dot.into())),
                }
            }
            runs.extend_canonical(open);
        }
        runs
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::collections::BTreeSet;
    use proptest::prelude::*;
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
        assert_eq!(&model.iter().rev().copied().collect::<DotRuns>(), set);
        let mut plain = DotSet::new();
        for &dot in model {
            let _ = plain.insert(dot);
        }
        assert_eq!(&DotRuns::from(&plain), set);
        let stations: BTreeSet<_> = model.iter().map(|dot| dot.station()).collect();
        assert_eq!(set.station_count(), stations.len());
        for station in 0..4 {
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
            prop_assert_eq!(
                a.counts_with(&fresh),
                (union.run_count(), union.station_count()),
            );
            prop_assert_eq!(a.covers(&b), b_model.is_subset(&a_model));
            prop_assert!(union.covers(&a) && union.covers(&b));
            let (station, first, extra) = probe;
            let mut counters = first..=first + extra;
            prop_assert_eq!(a.contains(dot(station, first)), a_model.contains(&dot(station, first)));
            prop_assert_eq!(
                a.intersects(span(station, first, first + extra)),
                counters.any(|counter| a_model.contains(&dot(station, counter))),
            );
        }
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
    }
}
