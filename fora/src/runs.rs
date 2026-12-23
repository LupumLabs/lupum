//! Dot sets as maximal runs.
//!
//! Minerva's [`DotSet`] materializes every dot above a hole. One old survivor under a long
//! retired history would then cost the whole history, so anything that describes *removed* dots
//! is held here, where cost follows the number of runs.

use alloc::collections::BTreeSet;
use alloc::vec::Vec;
use core::cmp::max;
use core::ops::RangeInclusive;

use minerva::metis::{Dot, DotSet};

pub(crate) fn succ(dot: Dot) -> Option<Dot> {
    let counter = dot.counter_nonzero().checked_add(1)?;
    Some(Dot::new(dot.station(), counter))
}

fn pred(dot: Dot) -> Option<Dot> {
    Dot::from_parts(dot.station(), dot.counter() - 1).ok()
}

/// A nonempty contiguous run of one station's dots.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Run {
    first: Dot,
    last: Dot,
}

impl Run {
    /// Refuses an empty, reversed, or cross-station run.
    pub(crate) fn new(first: Dot, last: Dot) -> Option<Self> {
        (first.station() == last.station() && first <= last).then_some(Self { first, last })
    }

    pub(crate) const fn first(self) -> Dot {
        self.first
    }

    pub(crate) const fn last(self) -> Dot {
        self.last
    }

    pub(crate) const fn station(self) -> u32 {
        self.first.station()
    }

    pub(crate) const fn range(self) -> RangeInclusive<Dot> {
        self.first..=self.last
    }

    /// Dots past the first: `len - 1`, which cannot overflow.
    pub(crate) const fn extent(self) -> u64 {
        self.last.counter() - self.first.counter()
    }
}

/// A set of dots, ascending and maximal: no two runs touch.
#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub(crate) struct Runs(Vec<Run>);

impl Runs {
    pub(crate) const fn new() -> Self {
        Self(Vec::new())
    }

    pub(crate) fn from_run(run: Run) -> Self {
        Self(Vec::from([run]))
    }

    pub(crate) fn as_slice(&self) -> &[Run] {
        &self.0
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }

    /// Appends a run that starts no earlier than the last one, coalescing on contact.
    fn push(&mut self, run: Run) {
        debug_assert!(self.0.last().is_none_or(|last| last.first <= run.first));
        match self.0.last_mut() {
            Some(last)
                if run.first <= last.last || succ(last.last).is_some_and(|d| d == run.first) =>
            {
                last.last = max(last.last, run.last);
            }
            _ => self.0.push(run),
        }
    }

    /// Appends a run only if the result is still canonical without coalescing.
    pub(crate) fn push_canonical(&mut self, run: Run) -> bool {
        let clear = self.0.last().is_none_or(|last| {
            last.last < run.first && succ(last.last).is_none_or(|next| next != run.first)
        });
        if clear {
            self.0.push(run);
        }
        clear
    }

    /// Collects dots offered in ascending order.
    pub(crate) fn from_ascending(dots: impl IntoIterator<Item = Dot>) -> Self {
        let mut runs = Self::new();
        for dot in dots {
            runs.push(Run {
                first: dot,
                last: dot,
            });
        }
        runs
    }

    /// The union of many sets, in one sort: joining them one at a time costs their square.
    pub(crate) fn join<'a>(sets: impl IntoIterator<Item = &'a Self>) -> Self {
        let mut all: Vec<Run> = sets.into_iter().flat_map(|set| &set.0).copied().collect();
        // Stable, since that sort merges what is already in order.
        all.sort_by_key(|run| run.first);
        let mut runs = Self::new();
        for run in all {
            runs.push(run);
        }
        runs
    }

    /// Every dot `seen` holds.
    pub(crate) fn of(seen: &DotSet) -> Self {
        let mut runs = Self::new();
        let mut above = seen.exceptions().peekable();
        for row in seen.stations() {
            if let (Ok(first), Ok(last)) = (
                Dot::from_parts(row.station(), 1),
                Dot::from_parts(row.station(), row.floor()),
            ) {
                runs.push(Run { first, last });
            }
            while let Some(dot) = above.next_if(|dot| dot.station() == row.station()) {
                runs.push(Run {
                    first: dot,
                    last: dot,
                });
            }
        }
        runs
    }

    pub(crate) fn contains(&self, dot: Dot) -> bool {
        let after = self.0.partition_point(|run| run.first <= dot);
        after > 0 && dot <= self.0[after - 1].last
    }

    /// The latest dot of `station`.
    pub(crate) fn latest_of(&self, station: u32) -> Option<Dot> {
        let after = self.0.partition_point(|run| run.station() <= station);
        let run = self.0[..after].last()?;
        (run.station() == station).then_some(run.last)
    }

    /// The runs of the named stations.
    pub(crate) fn at(&self, stations: &BTreeSet<u32>) -> Self {
        let named = |run: &&Run| stations.contains(&run.station());
        Self(self.0.iter().filter(named).copied().collect())
    }

    /// The set less `holes`, which must ascend.
    pub(crate) fn without(&self, holes: impl IntoIterator<Item = Dot>) -> Self {
        let mut out = Self::new();
        let mut holes = holes.into_iter().peekable();
        for &run in &self.0 {
            while holes.next_if(|hole| *hole < run.first).is_some() {}
            let mut start = Some(run.first);
            while let Some(hole) = holes.next_if(|hole| *hole <= run.last) {
                let before = start.zip(pred(hole));
                if let Some(kept) = before.and_then(|(first, last)| Run::new(first, last)) {
                    out.push(kept);
                }
                start = succ(hole);
            }
            if let Some(kept) = start.and_then(|first| Run::new(first, run.last)) {
                out.push(kept);
            }
        }
        out
    }

    /// The set less everything `seen` holds.
    pub(crate) fn unseen_by(&self, seen: &DotSet) -> Self {
        let mut clipped = Self::new();
        for &run in &self.0 {
            let floor = seen.station(run.station()).map_or(0, |row| row.floor());
            let first = floor
                .checked_add(1)
                .and_then(|next| Dot::from_parts(run.station(), next).ok())
                .map(|next| max(next, run.first));
            if let Some(kept) = first.and_then(|first| Run::new(first, run.last)) {
                clipped.push(kept);
            }
        }
        clipped.without(seen.exceptions())
    }

    pub(crate) fn union(&self, other: &Self) -> Self {
        Self::join([self, other])
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    fn dots() -> impl Strategy<Value = BTreeSet<Dot>> {
        prop::collection::btree_set((1u32..4, 1u64..24), 0..40).prop_map(|raw| {
            raw.into_iter()
                .map(|(station, counter)| Dot::from_parts(station, counter).unwrap())
                .collect()
        })
    }

    fn expand(runs: &Runs) -> BTreeSet<Dot> {
        let each = |run: &Run| {
            let station = run.station();
            (run.first().counter()..=run.last().counter())
                .map(move |counter| Dot::from_parts(station, counter).unwrap())
        };
        runs.as_slice().iter().flat_map(each).collect()
    }

    fn have(dots: &BTreeSet<Dot>) -> DotSet {
        let mut set = DotSet::new();
        for &dot in dots {
            let _ = set.insert(dot);
        }
        set
    }

    proptest! {
        #[test]
        fn runs_agree_with_plain_sets(a in dots(), b in dots(), c in dots()) {
            let (ra, rb) = (
                Runs::from_ascending(a.iter().copied()),
                Runs::from_ascending(b.iter().copied()),
            );
            prop_assert_eq!(&expand(&ra), &a);
            prop_assert_eq!(&Runs::of(&have(&a)), &ra);
            prop_assert_eq!(expand(&ra.union(&rb)), &a | &b);
            prop_assert_eq!(expand(&ra.without(b.iter().copied())), &a - &b);
            prop_assert_eq!(&ra.unseen_by(&have(&b)), &ra.without(b.iter().copied()));
            for &dot in a.union(&b) {
                prop_assert_eq!(ra.contains(dot), a.contains(&dot));
            }
            // Equal sets have one spelling.
            prop_assert_eq!(ra.union(&rb), rb.union(&ra));
            let rc = Runs::from_ascending(c);
            prop_assert_eq!(Runs::join([&ra, &rb, &rc]), ra.union(&rb).union(&rc));
        }
    }

    /// One set at a time, this would copy five billion runs.
    #[test]
    fn joining_many_sets_does_not_cost_their_square() {
        let lone = |station| Runs::from_ascending([Dot::from_parts(station, 1).unwrap()]);
        let sets: Vec<_> = (1..=100_000).rev().map(lone).collect();
        assert_eq!(Runs::join(&sets).len(), sets.len());
    }

    #[test]
    fn the_counter_ceiling_does_not_overflow() {
        let top = Dot::from_parts(1, u64::MAX).unwrap();
        let runs = Runs::from_ascending([top]);
        assert!(runs.contains(top));
        assert!(runs.without([top]).is_empty());
        assert_eq!(runs.union(&runs), runs);
    }
}
