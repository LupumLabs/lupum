extern crate alloc;

use alloc::collections::{BTreeMap, btree_map};
use core::fmt;
use core::ops::RangeInclusive;

/// Counters held as maximal runs.
///
/// Each entry of `runs` maps the first counter of a run to its last, with
/// `first <= last`, and at least one missing counter separates neighbouring
/// runs. Equal sets therefore have equal entries. `dots` counts the held
/// counters. A dot counter is never zero, so that count fits a `u64`.
///
/// Every range argument is a nonempty `first..=last` with `first >= 1`.
#[derive(Clone, Default, PartialEq, Eq, Hash)]
pub(super) struct RunSet {
    runs: BTreeMap<u64, u64>,
    dots: u64,
}

const fn run_len(first: u64, last: u64) -> u64 {
    (last - first).saturating_add(1)
}

impl RunSet {
    pub(super) const fn new() -> Self {
        Self {
            runs: BTreeMap::new(),
            dots: 0,
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.runs.is_empty()
    }

    /// The number of held counters, not of runs.
    pub(super) const fn dots(&self) -> u64 {
        self.dots
    }

    pub(super) fn run_count(&self) -> usize {
        self.runs.len()
    }

    /// The greatest held counter.
    pub(super) fn last(&self) -> Option<u64> {
        self.runs.last_key_value().map(|(_, &last)| last)
    }

    /// The maximal runs `(first, last)`, ascending.
    pub(super) fn runs(&self) -> impl Iterator<Item = (u64, u64)> + '_ {
        self.runs.iter().map(|(&first, &last)| (first, last))
    }

    /// The held counters, ascending.
    pub(super) fn counters(&self) -> Counters<'_> {
        Counters {
            runs: self.runs.iter(),
            current: None,
            left: self.dots,
        }
    }

    pub(super) fn contains(&self, counter: u64) -> bool {
        self.run_at(counter).is_some()
    }

    /// Whether every counter in `first..=last` is held, which takes one run.
    pub(super) fn holds(&self, first: u64, last: u64) -> bool {
        self.run_at(first).is_some_and(|(_, end)| last <= end)
    }

    /// A cursor on `lowest`, a run below every held one, or on the first held
    /// run when there is none.
    pub(super) fn cursor(&self, lowest: Option<(u64, u64)>) -> Cursor<'_> {
        let mut cursor = Cursor {
            set: self,
            ahead: self.runs.range(..),
            at: lowest,
        };
        if lowest.is_none() {
            cursor.step();
        }
        cursor
    }

    /// Adds every counter in `first..=last`, returning whether one was missing.
    pub(super) fn insert(&mut self, first: u64, last: u64) -> bool {
        let (mut start, mut end) = (first, last);
        // Ascending input lands past the last run and needs no search.
        let appends = self.last().is_none_or(|end| end.saturating_add(1) < first);
        // Fold in each run that overlaps or touches the range, from the top.
        while !appends
            && let Some((&held, &held_end)) = self.runs.range(..=last.saturating_add(1)).next_back()
            && first <= held_end.saturating_add(1)
        {
            if held <= first && last <= held_end {
                return false;
            }
            self.dots -= run_len(held, held_end);
            end = end.max(held_end);
            if held <= first {
                // The lowest one keeps its key and grows in place.
                start = held;
                break;
            }
            let _ = self.runs.remove(&held);
        }
        let _ = self.runs.insert(start, end);
        self.dots = self.dots.saturating_add(run_len(start, end));
        true
    }

    /// Drops every held counter in `first..=last`.
    pub(super) fn remove(&mut self, first: u64, last: u64) {
        // Cut the run around `first`, so that every run to drop starts in range.
        if let Some((start, end)) = self.run_at(first)
            && start < first
        {
            let _ = self.runs.insert(start, first - 1);
            let _ = self.runs.insert(first, end);
        }
        while let Some((&start, &end)) = self.runs.range(first..=last).next() {
            let _ = self.runs.remove(&start);
            self.dots -= run_len(start, end.min(last));
            if last < end {
                let _ = self.runs.insert(last + 1, end);
            }
        }
    }

    /// Moves every run that the prefix `1..=floor` overlaps or touches into it,
    /// and returns the end of the grown prefix.
    pub(super) fn absorb_into(&mut self, mut floor: u64) -> u64 {
        while let Some((&start, &end)) = self.runs.first_key_value()
            && start <= floor.saturating_add(1)
        {
            let _ = self.runs.remove(&start);
            self.dots -= run_len(start, end);
            floor = floor.max(end);
        }
        floor
    }

    /// The run that holds `counter`.
    fn run_at(&self, counter: u64) -> Option<(u64, u64)> {
        self.runs
            .range(..=counter)
            .next_back()
            .map(|(&start, &end)| (start, end))
            .filter(|&(_, end)| counter <= end)
    }
}

/// The runs a [`Cursor`] steps over before it searches.
const STEPS: usize = 8;

/// Reads runs at ascending counters, a near one by steps and a far one by a
/// search. So walking two sets together costs no search per run, and a short
/// set does not walk a long one.
pub(super) struct Cursor<'a> {
    set: &'a RunSet,
    ahead: btree_map::Range<'a, u64, u64>,
    at: Option<(u64, u64)>,
}

impl Cursor<'_> {
    /// The first run that ends at `counter` or later. A later call must not
    /// name a smaller counter.
    pub(super) fn seek(&mut self, counter: u64) -> Option<(u64, u64)> {
        for _ in 0..STEPS {
            match self.at {
                Some((_, end)) if end < counter => self.step(),
                found => return found,
            }
        }
        if self.at.is_some_and(|(_, end)| end < counter) {
            let from = self.set.run_at(counter).map_or(counter, |(start, _)| start);
            self.ahead = self.set.runs.range(from..);
            self.step();
        }
        self.at
    }

    fn step(&mut self) {
        self.at = self.ahead.next().map(|(&start, &end)| (start, end));
    }
}

/// The longest run whose counters are listed one by one in `Debug` output.
const LISTED: u64 = 1024;

/// Lists counters, not runs: this text is part of the public `Debug` output of
/// [`DotSet`](super::DotSet). Only a run too long to list is shown as a range,
/// so that the text is never much larger than the set.
impl fmt::Debug for RunSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut set = f.debug_set();
        for (first, last) in self.runs() {
            if run_len(first, last) > LISTED {
                let _ = set.entry(&(first..=last));
            } else {
                let _ = set.entries(first..=last);
            }
        }
        set.finish()
    }
}

/// Borrowed, lazy enumeration of the held counters.
pub(super) struct Counters<'a> {
    runs: btree_map::Iter<'a, u64, u64>,
    current: Option<RangeInclusive<u64>>,
    left: u64,
}

impl Iterator for Counters<'_> {
    type Item = u64;

    fn next(&mut self) -> Option<u64> {
        loop {
            if let Some(counter) = self.current.as_mut().and_then(Iterator::next) {
                self.left -= 1;
                return Some(counter);
            }
            let (&first, &last) = self.runs.next()?;
            self.current = Some(first..=last);
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = usize::try_from(self.left);
        (left.unwrap_or(usize::MAX), left.ok())
    }
}

#[cfg(test)]
impl FromIterator<u64> for RunSet {
    fn from_iter<I: IntoIterator<Item = u64>>(counters: I) -> Self {
        let mut set = Self::new();
        for counter in counters {
            let _ = set.insert(counter, counter);
        }
        set
    }
}

#[cfg(test)]
impl<const N: usize> From<[u64; N]> for RunSet {
    fn from(counters: [u64; N]) -> Self {
        counters.into_iter().collect()
    }
}

#[cfg(test)]
mod tests;
