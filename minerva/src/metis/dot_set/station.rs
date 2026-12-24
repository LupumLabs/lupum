use core::num::NonZeroU64;

use super::run_set::{Cursor, RunSet};

/// One station's received dots, compactly: the gap-free prefix `1..=floor` plus
/// the runs received above it.
///
/// Private to the dot-set module tree. The codec reads the compact form
/// directly to emit its runs, and rebuilds it from a decoded frame.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub(super) struct StationDots {
    /// The greatest `n` such that every dot `1..=n` has been received.
    pub(super) floor: u64,
    /// Dots received out of order, all `> floor + 1` (a dot at `floor + 1` is
    /// absorbed into the floor immediately, so the form is canonical).
    pub(super) above: RunSet,
}

impl StationDots {
    /// Whether no dot has been received; canonical form keeps no such row.
    pub(super) fn is_empty(&self) -> bool {
        self.floor == 0 && self.above.is_empty()
    }

    /// Whether `dot` has been received: inside the prefix or among the
    /// exceptions.
    pub(super) fn contains(&self, dot: u64) -> bool {
        dot <= self.floor || self.above.contains(dot)
    }

    /// The maximal runs of received dots, ascending: the prefix, then the
    /// exceptions.
    pub(super) fn runs(&self) -> impl Iterator<Item = (u64, u64)> + '_ {
        (self.floor > 0)
            .then_some((1, self.floor))
            .into_iter()
            .chain(self.above.runs())
    }

    /// A cursor over [`runs`](Self::runs).
    fn cursor(&self) -> Cursor<'_> {
        self.above
            .cursor((self.floor > 0).then_some((1, self.floor)))
    }

    /// The missing dots below the high water, ascending.
    pub(super) fn holes(&self) -> impl Iterator<Item = u64> + '_ {
        let mut held = self.floor;
        self.above
            .runs()
            .flat_map(move |(first, last)| core::mem::replace(&mut held, last) + 1..first)
    }

    /// Whether this station's dots contain every dot the `other` station holds.
    ///
    /// Both forms are maximal, so the prefix must fit the prefix here, where
    /// `floor + 1` is missing, and each run of `other` must lie inside one run
    /// here: one lookup per run, whatever its length.
    pub(super) fn covers(&self, other: &Self) -> bool {
        other.floor <= self.floor
            && other
                .above
                .runs()
                .all(|(first, last)| last <= self.floor || self.above.holds(first, last))
    }

    /// The greatest received dot: the last exception, or the floor when none.
    pub(super) fn high_water(&self) -> u64 {
        self.above.last().unwrap_or(self.floor)
    }

    /// Records one dot, returning whether it was absent.
    pub(super) fn insert(&mut self, dot: NonZeroU64) -> bool {
        self.insert_span(dot.get(), dot.get())
    }

    /// Records a contiguous run, truncating it at the counter ceiling.
    pub(super) fn insert_run(&mut self, first: NonZeroU64, len: u32) {
        if len == 0 {
            return;
        }
        let start = first.get();
        // Nonzero length keeps the inclusive bounds ordered; saturation
        // truncates the run at the counter ceiling.
        let last = start.saturating_add(u64::from(len) - 1);
        let _ = self.insert_span(start, last);
    }

    /// Records every dot in `first..=last`, a nonempty span with `first >= 1`,
    /// returning whether one was absent.
    ///
    /// The one place a dot enters the compact form: a span that reaches
    /// `floor + 1` raises the floor and absorbs, any other parks.
    fn insert_span(&mut self, first: u64, last: u64) -> bool {
        if first > self.floor.saturating_add(1) {
            return self.above.insert(first, last);
        }
        let raises = last > self.floor;
        if raises {
            self.floor = last;
            self.absorb();
        }
        raises
    }

    /// Folds the exceptions the floor covers or touches into it, restoring the
    /// canonical (maximally absorbed) form.
    pub(super) fn absorb(&mut self) {
        self.floor = self.above.absorb_into(self.floor);
    }

    /// Removes one dot, returning whether it was held. The *store-role* write
    /// (the survivor law shrinks a presence store); the receipt-role have-set
    /// stays grow-only, which is why this is not public.
    pub(super) fn remove(&mut self, dot: u64) -> bool {
        let held = dot != 0 && self.contains(dot);
        if held {
            self.remove_span(dot, dot);
        }
        held
    }

    /// Removes every held dot in `first..=last`, a nonempty span with
    /// `first >= 1`.
    ///
    /// A removal at or below the floor retracts the floor to `first - 1` and
    /// parks the rest of the old prefix as one run, so it costs a lookup and
    /// not the length of the prefix. Canonical form is preserved: `first` is
    /// missing, so nothing above it can be absorbed.
    pub(super) fn remove_span(&mut self, first: u64, last: u64) {
        let floor = self.floor;
        if last > floor {
            self.above.remove(first, last);
        }
        if first <= floor {
            self.floor = first - 1;
            // Guarded so the parked run never computes `u64::MAX + 1`.
            if last < floor {
                let _ = self.above.insert(last + 1, floor);
            }
        }
    }

    /// The union in place: the longer prefix plus every run of either side it
    /// does not already cover, absorbed. One edit per run of `other`.
    pub(super) fn merge_from(&mut self, other: &Self) {
        for (first, last) in other.runs() {
            let _ = self.insert_span(first, last);
        }
    }

    /// The intersection of two stations' dots: dots held by both.
    ///
    /// Each side skips to where the other can next hold a dot, so runs that the
    /// other does not reach cost nothing. Prefixes are runs here, which covers
    /// the *cross* dots one side parks inside the other's deeper prefix. Split
    /// out of [`DotSet::intersect`](crate::metis::DotSet::intersect) so the
    /// causal kernel can reuse the meet on a single station without
    /// materializing a whole `DotSet`.
    pub(super) fn intersect(&self, other: &Self) -> Self {
        // In-order receipt on both sides, the common case, skips the walk.
        if self.above.is_empty() && other.above.is_empty() {
            return Self {
                floor: self.floor.min(other.floor),
                above: RunSet::new(),
            };
        }
        let (mut mine, mut theirs) = (self.cursor(), other.cursor());
        let mut common = Self::default();
        let mut next = Some(1);
        while let Some(from) = next
            && let Some((start, end)) = mine.seek(from)
            && let Some((their_start, their_end)) = theirs.seek(from)
        {
            let (first, last) = (start.max(their_start), end.min(their_end));
            next = if first <= last {
                let _ = common.insert_span(first, last);
                last.checked_add(1)
            } else {
                Some(first)
            };
        }
        common
    }

    /// The maximal runs of dots held here and missing from `other`, ascending.
    pub(super) fn owed<'a>(&'a self, other: &'a Self) -> impl Iterator<Item = (u64, u64)> + 'a {
        let (mut mine, mut theirs) = (self.cursor(), other.cursor());
        let mut next = Some(1);
        core::iter::from_fn(move || {
            loop {
                let from = next?;
                let (start, last) = mine.seek(from)?;
                let first = start.max(from);
                let end = match theirs.seek(first) {
                    Some((held, held_end)) if held <= first => {
                        next = held_end.checked_add(1);
                        continue;
                    }
                    Some((held, _)) => last.min(held - 1),
                    None => last,
                };
                next = end.checked_add(1);
                return Some((first, end));
            }
        })
    }

    /// The dots held here and missing from `other`.
    pub(super) fn without(&self, other: &Self) -> Self {
        let mut rest = Self::default();
        for (first, last) in self.owed(other) {
            let _ = rest.insert_span(first, last);
        }
        rest
    }
}

// Owned extraction contact for station-local canonicalization.
#[allow(dead_code)]
pub(super) fn station_dots_absorb_extraction_root(mut station: StationDots) -> StationDots {
    station.absorb();
    station
}

// Owned extraction contact for station-local point insertion.
#[allow(dead_code)]
pub(super) fn station_dots_insert_extraction_root(
    mut station: StationDots,
    dot: NonZeroU64,
) -> (StationDots, bool) {
    let inserted = station.insert(dot);
    (station, inserted)
}

// Owned extraction contact for station-local run insertion.
#[allow(dead_code)]
pub(super) fn station_dots_insert_run_extraction_root(
    mut station: StationDots,
    first: NonZeroU64,
    len: u32,
) -> StationDots {
    station.insert_run(first, len);
    station
}

// Owned extraction contact for station-local removal.
#[allow(dead_code)]
pub(super) fn station_dots_remove_extraction_root(
    mut station: StationDots,
    dot: u64,
) -> (StationDots, bool) {
    let removed = station.remove(dot);
    (station, removed)
}

// Owned extraction contacts for station-local binary operations.
#[allow(dead_code)]
#[allow(clippy::needless_pass_by_value)]
pub(super) fn station_dots_merge_extraction_root(
    mut left: StationDots,
    right: StationDots,
) -> StationDots {
    left.merge_from(&right);
    left
}

#[allow(dead_code)]
#[allow(clippy::needless_pass_by_value)]
pub(super) fn station_dots_intersect_extraction_root(
    left: StationDots,
    right: StationDots,
) -> StationDots {
    left.intersect(&right)
}

#[cfg(test)]
mod tests {
    extern crate alloc;

    use super::{
        NonZeroU64, RunSet, StationDots, station_dots_absorb_extraction_root,
        station_dots_insert_extraction_root, station_dots_insert_run_extraction_root,
        station_dots_remove_extraction_root,
    };
    use alloc::collections::BTreeSet;
    use proptest::prelude::*;

    fn denotation(station: &StationDots) -> BTreeSet<u64> {
        (1..=station.floor)
            .chain(station.above.counters())
            .collect()
    }

    /// A station of up to 150 runs, near each other or far apart.
    fn arb_station() -> impl Strategy<Value = StationDots> {
        let run = (prop_oneof![9 => 1u64..5, 1 => 1u64..400], 1u32..4);
        (0u64..200, prop::collection::vec(run, 0..150)).prop_map(|(floor, runs)| {
            let mut station = StationDots {
                floor,
                above: RunSet::new(),
            };
            let mut next = floor;
            for (gap, len) in runs {
                next += gap;
                station.insert_run(NonZeroU64::new(next).unwrap(), len);
                next += u64::from(len);
            }
            station
        })
    }

    proptest! {
        #[test]
        fn walking_two_stations_matches_their_dots(a in arb_station(), b in arb_station()) {
            let (in_a, in_b) = (denotation(&a), denotation(&b));
            let common = a.intersect(&b);
            prop_assert_eq!(&common, &b.intersect(&a));
            prop_assert_eq!(denotation(&common), &in_a & &in_b);
            let rest = a.without(&b);
            prop_assert_eq!(denotation(&rest), &in_a - &in_b);
            prop_assert!(a.owed(&b).eq(rest.runs()));
            let holes: BTreeSet<u64> = (1..=a.high_water()).filter(|dot| !in_a.contains(dot)).collect();
            prop_assert!(a.holes().eq(holes));
        }
    }

    #[test]
    fn absorb_preserves_dots_and_stops_at_the_first_gap() {
        let before = StationDots {
            floor: 1,
            above: RunSet::from([2, 3, 5]),
        };
        let expected = denotation(&before);

        let after = station_dots_absorb_extraction_root(before);

        assert_eq!(after.floor, 3);
        assert_eq!(after.above, RunSet::from([5]));
        assert_eq!(denotation(&after), expected);
    }

    #[test]
    fn insertion_fills_a_gap_and_absorbs_the_contiguous_exception_run() {
        let before = StationDots {
            floor: 1,
            above: RunSet::from([3, 4, 7]),
        };

        let (after, inserted) =
            station_dots_insert_extraction_root(before, NonZeroU64::new(2).unwrap());

        assert!(inserted);
        assert_eq!(after.floor, 4);
        assert_eq!(after.above, RunSet::from([7]));
    }

    #[test]
    fn insertion_refuses_prefix_and_exception_duplicates_without_change() {
        let before = StationDots {
            floor: 2,
            above: RunSet::from([5]),
        };

        for duplicate in [2, 5] {
            let (after, inserted) = station_dots_insert_extraction_root(
                before.clone(),
                NonZeroU64::new(duplicate).unwrap(),
            );
            assert!(!inserted);
            assert_eq!(after, before);
        }
    }

    #[test]
    fn zero_length_run_is_unchanged() {
        let before = StationDots {
            floor: 2,
            above: RunSet::from([5]),
        };

        let after =
            station_dots_insert_run_extraction_root(before.clone(), NonZeroU64::new(3).unwrap(), 0);

        assert_eq!(after, before);
    }

    #[test]
    fn removal_retracts_a_prefix_and_parks_its_survivors() {
        let before = StationDots {
            floor: 5,
            above: RunSet::from([8]),
        };

        let (after, removed) = station_dots_remove_extraction_root(before, 3);

        assert!(removed);
        assert_eq!(after.floor, 2);
        assert_eq!(after.above, RunSet::from([4, 5, 8]));
        assert_eq!(denotation(&after), BTreeSet::from([1, 2, 4, 5, 8]));
    }

    #[test]
    fn removal_of_zero_or_a_missing_counter_is_unchanged() {
        let before = StationDots {
            floor: 2,
            above: RunSet::from([5]),
        };

        for missing in [0, 4] {
            let (after, removed) = station_dots_remove_extraction_root(before.clone(), missing);
            assert!(!removed);
            assert_eq!(after, before);
        }
    }

    #[test]
    fn removal_at_the_counter_ceiling_parks_no_overflowing_range() {
        let before = StationDots {
            floor: u64::MAX,
            above: RunSet::new(),
        };

        let (after, removed) = station_dots_remove_extraction_root(before, u64::MAX);

        assert!(removed);
        assert_eq!(after.floor, u64::MAX - 1);
        assert!(after.above.is_empty());
    }

    proptest! {
        #[test]
        fn absorb_preserves_absorbable_station_denotation(
            floor in 0_u64..=256,
            candidates in proptest::collection::vec(1_u64..=512, 0..96),
        ) {
            let above = candidates
                .into_iter()
                .filter(|counter| *counter > floor)
                .collect();
            let before = StationDots { floor, above };
            let expected = denotation(&before);
            let old_floor = before.floor;

            let after = station_dots_absorb_extraction_root(before);
            let canonical = after.above.counters().all(|counter| {
                after.floor.checked_add(1).is_none_or(|next| counter > next)
            });

            prop_assert!(old_floor <= after.floor);
            prop_assert!(canonical);
            prop_assert_eq!(denotation(&after), expected);
        }

        #[test]
        fn insertion_is_exact_idempotent_and_canonical(
            floor in 0_u64..=256,
            candidates in proptest::collection::btree_set(1_u64..=512, 0..96),
            dot in 1_u64..=512,
        ) {
            let above = candidates
                .into_iter()
                .filter(|counter| *counter > floor.saturating_add(1))
                .collect();
            let before = StationDots { floor, above };
            let mut expected = denotation(&before);
            let was_absent = expected.insert(dot);

            let (after, inserted) = station_dots_insert_extraction_root(
                before,
                NonZeroU64::new(dot).unwrap(),
            );
            let (duplicate, inserted_again) = station_dots_insert_extraction_root(
                after.clone(),
                NonZeroU64::new(dot).unwrap(),
            );

            prop_assert_eq!(inserted, was_absent);
            prop_assert_eq!(denotation(&after), expected);
            let canonical = after.above.counters().all(|counter| {
                after.floor.checked_add(1).is_none_or(|next| counter > next)
            });
            prop_assert!(canonical);
            prop_assert!(!inserted_again);
            prop_assert_eq!(duplicate, after);
        }

        #[test]
        fn run_insertion_agrees_with_point_insertion(
            floor in 0_u64..=256,
            candidates in proptest::collection::btree_set(1_u64..=512, 0..96),
            first in prop_oneof![1_u64..=512, (u64::MAX - 32)..=u64::MAX],
            len in 0_u32..=64,
        ) {
            let above = candidates
                .into_iter()
                .filter(|counter| *counter > floor.saturating_add(1))
                .collect();
            let before = StationDots { floor, above };
            let first = NonZeroU64::new(first).unwrap();
            let after = station_dots_insert_run_extraction_root(
                before.clone(),
                first,
                len,
            );
            let mut pointwise = before;

            if len != 0 {
                let last = first.get().saturating_add(u64::from(len) - 1);
                let mut counter = first.get();
                loop {
                    let _ = pointwise.insert(NonZeroU64::new(counter).unwrap());
                    if counter >= last {
                        break;
                    }
                    counter += 1;
                }
            }

            prop_assert_eq!(after, pointwise);
        }

        #[test]
        fn removal_is_exact_and_canonical(
            floor in 0_u64..=256,
            candidates in proptest::collection::btree_set(1_u64..=512, 0..96),
            dot in 0_u64..=512,
        ) {
            let above = candidates
                .into_iter()
                .filter(|counter| *counter > floor.saturating_add(1))
                .collect();
            let before = StationDots { floor, above };
            let mut expected = denotation(&before);
            let was_present = expected.remove(&dot);

            let (after, removed) = station_dots_remove_extraction_root(before, dot);
            let canonical = after.above.counters().all(|counter| {
                after.floor.checked_add(1).is_none_or(|next| counter > next)
            });

            prop_assert_eq!(removed, was_present);
            prop_assert_eq!(denotation(&after), expected);
            prop_assert!(canonical);
            prop_assert!(after.floor <= floor);
        }
    }
}
