extern crate alloc;

use alloc::collections::BTreeSet;
use core::num::NonZeroU64;

/// One station's received dots, compactly: the gap-free prefix `1..=floor` plus
/// the exceptions received above it.
///
/// Private to the dot-set module tree. The codec reads the compact form
/// directly to emit maximal runs, and rebuilds it from a decoded frame.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub(super) struct StationDots {
    /// The greatest `n` such that every dot `1..=n` has been received.
    pub(super) floor: u64,
    /// Dots received out of order, all `> floor + 1` (a dot at `floor + 1` is
    /// absorbed into the floor immediately, so the form is canonical).
    pub(super) above: BTreeSet<u64>,
}

impl StationDots {
    /// Whether `dot` has been received: inside the prefix or among the
    /// exceptions.
    pub(super) fn contains(&self, dot: u64) -> bool {
        dot <= self.floor || self.above.contains(&dot)
    }

    /// Whether this station's dots contain every dot the `other` station holds,
    /// computed on the floors and exception runs without enumerating a dot.
    ///
    /// `other`'s dots are its prefix `1..=other.floor` and its parked
    /// exceptions. The prefix is covered iff either `other.floor <= self.floor`
    /// (self's own prefix already spans it) or every dot of the tail
    /// `self.floor+1 ..= other.floor` sits in self's exceptions, which is a
    /// range *count* against `above` rather than a per-dot probe. Each of
    /// `other`'s exceptions must then lie at or below self's floor or among
    /// self's exceptions.
    pub(super) fn covers(&self, other: &Self) -> bool {
        // The prefix tail self must fill from its exceptions to cover other's
        // deeper floor. When other's floor is the shallower one the tail is
        // empty and the prefix is covered outright.
        if other.floor > self.floor {
            let tail_len = other.floor - self.floor;
            // Every dot in `(self.floor, other.floor]` must be a self exception;
            // count them by range instead of enumerating the span. `above` holds
            // only dots `> floor`, so the lower bound is `self.floor + 1`.
            let filled = self
                .above
                .range(self.floor.saturating_add(1)..=other.floor)
                .count();
            if u64::try_from(filled).unwrap_or(u64::MAX) != tail_len {
                return false;
            }
        }
        // Other's exceptions all lie strictly above other's floor, hence strictly
        // above the shared prefix; each must be held by self directly.
        other.above.iter().all(|&dot| self.contains(dot))
    }

    /// The greatest received dot: the last exception, or the floor when none.
    pub(super) fn high_water(&self) -> u64 {
        self.above.last().copied().unwrap_or(self.floor)
    }

    /// Records one dot, returning whether it was absent.
    pub(super) fn insert(&mut self, dot: NonZeroU64) -> bool {
        let counter = dot.get();
        if self.contains(counter) {
            return false;
        }
        if counter == self.floor.saturating_add(1) {
            self.floor = counter;
            self.absorb();
        } else {
            let _ = self.above.insert(counter);
        }
        true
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
        if start <= self.floor.saturating_add(1) {
            if last > self.floor {
                self.floor = last;
                // A saturating split point at the ceiling would retain
                // `u64::MAX` above an equal floor.
                match self.floor.checked_add(1) {
                    Some(next) => self.above = self.above.split_off(&next),
                    None => self.above.clear(),
                }
                self.absorb();
            }
        } else {
            self.above.extend(start..=last);
        }
    }

    /// Folds any newly contiguous exceptions into the floor, restoring the
    /// canonical (maximally absorbed) form.
    pub(super) fn absorb(&mut self) {
        while self.floor < u64::MAX && self.above.remove(&(self.floor + 1)) {
            self.floor += 1;
        }
    }

    /// Removes one dot, returning whether it was held. The *store-role* write
    /// (the survivor law shrinks a presence store); the receipt-role have-set
    /// stays grow-only, which is why this is not public.
    ///
    /// Removing an exception is an `O(log)` set removal. Removing a dot at or
    /// below the floor retracts the floor to `dot - 1` and parks the rest of
    /// the old prefix (`dot + 1 ..= floor`) as exceptions: `O(floor - dot)`
    /// once, the compact form's honest price for a mid-prefix removal (the
    /// pure survivor rebuild pays the same shape on *every* fold instead).
    /// Canonical form is preserved: every parked dot is `> floor + 1` after
    /// the retraction, and absorption cannot apply (the removed dot's slot is
    /// the gap).
    pub(super) fn remove(&mut self, dot: u64) -> bool {
        if dot > self.floor {
            return self.above.remove(&dot);
        }
        if dot == 0 || self.floor == 0 {
            return false;
        }
        // Guarded so the parked range never computes `u64::MAX + 1`: at
        // `dot == floor` the range is empty, and at the ceiling the
        // unguarded `dot + 1` would overflow (wrap to an unbounded extend
        // in release). The `absorb` guard's mirror.
        if dot < self.floor {
            self.above.extend((dot + 1)..=self.floor);
        }
        self.floor = dot - 1;
        true
    }

    /// The union of two stations' dots: the larger prefix plus every exception
    /// it does not already cover, re-absorbed.
    pub(super) fn merge(&self, other: &Self) -> Self {
        let floor = self.floor.max(other.floor);
        let mut above = BTreeSet::new();
        for &dot in &self.above {
            if dot > floor {
                let _ = above.insert(dot);
            }
        }
        for &dot in &other.above {
            if dot > floor {
                let _ = above.insert(dot);
            }
        }
        let mut merged = Self { floor, above };
        merged.absorb();
        merged
    }

    /// The intersection of two stations' dots: dots held by both, re-absorbed.
    ///
    /// The shared floor is the meet of the two floors (every dot at or below it
    /// is on both sides). A dot strictly above it survives iff both stations
    /// hold it, which splits into two disjoint, individually sorted sources:
    /// the exceptions both sides park (a linear merge of the two sorted `above`
    /// sets), and the *cross* dots one side parks inside the other's deeper
    /// prefix (`floor < dot <= peer.floor`, a prefix range of that side's
    /// `above`). A cross dot lies at or below the peer's floor while a
    /// both-parked dot lies strictly above it, so the two sources never overlap.
    /// Directly inserting both walks avoids the full-size temporary vector used
    /// by `BTreeSet::from_iter`. Split out of
    /// [`DotSet::intersect`](crate::metis::DotSet::intersect) so the causal
    /// kernel can reuse the meet on a single station without materializing a
    /// whole `DotSet`.
    pub(super) fn intersect(&self, other: &Self) -> Self {
        let floor = self.floor.min(other.floor);
        // The in-order-receipt common case: neither side parks an exception, so
        // the meet is the bare floor with nothing above and no absorb pass. This
        // skips the intersection-and-range iterator setup, which is pure overhead
        // when both `above` sets are empty (the deep-floor hot path).
        if self.above.is_empty() && other.above.is_empty() {
            return Self {
                floor,
                above: BTreeSet::new(),
            };
        }
        // At most one side sits below the other's floor, so at most one carries
        // *cross* dots: exceptions it parks inside the peer's deeper prefix
        // (`floor < dot <= peer.floor`). Only the side whose floor equals the
        // meet can have them, and only when the peer's floor is strictly deeper;
        // otherwise the range is empty. `range` panics on an inverted bound, so
        // the guard is load-bearing, not decorative.
        let mut above = BTreeSet::new();
        for &dot in self.above.intersection(&other.above) {
            let _ = above.insert(dot);
        }
        // The shallower side contributes its exceptions inside the deeper
        // prefix. Keeping each borrow inside its ordering branch makes the
        // ownership boundary explicit; equal floors contribute none.
        match self.floor.cmp(&other.floor) {
            core::cmp::Ordering::Less => {
                for &dot in self.above.range(floor.saturating_add(1)..=other.floor) {
                    let _ = above.insert(dot);
                }
            }
            core::cmp::Ordering::Greater => {
                for &dot in other.above.range(floor.saturating_add(1)..=self.floor) {
                    let _ = above.insert(dot);
                }
            }
            core::cmp::Ordering::Equal => {}
        }
        let mut common = Self { floor, above };
        common.absorb();
        common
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
    left: StationDots,
    right: StationDots,
) -> StationDots {
    left.merge(&right)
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
    use super::{
        BTreeSet, NonZeroU64, StationDots, station_dots_absorb_extraction_root,
        station_dots_insert_extraction_root, station_dots_insert_run_extraction_root,
        station_dots_remove_extraction_root,
    };
    use proptest::prelude::*;

    fn denotation(station: &StationDots) -> BTreeSet<u64> {
        (1..=station.floor)
            .chain(station.above.iter().copied())
            .collect()
    }

    #[test]
    fn absorb_preserves_dots_and_stops_at_the_first_gap() {
        let before = StationDots {
            floor: 1,
            above: BTreeSet::from([2, 3, 5]),
        };
        let expected = denotation(&before);

        let after = station_dots_absorb_extraction_root(before);

        assert_eq!(after.floor, 3);
        assert_eq!(after.above, BTreeSet::from([5]));
        assert_eq!(denotation(&after), expected);
    }

    #[test]
    fn insertion_fills_a_gap_and_absorbs_the_contiguous_exception_run() {
        let before = StationDots {
            floor: 1,
            above: BTreeSet::from([3, 4, 7]),
        };

        let (after, inserted) =
            station_dots_insert_extraction_root(before, NonZeroU64::new(2).unwrap());

        assert!(inserted);
        assert_eq!(after.floor, 4);
        assert_eq!(after.above, BTreeSet::from([7]));
    }

    #[test]
    fn insertion_refuses_prefix_and_exception_duplicates_without_change() {
        let before = StationDots {
            floor: 2,
            above: BTreeSet::from([5]),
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
            above: BTreeSet::from([5]),
        };

        let after =
            station_dots_insert_run_extraction_root(before.clone(), NonZeroU64::new(3).unwrap(), 0);

        assert_eq!(after, before);
    }

    #[test]
    fn removal_retracts_a_prefix_and_parks_its_survivors() {
        let before = StationDots {
            floor: 5,
            above: BTreeSet::from([8]),
        };

        let (after, removed) = station_dots_remove_extraction_root(before, 3);

        assert!(removed);
        assert_eq!(after.floor, 2);
        assert_eq!(after.above, BTreeSet::from([4, 5, 8]));
        assert_eq!(denotation(&after), BTreeSet::from([1, 2, 4, 5, 8]));
    }

    #[test]
    fn removal_of_zero_or_a_missing_counter_is_unchanged() {
        let before = StationDots {
            floor: 2,
            above: BTreeSet::from([5]),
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
            above: BTreeSet::new(),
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
            let canonical = after.above.iter().all(|counter| {
                after.floor.checked_add(1).is_none_or(|next| *counter > next)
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
            let canonical = after.above.iter().all(|counter| {
                after.floor.checked_add(1).is_none_or(|next| *counter > next)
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
            let canonical = after.above.iter().all(|counter| {
                after.floor.checked_add(1).is_none_or(|next| *counter > next)
            });

            prop_assert_eq!(removed, was_present);
            prop_assert_eq!(denotation(&after), expected);
            prop_assert!(canonical);
            prop_assert!(after.floor <= floor);
        }
    }
}
