//! The have-set against its specification: plain sets of counters.
//!
//! Nothing here reads the representation, so these laws hold for any storage of
//! the exceptions. Each tape writes a window of counters above a held prefix,
//! which puts the same shapes at the bottom of the counter range and at its
//! ceiling.

extern crate alloc;
extern crate std;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::vec::Vec;
use core::hash::{Hash, Hasher};
use core::num::NonZeroU64;

use super::super::support::{dot, vv};
use crate::metis::{Dot, DotSet, DotStore, HaveSetDecodeBudget, HaveSetDecodeError};
use proptest::prelude::*;

/// Counters each window spans above its base.
const WINDOW: u64 = 40;
/// The deepest base: its window ends at the last counter.
const CEILING: u64 = u64::MAX - WINDOW;
const STATIONS: core::ops::Range<u32> = 0..3;

/// The public `Debug` text, spelled by deriving it on the documented shape.
mod spelled {
    use super::{BTreeMap, BTreeSet};

    #[derive(Debug)]
    pub(super) struct DotSet {
        #[expect(dead_code, reason = "read by the derived Debug")]
        pub(super) stations: BTreeMap<u32, StationDots>,
    }

    #[derive(Debug)]
    #[expect(dead_code, reason = "read by the derived Debug")]
    pub(super) struct StationDots {
        pub(super) floor: u64,
        pub(super) above: BTreeSet<u64>,
    }
}

/// One tape write, by offset into the window.
#[derive(Clone, Copy, Debug)]
enum Write {
    Point(u32, u64),
    Run(u32, u64, u32),
    Drop(u32, u64),
}

fn arb_tape() -> impl Strategy<Value = Vec<Write>> {
    let write = prop_oneof![
        3 => (STATIONS, 1..=WINDOW).prop_map(|(s, at)| Write::Point(s, at)),
        3 => (STATIONS, 1..=WINDOW, 1u32..12).prop_map(|(s, at, len)| Write::Run(s, at, len)),
        3 => (STATIONS, 1..=WINDOW).prop_map(|(s, at)| Write::Drop(s, at)),
    ];
    prop::collection::vec(write, 0..24)
}

fn arb_base() -> impl Strategy<Value = u64> {
    prop_oneof![Just(0), Just(CEILING)]
}

/// A have-set beside the counters it must hold above `base`.
///
/// Every counter through `base` is held at every station and left out of `rows`.
#[derive(Clone, Debug)]
struct Pair {
    base: u64,
    set: DotSet,
    rows: BTreeMap<u32, BTreeSet<u64>>,
}

impl Pair {
    fn new(base: u64) -> Self {
        let prefix: Vec<_> = STATIONS.map(|station| (station, base)).collect();
        Self {
            base,
            set: DotSet::from_cut(&vv(&prefix)),
            rows: STATIONS.map(|station| (station, BTreeSet::new())).collect(),
        }
    }

    /// Replays a tape, comparing every write's verdict.
    fn replay(base: u64, tape: &[Write]) -> Self {
        let mut pair = Self::new(base);
        for &write in tape {
            match write {
                Write::Point(station, at) => {
                    let counter = base + at;
                    let fresh = pair.rows.get_mut(&station).unwrap().insert(counter);
                    assert_eq!(pair.set.insert(dot(station, counter)), fresh);
                }
                Write::Run(station, at, len) => {
                    let first = base + at;
                    // A run past the last counter is truncated there.
                    let last = first.saturating_add(u64::from(len) - 1);
                    pair.rows.get_mut(&station).unwrap().extend(first..=last);
                    pair.set
                        .insert_run(station, NonZeroU64::new(first).unwrap(), len);
                }
                Write::Drop(station, at) => {
                    let counter = base + at;
                    let held = pair.rows.get_mut(&station).unwrap().remove(&counter);
                    assert_eq!(pair.set.remove(dot(station, counter)), held);
                }
            }
        }
        pair
    }

    fn with(&self, set: DotSet, keep: impl Fn(u32, u64) -> bool) -> Self {
        let rows = STATIONS
            .map(|station| {
                let window = (1..=2 * WINDOW).filter_map(|at| self.base.checked_add(at));
                (station, window.filter(|&c| keep(station, c)).collect())
            })
            .collect();
        Self {
            base: self.base,
            set,
            rows,
        }
    }

    fn holds(&self, station: u32, counter: u64) -> bool {
        self.rows[&station].contains(&counter)
    }

    fn floor(&self, station: u32) -> u64 {
        let mut floor = self.base;
        while let Some(next) = floor.checked_add(1)
            && self.holds(station, next)
        {
            floor = next;
        }
        floor
    }

    fn above(&self, station: u32) -> BTreeSet<u64> {
        let floor = self.floor(station);
        self.rows[&station]
            .iter()
            .copied()
            .filter(|&counter| counter > floor)
            .collect()
    }

    fn high_water(&self, station: u32) -> u64 {
        self.rows[&station].last().copied().unwrap_or(self.base)
    }

    fn missing(&self, station: u32) -> Vec<u64> {
        (self.base + 1..=self.high_water(station))
            .filter(|&counter| !self.holds(station, counter))
            .collect()
    }

    /// The stations canonical form keeps.
    fn present(&self) -> Vec<u32> {
        STATIONS
            .filter(|station| self.base > 0 || !self.rows[station].is_empty())
            .collect()
    }

    /// The dots of `counters` at each station, in dot order.
    fn dots(counters: impl Fn(u32) -> Vec<u64>) -> Vec<Dot> {
        STATIONS
            .flat_map(|station| {
                counters(station)
                    .into_iter()
                    .map(move |counter| dot(station, counter))
            })
            .collect()
    }

    /// The canonical frame, from one membership test per counter.
    fn frame(&self) -> Vec<u8> {
        let present = self.present();
        let mut frame = Vec::from([1u8]);
        frame.extend(u32::try_from(present.len()).unwrap().to_be_bytes());
        for station in present {
            let above = self.above(station);
            let starts: Vec<u64> = above
                .iter()
                .copied()
                .filter(|counter| !above.contains(&(counter - 1)))
                .collect();
            frame.extend(station.to_be_bytes());
            frame.extend(self.floor(station).to_be_bytes());
            frame.extend(u32::try_from(starts.len()).unwrap().to_be_bytes());
            for start in starts {
                let len = (start..=u64::MAX)
                    .take_while(|counter| above.contains(counter))
                    .count();
                frame.extend(start.to_be_bytes());
                frame.extend((len as u64).to_be_bytes());
            }
        }
        frame
    }

    /// Every read of the set, against the counters.
    fn check(&self) {
        let set = &self.set;
        let parked: usize = STATIONS.map(|station| self.above(station).len()).sum();
        assert_eq!(
            set.stations()
                .map(|row| (row.station(), row.floor(), row.high_water()))
                .collect::<Vec<_>>(),
            self.present()
                .into_iter()
                .map(|station| (station, self.floor(station), self.high_water(station)))
                .collect::<Vec<_>>()
        );
        assert_eq!(set.station_count(), self.present().len());
        assert_eq!(set.exceptions_len(), parked);
        for station in STATIONS {
            assert_eq!(set.floor().get(station), self.floor(station));
            assert_eq!(set.high_water().get(station), self.high_water(station));
            assert_eq!(set.high_water_of(station), self.high_water(station));
            assert_eq!(
                set.next_dot(station).counter(),
                self.high_water(station).saturating_add(1)
            );
            assert_eq!(
                set.holes_for(station).collect::<Vec<_>>(),
                self.missing(station)
            );
            for at in 1..=2 * WINDOW {
                if let Some(counter) = self.base.checked_add(at) {
                    assert_eq!(
                        set.contains(dot(station, counter)),
                        self.holds(station, counter)
                    );
                }
            }
        }
        let missing = Self::dots(|station| self.missing(station));
        assert!(set.holes().eq(missing.iter().copied()));
        assert_eq!(set.hole_count(), missing.len() as u64);

        let parked_dots = Self::dots(|station| self.above(station).into_iter().collect());
        assert!(set.exceptions().eq(parked_dots.iter().copied()));
        self.check_canonical();
        self.check_frame(parked);
        if self.base == 0 {
            self.check_walks();
        }
    }

    /// Equal counters are one value, one hash and one text, whatever the history.
    fn check_canonical(&self) {
        let mut rebuilt = Self::new(self.base).set;
        for (&station, row) in &self.rows {
            for &counter in row.iter().rev() {
                assert!(rebuilt.insert(dot(station, counter)));
            }
        }
        assert_eq!(self.set, rebuilt);
        let hash = |set: &DotSet| {
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            set.hash(&mut hasher);
            hasher.finish()
        };
        assert_eq!(hash(&self.set), hash(&rebuilt));

        let spelled = spelled::DotSet {
            stations: self
                .present()
                .into_iter()
                .map(|station| {
                    let row = spelled::StationDots {
                        floor: self.floor(station),
                        above: self.above(station),
                    };
                    (station, row)
                })
                .collect(),
        };
        assert_eq!(format!("{:?}", self.set), format!("{spelled:?}"));
        assert_eq!(format!("{:#?}", self.set), format!("{spelled:#?}"));
        assert_eq!(format!("{:02x?}", self.set), format!("{spelled:02x?}"));
    }

    /// The frame is the specified one and charges its budget per dot.
    fn check_frame(&self, parked: usize) {
        let frame = self.set.encode_v1().unwrap();
        assert_eq!(frame.as_bytes(), self.frame());
        assert_eq!(self.set.encoded_len(), Ok(frame.as_bytes().len()));
        assert_eq!(frame.required_budget(), HaveSetDecodeBudget::new(parked));
        assert_eq!(
            DotSet::from_bytes_with_budget(frame.as_bytes(), frame.required_budget()).as_ref(),
            Ok(&self.set)
        );
        if let Some(short) = parked.checked_sub(1) {
            let budget = HaveSetDecodeBudget::new(short);
            assert!(matches!(
                DotSet::from_bytes_with_budget(frame.as_bytes(), budget),
                Err(HaveSetDecodeError::RunTooLong { .. })
            ));
        }
    }

    /// The whole-set walks, which a base at the ceiling cannot finish.
    fn check_walks(&self) {
        let held = Self::dots(|station| self.rows[&station].iter().copied().collect());
        assert!(self.set.dots().eq(held.iter().copied()));

        let mut pages: BTreeMap<(u32, u64), u64> = BTreeMap::new();
        for dot in &held {
            *pages
                .entry((dot.station(), dot.counter() / 64))
                .or_default() |= 1 << (dot.counter() % 64);
        }
        let mut walked: Vec<((u32, u64), u64)> = Vec::new();
        for (key, mask) in self.set.occupancy_pages() {
            assert_ne!(mask, 0);
            match walked.last_mut() {
                Some((last, bits)) if *last == key => *bits |= mask,
                _ => walked.push((key, mask)),
            }
        }
        assert!(walked.into_iter().eq(pages));
    }
}

proptest! {
    #[test]
    fn prop_writes_and_reads_match_the_counters(base in arb_base(), tape in arb_tape()) {
        Pair::replay(base, &tape).check();
    }

    #[test]
    fn prop_binary_operations_match_the_counters(
        base in arb_base(), left in arb_tape(), right in arb_tape(),
    ) {
        let (a, b) = (Pair::replay(base, &left), Pair::replay(base, &right));
        a.with(a.set.merge(&b.set), |s, c| a.holds(s, c) || b.holds(s, c)).check();
        let mut folded = a.set.clone();
        folded.merge_from(&b.set);
        prop_assert_eq!(folded, a.set.merge(&b.set));
        a.with(a.set.intersect(&b.set), |s, c| a.holds(s, c) && b.holds(s, c)).check();

        for (x, y) in [(&a, &b), (&b, &a)] {
            let owed = Pair::dots(|s| x.rows[&s].difference(&y.rows[&s]).copied().collect());
            prop_assert!(x.set.difference(&y.set).eq(owed.iter().copied()));
            prop_assert_eq!(y.set.covers(&x.set), owed.is_empty());
            prop_assert!(x.set.merge(&y.set).covers(&y.set));
            prop_assert!(y.set.covers(&x.set.intersect(&y.set)));
        }
    }

    /// The survivor law on unrelated stores and contexts, in both forms.
    #[test]
    fn prop_store_merge_matches_the_counters(
        base in arb_base(),
        tapes in [arb_tape(), arb_tape(), arb_tape(), arb_tape()],
    ) {
        let [a, seen_a, b, seen_b] = tapes.map(|tape| Pair::replay(base, &tape));
        let survives = |s, c| {
            (a.holds(s, c) && (b.holds(s, c) || !seen_b.holds(s, c)))
                || (b.holds(s, c) && !seen_a.holds(s, c))
        };
        let pure = a.set.causal_merge(&seen_a.set, &b.set, &seen_b.set);
        let mut folded = a.set.clone();
        folded.causal_merge_from(&seen_a.set, &b.set, &seen_b.set);
        prop_assert_eq!(&folded, &pure);
        a.with(pure, survives).check();

        // A selection starts from nothing, so only a zero base keeps the frame.
        if base == 0 {
            a.with(a.set.novel_to(&seen_b.set), |s, c| a.holds(s, c) && !seen_b.holds(s, c))
                .check();
        }
    }
}

/// Unequal floors: one side's exceptions lie wholly inside the other's prefix.
#[test]
fn test_a_deep_prefix_holds_every_shallow_exception() {
    let shallow = Pair::replay(
        0,
        &[Write::Run(0, 2, 5), Write::Point(0, 9), Write::Run(1, 1, 3)],
    );
    let deep = Pair::replay(CEILING, &[Write::Run(0, 5, 4)]);
    assert!(deep.set.covers(&shallow.set));
    assert!(!shallow.set.covers(&deep.set));
    assert_eq!(shallow.set.merge(&deep.set), deep.set);
    assert_eq!(deep.set.merge(&shallow.set), deep.set);
    assert_eq!(shallow.set.intersect(&deep.set), shallow.set);
    assert_eq!(deep.set.intersect(&shallow.set), shallow.set);
    assert_eq!(shallow.set.difference(&deep.set).next(), None);
    assert!(deep.set.difference(&shallow.set).take(4).eq([
        dot(0, 1),
        dot(0, 7),
        dot(0, 8),
        dot(0, 10)
    ]));
}

/// A set of a few bytes prints a few, whatever it holds.
#[test]
fn test_debug_text_is_no_longer_than_the_set() {
    let above = |last: u64| {
        let mut set = DotSet::from_cut(&vv(&[(1, last)]));
        assert!(set.remove(dot(1, 1)) && set.insert(dot(2, 2)));
        format!("{set:?}")
    };
    assert!(above(1025).contains("above: {2, 3, 4,"));
    assert!(above(1025).ends_with(" 1024, 1025} }, 2: StationDots { floor: 0, above: {2} }} }"));
    assert_eq!(
        above(1026),
        "DotSet { stations: {\
         1: StationDots { floor: 0, above: {2..=1026} }, \
         2: StationDots { floor: 0, above: {2} }} }"
    );
    assert!(above(u64::MAX).contains("above: {2..=18446744073709551615}"));
}

#[test]
fn test_debug_text_and_frame_are_pinned() {
    let mut set = DotSet::new();
    for counter in [1, 2, 4, 5, 6, 9, u64::MAX] {
        assert!(set.insert(dot(3, counter)));
    }
    assert!(set.insert(dot(8, 1)));
    assert!(set.insert(dot(9, 2)));
    assert_eq!(
        format!("{set:?}"),
        "DotSet { stations: {\
         3: StationDots { floor: 2, above: {4, 5, 6, 9, 18446744073709551615} }, \
         8: StationDots { floor: 1, above: {} }, \
         9: StationDots { floor: 0, above: {2} }} }"
    );
    assert_eq!(
        format!("{set:#?}").lines().take(12).collect::<Vec<_>>(),
        [
            "DotSet {",
            "    stations: {",
            "        3: StationDots {",
            "            floor: 2,",
            "            above: {",
            "                4,",
            "                5,",
            "                6,",
            "                9,",
            "                18446744073709551615,",
            "            },",
            "        },",
        ]
    );
    let words = [
        &[1u8, 0, 0, 0, 3][..],
        &[0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3],
        &[0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 3],
        &[0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 1],
        &[
            255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 1,
        ],
        &[0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
        &[0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
        &[0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1],
    ];
    assert_eq!(set.encode_v1().unwrap().as_bytes(), words.concat());
}

/// One deletion in a long document parks the rest and still counts dots.
#[test]
fn test_one_deletion_counts_every_parked_dot() {
    let mut set = DotSet::from_cut(&vv(&[(1, 10_000)]));
    assert!(set.remove(dot(1, 10)));
    assert_eq!(set.exceptions_len(), 9_990);
    assert_eq!(set.hole_count(), 1);
    assert_eq!(set.encode_v1().unwrap().as_bytes().len(), 5 + 16 + 16);
    assert!(set.insert(dot(1, 10)));
    assert_eq!(set, DotSet::from_cut(&vv(&[(1, 10_000)])));
}

/// Parked runs fill whole pages of 64, and share pages at both ends.
#[test]
fn test_parked_runs_cross_pages() {
    let tape = [Write::Run(0, 60, 140), Write::Run(0, 202, 60)];
    Pair::replay(0, &tape).check();
}
