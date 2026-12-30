//! Contiguous insertion runs and the rank law their elements follow.
//!
//! A writer ranks each element one tick above everything it holds, and anchors
//! at the origin only in an empty document. In any complete history:
//!
//! - ticks start at one and leave no gap,
//! - ticks rise along each station's counters and from anchor to dependent,
//! - an element anchored at the origin has tick one.
//!
//! Local edits and joins preserve the law.

use core::num::NonZeroU32;

use minerva::kairos::{Kairos, LocalClock, TimeSource};
use minerva::metis::{Anchor, Dot, Locus, Rhapsody};

use crate::domain::Run;

/// The rank a writer assigns at a one-based tick.
pub(crate) fn rank_at(station: u32, tick: u64) -> Kairos {
    Kairos::new(tick >> 16, tick as u16, station, 0u16)
}

/// Inverts [`rank_at`]. Ranks that no writer assigns to this dot have no tick.
pub(crate) fn tick_of(dot: Dot, rank: Kairos) -> Option<u64> {
    let tick = (u128::from(rank.physical()) << 16) | u128::from(rank.logical());
    let tick = u64::try_from(tick).ok().filter(|&tick| tick != 0)?;
    (rank == rank_at(dot.station(), tick)).then_some(tick)
}

/// Consecutive dots of one station at consecutive ticks. Each element after
/// the first is anchored after its predecessor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct InsertionRun {
    pub(crate) first: Dot,
    pub(crate) anchor: Anchor,
    pub(crate) len: NonZeroU32,
    pub(crate) first_tick: u64,
}

impl InsertionRun {
    pub(crate) fn dot_at(&self, offset: u32) -> Dot {
        Dot::from_parts(
            self.first.station(),
            self.first.counter() + u64::from(offset),
        )
        .expect("retained limit bounds every counter")
    }

    pub(crate) fn last(&self) -> Dot {
        self.dot_at(self.len.get() - 1)
    }

    pub(crate) fn dots(&self) -> Run {
        Run::new(self.first, self.last()).expect("later offsets have later counters")
    }

    pub(crate) const fn last_tick(&self) -> u64 {
        self.first_tick + self.len.get() as u64 - 1
    }

    pub(crate) fn locus_at(&self, offset: u32) -> Locus {
        Locus {
            anchor: match offset.checked_sub(1) {
                None => self.anchor,
                Some(previous) => Anchor::After(self.dot_at(previous).into()),
            },
            rank: rank_at(self.first.station(), self.first_tick + u64::from(offset)),
        }
    }

    /// The least tick of an element that this run holds or that follows it at
    /// the same station. The tick is exact within the run.
    pub(crate) fn least_tick(&self, dot: Dot) -> Option<u64> {
        let ahead = dot.counter().checked_sub(self.first.counter())?;
        (dot.station() == self.first.station()).then_some(self.first_tick.saturating_add(ahead))
    }

    /// Whether some complete history could hold this run.
    ///
    /// Ticks never fall below their station's counters, so an anchor's counter
    /// alone can show that it is no predecessor.
    pub(crate) fn is_assignable(&self) -> bool {
        let anchored = match self.anchor.dot() {
            None => self.first_tick == 1,
            Some(anchor) => {
                anchor.counter < self.first_tick
                    && (anchor.station != self.first.station()
                        || anchor.counter < self.first.counter())
            }
        };
        anchored && self.first.counter() <= self.first_tick
    }

    /// The run without its first `count` elements, unless none remain.
    pub(crate) fn skip(&self, count: u32) -> Option<Self> {
        let len = NonZeroU32::new(self.len.get().checked_sub(count)?)?;
        Some(Self {
            first: self.dot_at(count),
            anchor: self.locus_at(count).anchor,
            len,
            first_tick: self.first_tick + u64::from(count),
        })
    }

    /// Weaves one by one where elements wait for their anchors, since Minerva
    /// checks a bulk run against every waiting element.
    pub(crate) fn weave_singly(self, sequence: &mut Rhapsody) -> bool {
        (0..self.len.get()).all(|offset| sequence.weave(self.dot_at(offset), self.locus_at(offset)))
    }

    pub(crate) fn weave(self, sequence: &mut Rhapsody) -> bool {
        let station = self.first.station();
        let mut offset = 0;
        while offset < self.len.get() {
            let first = self.dot_at(offset);
            let locus = self.locus_at(offset);
            let (physical, logical) = (locus.rank.physical(), locus.rank.logical());
            // The clock skips u16::MAX and rejects station zero. Weave those
            // ranks explicitly, then resume bulk writes after each rollover.
            let span = (self.len.get() - offset).min(u32::from(u16::MAX - logical));
            if station == 0 || span < 2 {
                if !sequence.weave(first, locus) {
                    return false;
                }
                offset += 1;
            } else {
                let clock = LocalClock::new(RankTime(physical), station).expect("nonzero station");
                // Skip to the first logical tick with one constant-time reservation.
                if let Some(skip) = NonZeroU32::new(u32::from(logical)) {
                    let _ = clock.now_run(skip, 0u16);
                }
                let ranks = clock.now_run(NonZeroU32::new(span).expect("bulk span"), 0u16);
                if !sequence.weave_run(first, locus.anchor, ranks) {
                    return false;
                }
                offset += span;
            }
        }
        true
    }
}

// A rank reservation is derived entirely from retained history.
struct RankTime(u64);

impl TimeSource for RankTime {
    fn now(&self) -> u64 {
        self.0
    }
}

#[cfg(test)]
mod tests {
    use core::num::NonZeroU32;

    use minerva::kairos::Kairos;
    use minerva::metis::{Anchor, Dot, Rhapsody};
    use proptest::prelude::*;

    use super::{InsertionRun, rank_at, tick_of};

    fn dot(station: u32, counter: u64) -> Dot {
        Dot::from_parts(station, counter).expect("one-based counter")
    }

    fn run(
        station: u32,
        first_counter: u64,
        anchor: Anchor,
        len: u32,
        first_tick: u64,
    ) -> InsertionRun {
        InsertionRun {
            first: dot(station, first_counter),
            anchor,
            len: NonZeroU32::new(len).expect("nonzero length"),
            first_tick,
        }
    }

    #[test]
    fn rank_at_and_tick_of_boundary_values() {
        for station in [0u32, 1, 42, u32::MAX] {
            let d = dot(station, 1);
            // Zero tick is never assigned and must never invert to Some.
            assert_eq!(tick_of(d, rank_at(station, 0)), None);
            for tick in [
                1u64,
                2,
                u64::from(u16::MAX) - 1,
                u64::from(u16::MAX),
                u64::from(u16::MAX) + 1,
                (1u64 << 32) - 1,
                1u64 << 32,
                u64::MAX - 1,
                u64::MAX,
            ] {
                let rank = rank_at(station, tick);
                assert_eq!(tick_of(d, rank), Some(tick));
                // Wrong station must reject.
                let other = dot(station.wrapping_add(1), 1);
                assert_eq!(tick_of(other, rank), None);
                // Non-zero sublogical field must reject.
                let bad_sub = Kairos::new(rank.physical(), rank.logical(), station, 1u16);
                assert_eq!(tick_of(d, bad_sub), None);
            }
            // Physical timestamp above u64::MAX >> 16 overflows u64 ticks and must return None.
            let overflow_phys = (u64::MAX >> 16) + 1;
            let overflow_rank = Kairos::new(overflow_phys, 0u16, station, 0u16);
            assert_eq!(tick_of(d, overflow_rank), None);
        }
    }

    #[test]
    fn weave_matches_weave_singly_across_station_zero_and_u16_rollovers() {
        // Exercise station 0, rollover across u16::MAX -> u16::MAX + 1, and multi-page rollovers.
        let cases = [
            (0u32, 1u64, 5u32),
            (0, u64::from(u16::MAX) - 2, 8),
            (1, 1, 1),
            (1, u64::from(u16::MAX) - 3, 10),
            (1, u64::from(u16::MAX), 4),
            (1, u64::from(u16::MAX) + 1, 4),
            (7, 2 * (u64::from(u16::MAX) + 1) - 2, 7),
            (u32::MAX, u64::from(u16::MAX) - 1, 6),
        ];
        for (station, first_tick, len) in cases {
            let span = run(station, 1, Anchor::Origin, len, first_tick);
            let mut bulk = Rhapsody::new();
            let mut single = Rhapsody::new();
            assert!(span.weave(&mut bulk));
            assert!(span.weave_singly(&mut single));
            assert_eq!(
                bulk, single,
                "station={station} first_tick={first_tick} len={len}"
            );
            assert_eq!(bulk.order(), single.order());
            for offset in 0..len {
                let d = span.dot_at(offset);
                assert_eq!(bulk.locus(d), Some(span.locus_at(offset)));
            }
        }
    }

    #[test]
    fn least_tick_saturates_instead_of_overflowing_at_u64_max() {
        let near_max = run(1, 1, Anchor::Origin, 1, u64::MAX - 2);
        assert_eq!(near_max.least_tick(dot(1, 1)), Some(u64::MAX - 2));
        assert_eq!(near_max.least_tick(dot(1, 3)), Some(u64::MAX));
        assert_eq!(near_max.least_tick(dot(1, 100)), Some(u64::MAX));
        assert_eq!(near_max.least_tick(dot(2, 1)), None);
    }

    proptest! {
        #[test]
        fn rank_at_is_strictly_monotone_and_inverts_via_tick_of(
            station in any::<u32>(),
            t1 in 1u64..=u64::MAX,
            t2 in 1u64..=u64::MAX,
            counter in 1u64..=1_000_000,
        ) {
            let d = dot(station, counter);
            let r1 = rank_at(station, t1);
            let r2 = rank_at(station, t2);
            prop_assert_eq!(tick_of(d, r1), Some(t1));
            prop_assert_eq!(tick_of(d, r2), Some(t2));
            prop_assert_eq!(r1.cmp(&r2), t1.cmp(&t2));
        }

        #[test]
        fn assignable_runs_preserve_assignability_and_loci_across_skip_and_least_tick(
            station in 0u32..8,
            first_counter in 1u64..200,
            extra_tick in 0u64..200,
            len in 1u32..32,
            anchor_kind in 0u8..3,
            anchor_station in 0u32..8,
            anchor_counter in 1u64..400,
            skip_a in 0u32..35,
            skip_b in 0u32..35,
        ) {
            let first_tick = first_counter + extra_tick;
            let anchor = match anchor_kind {
                0 => Anchor::Origin,
                1 => Anchor::After(dot(anchor_station, anchor_counter).into()),
                _ => Anchor::Before(dot(anchor_station, anchor_counter).into()),
            };
            let span = run(station, first_counter, anchor, len, first_tick);

            // Independent characterization of `is_assignable`.
            let expected_assignable = match anchor.dot() {
                None => first_tick == 1 && first_counter == 1,
                Some(a) => {
                    a.counter < first_tick
                        && first_counter <= first_tick
                        && (a.station != station || a.counter < first_counter)
                }
            };
            prop_assert_eq!(span.is_assignable(), expected_assignable);

            // `skip` composition and element identity laws.
            prop_assert_eq!(span.skip(0), Some(span));
            prop_assert_eq!(span.skip(len), None);
            let combined = skip_a.saturating_add(skip_b);
            prop_assert_eq!(span.skip(skip_a).and_then(|s| s.skip(skip_b)), span.skip(combined));

            if let Some(tail) = span.skip(skip_a) {
                if span.is_assignable() {
                    prop_assert!(tail.is_assignable());
                }
                for offset in 0..tail.len.get() {
                    prop_assert_eq!(tail.dot_at(offset), span.dot_at(skip_a + offset));
                    prop_assert_eq!(tail.locus_at(offset), span.locus_at(skip_a + offset));
                }
            }

            // `least_tick` is exact inside the run and a tight lower bound after it.
            for offset in 0..len {
                let d = span.dot_at(offset);
                prop_assert_eq!(span.least_tick(d), Some(first_tick + u64::from(offset)));
                prop_assert_eq!(tick_of(d, span.locus_at(offset).rank), Some(first_tick + u64::from(offset)));
            }
            if first_counter > 1 {
                prop_assert_eq!(span.least_tick(dot(station, first_counter - 1)), None);
            }
            prop_assert_eq!(span.least_tick(dot(station.wrapping_add(1), first_counter)), None);
            let later = dot(station, first_counter + u64::from(len) + 5);
            prop_assert_eq!(span.least_tick(later), Some(span.last_tick() + 6));
        }

        #[test]
        fn weave_matches_weave_singly_for_arbitrary_rollover_spans(
            station in prop_oneof![Just(0u32), 1u32..8, Just(u32::MAX)],
            base_tick in prop_oneof![
                1u64..16,
                (u64::from(u16::MAX) - 16)..=(u64::from(u16::MAX) + 16),
                (2 * u64::from(u16::MAX) - 8)..=(2 * u64::from(u16::MAX) + 8),
            ],
            len in 1u32..40,
        ) {
            let span = run(station, 1, Anchor::Origin, len, base_tick);
            let mut bulk = Rhapsody::new();
            let mut single = Rhapsody::new();
            prop_assert!(span.weave(&mut bulk));
            prop_assert!(span.weave_singly(&mut single));
            prop_assert_eq!(bulk, single);
        }
    }
}
