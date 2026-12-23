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

use crate::dots::Run;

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
        (dot.station() == self.first.station()).then_some(self.first_tick + ahead)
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
