//! Benchmark-specific Rhapsody topology and synchronization probes.

use minerva::kairos::{Clock, TickCounter};
use minerva::metis::{
    Anchor, Cut, DotSet, Dotted, Locus, Metatheses, Metathesis, RawDot, Rhapsody,
};

use super::{d, typed_state, woven_state};

/// A prebuilt rhapsody whose `k` elements all share the origin anchor.
///
/// Ranks ascend, so each later weave lands at the front of one contested child
/// bucket and exercises the maintained index's worst-case `O(b)` insertion.
#[must_use]
pub fn contested_bucket(station: u32, k: usize) -> Rhapsody {
    let clock = Clock::with_default_config(TickCounter::new(), station).unwrap();
    let mut rhapsody = Rhapsody::new();
    for index in 1..=(k as u64) {
        let rank = clock.now(0u16);
        assert!(
            rhapsody.weave(
                d(station, index),
                Locus {
                    anchor: Anchor::Origin,
                    rank,
                },
            ),
            "fixture: every contested sibling is fresh"
        );
    }
    rhapsody
}

/// A forward-typed document plus movement records for every 64th element.
///
/// The fixture models `n / 64` surviving testimonies over `n` births; the
/// benchmark times `Rhapsody::recension` alone.
#[must_use]
pub fn recension_fixture(n: usize) -> (Dotted<Rhapsody>, Metatheses) {
    let state = woven_state(1, n);
    let clock = Clock::with_default_config(TickCounter::new(), 9).unwrap();
    let mut moves = Metatheses::new();
    let first = RawDot::new(1, 1);
    for (index, moved) in (1..=(n as u64)).step_by(64).enumerate().skip(1) {
        let dot = d(9, index as u64);
        assert!(moves.insert(
            dot,
            Metathesis {
                target: RawDot::new(1, moved),
                to: Locus {
                    anchor: Anchor::Before(first),
                    rank: clock.now(0u16),
                },
            },
        ));
    }
    (state, moves)
}

/// An `n`-element state beside one-behind and caught-up peer contexts.
#[must_use]
pub fn owed_fixture(n: usize) -> (Dotted<Rhapsody>, DotSet, DotSet) {
    let state = woven_state(1, n);
    let mut one_behind = DotSet::new();
    for dot in 1..(n as u64) {
        let _ = one_behind.insert(d(1, dot));
    }
    let caught_up = state.context().clone();
    (state, one_behind, caught_up)
}

/// An `n`-element state with a peer context and its witnessed floor.
///
/// The peer has seen the first half as a gap-free prefix, so both delta reads
/// have genuine novelty to carry.
#[must_use]
pub fn delta_fixture(n: usize) -> (Dotted<Rhapsody>, DotSet, Cut) {
    let state = typed_state(1, n);
    let mut peer_context = DotSet::new();
    let half = (n / 2) as u64;
    for dot in 1..=half {
        let _ = peer_context.insert(d(1, dot));
    }
    let peer_cut = Cut::floor_of(&peer_context);
    (state, peer_context, peer_cut)
}
