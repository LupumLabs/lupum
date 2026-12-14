//! Deterministic peer synchronization workloads.

use alloc::vec::Vec;

use minerva::metis::{Dotted, Rhapsody};

use super::{Typist, woven_state};

/// A run of 192 consecutive one-keystroke remote deltas against an
/// `n`-element document.
///
/// The fold crosses three 64-dot occupancy page boundaries, exposing
/// cumulative receive-path rebuilding costs.
#[must_use]
pub fn absorb_run_fixture(n: usize) -> (Dotted<Rhapsody>, Vec<Dotted<Rhapsody>>) {
    let state = woven_state(1, n);
    let mut peer = Typist::adopt_state(2, state.clone());
    let mut tail = peer.order().last().copied();
    let mut deltas = Vec::with_capacity(192);
    for _ in 0..192 {
        let (dot, delta) = peer.insert_visual_delta(tail);
        tail = Some(dot);
        deltas.push(delta);
    }
    (state, deltas)
}

/// A local document and the honest one-keystroke delta from a remote peer.
#[must_use]
pub fn absorb_fixture(n: usize) -> (Dotted<Rhapsody>, Dotted<Rhapsody>) {
    let state = woven_state(1, n);
    let mut peer = Typist::adopt_state(2, state.clone());
    let tail = peer.order().last().copied();
    let (_, delta) = peer.insert_visual_delta(tail);
    (state, delta)
}

/// Two replicas with concurrent arcs rooted at one shared prefix.
#[must_use]
pub fn divergent_replicas(n: usize) -> (Dotted<Rhapsody>, Dotted<Rhapsody>) {
    let mut base = Typist::new(1);
    let mut caret = None;
    for _ in 0..8 {
        caret = Some(base.insert_visual(caret));
    }
    let shared = base.state().clone();
    (concurrent_arc(2, &shared, n), concurrent_arc(3, &shared, n))
}

fn concurrent_arc(station: u32, shared: &Dotted<Rhapsody>, n: usize) -> Dotted<Rhapsody> {
    let mut typist = Typist::new(station);
    let mut caret = typist.absorb_shared(shared);
    for _ in 0..n {
        caret = Some(typist.insert_visual(caret));
    }
    typist.state().clone()
}

/// A pasted state and the witnessed delta needed by a peer holding `base`.
///
/// The recording witness proves possession of retained order tombstones and
/// keeps the returned store fragment bounded by the pasted run.
#[must_use]
pub fn paste_fixture(
    base: &Dotted<Rhapsody>,
    station: u32,
    len: usize,
) -> (Dotted<Rhapsody>, Dotted<Rhapsody>) {
    let mut typist = Typist::adopt_state(station, base.clone());
    let _ = typist.paste_at_tail(len);
    let state = typist.state().clone();
    let delta = state.delta_for_witnessed(base.context(), base.store().woven());
    assert_eq!(
        delta.store().skeleton_len(),
        len,
        "fixture: the witnessed paste store carries only the pasted run"
    );
    (state, delta)
}
