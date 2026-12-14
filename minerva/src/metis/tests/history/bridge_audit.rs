//! The bridge-premise audit carriers (S816 intake).
//!
//! The report settles the necessity direction the FPLS bridge
//! premise owed. `proofs/MinervaOrder/MinervaOrder/TwoPlaneBridge.lean`
//! owns the base-machine exchange at arbitrary size: attainable
//! endpoint pairs are exactly witness receipt endpoints beside closed
//! floors. The report's per-clause carriers live in model *variants*
//! outside that machine; this suite replays each carrier as a finite
//! transition system and explores its whole reachable set, so every
//! claim below is exhaustive for its carrier and is corroboration,
//! never proof authority, for the general model. One shipped-surface
//! pin closes the file: the `CausalIdeal` pop pace is the thinning
//! seam the bridge licenses, so a chain's realizable delivery floors
//! are exactly its prefixes.

extern crate alloc;

use crate::kairos::{Clock, TickCounter};
use crate::metis::{CausalIdeal, Event, Producer};
use alloc::collections::BTreeSet;
use alloc::vec::Vec;

/// One carrier state: both planes, monotone progress flags, and the
/// observer's exact evidence history.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Carrier<const S: usize> {
    r: [[u8; S]; S],
    /// The application-delivery plane, row per station.
    pub(super) d: [[u8; S]; S],
    flags: u32,
    evidence: Vec<u8>,
}

impl<const S: usize> Carrier<S> {
    fn start() -> Self {
        Self {
            r: [[0; S]; S],
            d: [[0; S]; S],
            flags: 0,
            evidence: Vec::new(),
        }
    }

    fn has(&self, flag: u32) -> bool {
        self.flags & (1 << flag) != 0
    }

    fn with(&self, flag: u32) -> Self {
        let mut next = self.clone();
        next.flags |= 1 << flag;
        next
    }

    fn joined_r(mut self, station: usize, testimony: [u8; S]) -> Self {
        for (slot, cited) in self.r[station].iter_mut().zip(testimony) {
            *slot = (*slot).max(cited);
        }
        self
    }

    fn set_r(mut self, station: usize, author: usize, k: u8) -> Self {
        self.r[station][author] = k;
        self
    }

    fn set_d(mut self, station: usize, author: usize, k: u8) -> Self {
        self.d[station][author] = k;
        self
    }

    fn noted(mut self, atom: u8) -> Self {
        self.evidence.push(atom);
        self
    }
}

/// Every state reachable from `init` under `succ`: the carrier state
/// spaces are finite, so this is exhaustive, not sampled.
fn explore<const S: usize>(
    init: Carrier<S>,
    succ: impl Fn(&Carrier<S>) -> Vec<Carrier<S>>,
) -> BTreeSet<Carrier<S>> {
    let mut seen = BTreeSet::new();
    let mut work = alloc::vec![init];
    while let Some(state) = work.pop() {
        if seen.insert(state.clone()) {
            work.extend(succ(&state));
        }
    }
    seen
}

/// Carrier C1-GR: reception guarded by an application breaks the
/// erasure obligation (normalized clause N1) alone. The variant lets
/// the hidden station receive the observer's second event only after
/// applying the first, so the zero floor under the full-reception
/// evidence is unattainable: the forced application rides every
/// matching endpoint.
#[test]
fn test_guarded_reception_forces_the_hidden_application() {
    const X1: u32 = 0;
    const X2: u32 = 1;
    const R1: u32 = 2;
    const A1: u32 = 3;
    const R2: u32 = 4;
    const REP: u32 = 5;
    let evidence = alloc::vec![0u8, 1, 2];
    let states = explore(Carrier::<2>::start(), |c| {
        let mut next = Vec::new();
        if !c.has(X1) {
            next.push(c.with(X1).set_r(0, 0, 1).noted(0));
        }
        if c.has(X1) && !c.has(X2) {
            next.push(c.with(X2).set_r(0, 0, 2).noted(1));
        }
        if c.has(X1) && !c.has(R1) {
            next.push(c.with(R1).joined_r(1, [1, 0]));
        }
        if c.has(R1) && !c.has(A1) {
            next.push(c.with(A1).set_d(1, 0, 1));
        }
        // The variant guard: the second receipt needs the applied first.
        if c.has(X2) && c.has(A1) && !c.has(R2) {
            next.push(c.with(R2).joined_r(1, [2, 0]));
        }
        if c.has(R2) && !c.has(REP) {
            next.push(c.with(REP).noted(2));
        }
        next
    });
    let fiber: Vec<_> = states
        .iter()
        .filter(|c| c.evidence == evidence && c.r == [[2, 0], [2, 0]])
        .collect();
    assert!(!fiber.is_empty(), "the evidence class is attained");
    assert!(
        fiber.iter().all(|c| c.d[1][0] >= 1),
        "every matching endpoint carries the forced application"
    );
}

/// Carrier C2-EG's fiber at the full-reception endpoint, and its
/// admissible subset: the eager variant admits an endpoint only with
/// no enabled pending application.
pub(super) fn eager_states() -> (Vec<Carrier<2>>, Vec<Carrier<2>>) {
    const X: u32 = 0;
    const R: u32 = 1;
    const REP: u32 = 2;
    const APP: u32 = 3;
    let evidence = alloc::vec![0u8, 1];
    let states = explore(Carrier::<2>::start(), |c| {
        let mut next = Vec::new();
        if !c.has(X) {
            next.push(c.with(X).set_r(0, 0, 1).noted(0));
        }
        if c.has(X) && !c.has(R) {
            next.push(c.with(R).joined_r(1, [1, 0]));
        }
        if c.has(R) && !c.has(REP) {
            next.push(c.with(REP).noted(1));
        }
        if c.has(R) && !c.has(APP) {
            next.push(c.with(APP).set_d(1, 0, 1));
        }
        next
    });
    let admissible = |c: &Carrier<2>| !c.has(R) || c.has(APP);
    let fiber: Vec<Carrier<2>> = states
        .iter()
        .filter(|c| c.evidence == evidence && c.r == [[1, 0], [1, 0]])
        .cloned()
        .collect();
    let accepted = fiber.iter().filter(|c| admissible(c)).cloned().collect();
    (fiber, accepted)
}

/// Carrier C2-EG: a mandatory eager endpoint rule breaks finite
/// optionality (normalized clause N2) alone. Deleting the application
/// changes no transition; it only forbids stopping, so the zero-floor
/// prefix is reachable yet inadmissible as an endpoint.
#[test]
fn test_eager_endpoints_refuse_the_pending_prefix() {
    let (fiber, admissible) = eager_states();
    assert!(
        fiber.iter().any(|c| c.d[1][0] == 0),
        "the zero-floor prefix is reachable"
    );
    assert!(
        admissible.iter().all(|c| c.d[1][0] == 1),
        "no admissible endpoint leaves the application pending"
    );
}

/// Carrier C4-R: closure without deliverability. Routing only the
/// later event raises the citation high-water over a hole, so a
/// closed floor asking for the earlier application is unattainable;
/// restoring the persistent copy (the machine's own receive door, the
/// report's transport axiom `PD`) restores it.
#[test]
fn test_routed_only_transport_blocks_the_closed_floor() {
    const X1: u32 = 0;
    const X2: u32 = 1;
    const R1: u32 = 2;
    const R2: u32 = 3;
    const A1: u32 = 4;
    const REP: u32 = 5;
    let evidence = alloc::vec![0u8, 1, 2];
    let run = |persistent: bool| {
        explore(Carrier::<2>::start(), move |c| {
            let mut next = Vec::new();
            if !c.has(X1) {
                next.push(c.with(X1).set_r(0, 0, 1).noted(0));
            }
            if c.has(X1) && !c.has(X2) {
                next.push(c.with(X2).set_r(0, 0, 2).noted(1));
            }
            if persistent && c.has(X1) && !c.has(R1) {
                next.push(c.with(R1).joined_r(1, [1, 0]));
            }
            if c.has(X2) && !c.has(R2) {
                next.push(c.with(R2).joined_r(1, [2, 0]));
            }
            if c.has(R1) && !c.has(A1) {
                next.push(c.with(A1).set_d(1, 0, 1));
            }
            if c.has(R2) && !c.has(REP) {
                next.push(c.with(REP).noted(2));
            }
            next
        })
    };
    let target =
        |c: &&Carrier<2>| c.evidence == evidence && c.r == [[2, 0], [2, 0]] && c.d[1] == [1, 0];
    assert!(
        !run(false).iter().any(|c| target(&c)),
        "without a persistent copy the closed floor is unattainable"
    );
    assert!(
        run(true).iter().any(|c| target(&c)),
        "the persistent copy restores the floor"
    );
}

/// Carrier C5-DH: a dependency hole is not an endpoint. The kernel
/// owns this at arbitrary size (`delivered_closed`, and the
/// `ClosedFloor` type); the finite control pins the same refusal.
#[test]
fn test_dependency_holes_are_not_endpoints() {
    const X: u32 = 0;
    const RX: u32 = 1;
    const Y: u32 = 2;
    const AX: u32 = 3;
    const AY: u32 = 4;
    let states = explore(Carrier::<2>::start(), |c| {
        let mut next = Vec::new();
        if !c.has(X) {
            next.push(c.with(X).set_r(0, 0, 1).noted(0));
        }
        if c.has(X) && !c.has(RX) {
            next.push(c.with(RX).joined_r(1, [1, 0]));
        }
        if c.has(RX) && !c.has(Y) {
            next.push(c.with(Y).set_r(1, 1, 1));
        }
        if c.has(RX) && !c.has(AX) {
            next.push(c.with(AX).set_d(1, 0, 1));
        }
        // Applying the citing event needs its dependency applied.
        if c.has(Y) && c.has(AX) && !c.has(AY) {
            next.push(c.with(AY).set_d(1, 1, 1));
        }
        next
    });
    assert!(
        !states.iter().any(|c| c.d[1] == [0, 1]),
        "the hole floor is unreachable"
    );
    assert!(
        states.iter().any(|c| c.d[1] == [1, 1]),
        "the closed floor is reachable"
    );
}

/// Carrier H2-SW: witness-relative normalizability is not necessary
/// for the bridge. A hidden mode gates authoring on the application
/// plane; both modes share the evidence class and the reception
/// endpoint, the good mode realizes the zero floor, and every bad-mode
/// witness carries the application no thinning can delete. Mover
/// normalization of an arbitrarily selected witness is therefore not
/// the exact premise.
#[test]
fn test_the_selected_witness_need_not_normalize() {
    const X: u32 = 0;
    const RX: u32 = 1;
    const AX: u32 = 2;
    const Y: u32 = 3;
    const RY: u32 = 4;
    let evidence = alloc::vec![0u8, 1];
    let receipt = [[1, 1], [1, 1]];
    let run = |good: bool| {
        explore(Carrier::<2>::start(), move |c| {
            let mut next = Vec::new();
            if !c.has(X) {
                next.push(c.with(X).set_r(0, 0, 1).noted(0));
            }
            if c.has(X) && !c.has(RX) {
                next.push(c.with(RX).joined_r(1, [1, 0]));
            }
            if c.has(RX) && !c.has(AX) {
                next.push(c.with(AX).set_d(1, 0, 1));
            }
            // The mode gate: bad-mode authoring reads the application
            // plane; testimony reads the receipt plane either way.
            if c.has(RX) && (good || c.has(AX)) && !c.has(Y) {
                next.push(c.with(Y).set_r(1, 1, 1));
            }
            if c.has(Y) && !c.has(RY) {
                next.push(c.with(RY).joined_r(0, [1, 1]).noted(1));
            }
            next
        })
    };
    let good_states = run(true);
    let bad_states = run(false);
    let in_fiber = |c: &&Carrier<2>| c.evidence == evidence && c.r == receipt;
    assert!(
        good_states
            .iter()
            .any(|c| in_fiber(&c) && c.d == [[0, 0], [0, 0]]),
        "the good mode realizes the zero floor"
    );
    assert!(
        bad_states.iter().any(|c| in_fiber(&c)),
        "the bad mode shares the evidence class and endpoint"
    );
    assert!(
        bad_states.iter().filter(in_fiber).all(|c| c.d[1][0] == 1),
        "every bad-mode witness carries the undeletable application"
    );
}

/// Carrier H4-INC's fiber at the full-reception endpoint: the variant
/// admits an endpoint only after the token is consumed.
pub(super) fn one_shot_states() -> Vec<Carrier<3>> {
    const A1: u32 = 0;
    const B1: u32 = 1;
    const ROA: u32 = 2;
    const ROB: u32 = 3;
    const TOKEN: u32 = 4;
    const AT_A: u32 = 5;
    const AT_B: u32 = 6;
    let evidence = alloc::vec![0u8, 1];
    let receipt = [[0, 1, 1], [0, 1, 0], [0, 0, 1]];
    let states = explore(Carrier::<3>::start(), |c| {
        let mut next = Vec::new();
        if !c.has(A1) {
            next.push(c.with(A1).set_r(1, 1, 1));
        }
        if !c.has(B1) {
            next.push(c.with(B1).set_r(2, 2, 1));
        }
        if c.has(A1) && !c.has(ROA) {
            next.push(c.with(ROA).joined_r(0, [0, 1, 0]).noted(0));
        }
        if c.has(B1) && !c.has(ROB) {
            next.push(c.with(ROB).joined_r(0, [0, 0, 1]).noted(1));
        }
        if c.has(A1) && !c.has(TOKEN) {
            next.push(c.with(TOKEN).with(AT_A).set_d(1, 1, 1));
        }
        if c.has(B1) && !c.has(TOKEN) {
            next.push(c.with(TOKEN).with(AT_B).set_d(2, 2, 1));
        }
        next
    });
    states
        .iter()
        .filter(|c| c.evidence == evidence && c.r == receipt && c.has(TOKEN))
        .cloned()
        .collect()
}

/// Carrier H4-INC: a one-shot exclusivity token yields two
/// incomparable maximal floors, so a greatest realizable subfloor
/// need not exist and the unconditional graded bridge is false.
#[test]
fn test_one_shot_exclusivity_splits_the_maximal_floors() {
    let fiber = one_shot_states();
    assert!(
        fiber.iter().any(|c| c.d[1][1] == 1 && c.d[2][2] == 0),
        "the a-side maximal floor is attained"
    );
    assert!(
        fiber.iter().any(|c| c.d[1][1] == 0 && c.d[2][2] == 1),
        "the b-side maximal floor is attained"
    );
    assert!(
        !fiber.iter().any(|c| c.d[1][1] == 1 && c.d[2][2] == 1),
        "their join is not: no greatest subfloor exists"
    );
}

/// A producer for `station` over a fresh auto-ticking counter.
fn producer(station: u32) -> Producer<Clock<TickCounter>> {
    let clock = Clock::with_default_config(TickCounter::new(), station).unwrap();
    Producer::new(clock)
}

/// The shipped seam of the bridge: `CausalIdeal` releases at the
/// caller's pace, so under one citation state a chain's realizable
/// delivery floors are exactly its prefixes. This is the thinning
/// license (no eager scheduler) and the dominated insertion (pop when
/// asked) on the shipped doors, at model size.
#[test]
fn test_pop_pace_realizes_exactly_the_prefix_floors() {
    for floor in 0u64..=3 {
        let mut author = producer(2);
        let mut chain: Vec<Event<u32>> = Vec::new();
        for _ in 0..3 {
            chain.push(author.produce(0u16, 0u32));
        }
        let mut observer = producer(1);
        observer.observe(chain.last().unwrap());
        assert_eq!(observer.knowledge().get(2), 3, "one citation state");

        let mut buffer: CausalIdeal<u32> = CausalIdeal::new();
        for event in chain {
            buffer.insert(event);
        }
        for _ in 0..floor {
            assert!(buffer.pop_ready().is_some(), "the prefix releases");
        }
        assert_eq!(buffer.delivered().get(2), floor, "the floor is exact");
    }
}
