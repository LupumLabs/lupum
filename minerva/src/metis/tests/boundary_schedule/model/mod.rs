//! Modeled advertisement fleet and lifecycle laws.

extern crate alloc;

mod cases;
mod declare;
mod execute;
mod message;
mod oath;
mod op;
mod receive;

use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::vec::Vec;
use core::array;

use proptest::prelude::*;

use crate::metis::VersionVector;

use message::{Message, Payload};
use op::{Op, arb_ops};

const MEMBERS: usize = 3;
const STATIONS: u32 = 3;

/// The modeled fleet: per-generation monotone floor truths, lagged
/// views, per-emitter FIFO channels that survive seals, per-receiver
/// held advertisements folded by join under the generation tag, a
/// one-generation parking lot (the lockstep skew bound), and the full
/// advertisement history the replay op draws from.
struct Fleet {
    generations: [u64; MEMBERS],
    floors: [VersionVector; MEMBERS],
    views: [[VersionVector; MEMBERS]; MEMBERS],
    emitted: [u64; MEMBERS],
    held: [[Option<(VersionVector, u64)>; MEMBERS]; MEMBERS],
    channels: [[VecDeque<Message>; MEMBERS]; MEMBERS],
    parked: [[VecDeque<Message>; MEMBERS]; MEMBERS],
    history: [Vec<Message>; MEMBERS],
    /// Per receiver and emitter, the declarations already delivered,
    /// keyed `(generation, counter)`: a redelivered declaration is a
    /// lawful duplicate under the registry's idempotency law (PRD
    /// 0025) and must absorb *before* the fence runs, or a replay
    /// arriving after a newer lawful advertisement would false-positive
    /// the order check and forfeit the base on an honest channel (the
    /// S282 third-round review finding).
    delivered: [[BTreeSet<(u64, u64)>; MEMBERS]; MEMBERS],
    /// Per receiver and emitter, the greatest emission position among
    /// the advertisements actually folded this generation: the ground
    /// truth a detection must match (an ordering violation happened
    /// exactly when an advertisement emitted *after* a declaration was
    /// absorbed before that declaration's first delivery). Reset at
    /// seal beside the held table.
    absorbed: [[Option<usize>; MEMBERS]; MEMBERS],
    /// Per receiver and emitter, each first-delivered candidate's
    /// *fast-path eligibility*, keyed `(generation, counter)`: written
    /// exactly once, at first delivery (the fence verdict), and moved
    /// only downward thereafter (a receiver crash forfeits every
    /// pre-crash candidate's fast path, because the staging snapshot
    /// and verdict are volatile by design while the duplicate
    /// recognition is durable; the R-51 checkpoint carries the
    /// lifecycle window, deliberately not the staging). A duplicate
    /// delivery can therefore never re-license the trailing base (the
    /// S282 ninth-round review finding).
    eligible: [[BTreeMap<(u64, u64), bool>; MEMBERS]; MEMBERS],
    /// Per member, the join of its own advertisements this generation:
    /// the *durable oath floor*, sender state in the R-51 minimal
    /// durable set (an advertisement is a durability claim about
    /// future declarations, the report-is-a-durability-claim face
    /// again). An oath-mode declaration refuses a cut that does not
    /// cover it, which is what keeps the oath binding across the
    /// crash-restart lifecycle where `Stability` monotonicity alone
    /// cannot (the S282 eighth-round review finding). Cleared at seal.
    advertised_floor: [VersionVector; MEMBERS],
    /// Per member, whether a same-generation declaration window is
    /// open at it (its own mint or a delivered candidate): the shipped
    /// `Epochs` refuses a new declaration while a window is open, and
    /// the model mirrors that as a skip. Cleared at the member's seal.
    window: [bool; MEMBERS],
    /// How many declaration deliveries the stamp fence rejected (the
    /// rebuild fallback's trigger count), so directed schedules can
    /// assert the defense actually fired rather than being skipped.
    detections: usize,
}

impl Fleet {
    fn new() -> Self {
        Self {
            generations: [0; MEMBERS],
            floors: array::from_fn(|_| VersionVector::new()),
            views: array::from_fn(|_| array::from_fn(|_| VersionVector::new())),
            emitted: [0; MEMBERS],
            held: array::from_fn(|_| array::from_fn(|_| None)),
            channels: array::from_fn(|_| array::from_fn(|_| VecDeque::new())),
            parked: array::from_fn(|_| array::from_fn(|_| VecDeque::new())),
            history: array::from_fn(|_| Vec::new()),
            delivered: array::from_fn(|_| array::from_fn(|_| BTreeSet::new())),
            absorbed: array::from_fn(|_| array::from_fn(|_| None)),
            eligible: array::from_fn(|_| array::from_fn(|_| BTreeMap::new())),
            advertised_floor: array::from_fn(|_| VersionVector::new()),
            window: [false; MEMBERS],
            detections: 0,
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// The oath-fenced frontier's laws (the boundary-schedule note's
    /// fourth shape, marked *tested* there), over every schedule of
    /// monotone floor growth, arbitrarily lagged views, *arbitrarily
    /// reordered delivery* (nothing grants emission order; the skewed
    /// delivery op breaks it at will), lockstep-bounded seals that
    /// rebirth the coordinate space, and delayed or replayed
    /// prior-generation advertisements: wherever the stamp fence did
    /// not fire, the generation-scoped oath meet sits at or below the
    /// cut of the delivered same-generation declaration, so an
    /// overshoot never reaches the staged fold undetected; and on
    /// emission-ordered channels the fence never fires, so the fast
    /// path is the common one. The first-order impossibility is the
    /// lag lemma's directed pin above; the cross-generation hazard is
    /// the stale-advertisement pin; these are the laws that survive
    /// both.
    #[test]
    fn prop_the_oath_meet_precedes_every_delivered_declaration(ops in arb_ops()) {
        Fleet::new().run(&ops)?;
    }
}

/// The shared lawful preface: every member mints one own-station event
/// (one allocator drives floor, stamps, and dots together, the
/// sixth-round review's coupling), every member delivers everyone
/// else's mint, and every view refreshes, leaving all floors at
/// (1, 1, 1) with every allocator at 1.
fn base_ops() -> Vec<Op> {
    let mut ops = Vec::new();
    for member in 0..MEMBERS {
        let station = u32::try_from(member).expect("members index stations");
        ops.push(Op::Grow { member, station });
    }
    for member in 0..MEMBERS {
        for of in (0..MEMBERS).filter(|&of| of != member) {
            let station = u32::try_from(of).expect("members index stations");
            ops.push(Op::Grow { member, station });
        }
    }
    for member in 0..MEMBERS {
        for of in (0..MEMBERS).filter(|&of| of != member) {
            ops.push(Op::Gossip { member, of });
        }
    }
    ops
}
