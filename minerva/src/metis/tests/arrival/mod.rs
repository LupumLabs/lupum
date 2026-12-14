//! The recorded admission (S342, ruling R-89; PRD 0028 R1/R2/R3): the
//! machine-held arrival round, the winner's carriage, the adoption
//! assent, and the record that widens the roster.
//!
//! The suite follows the boundary's responsibilities: round admission,
//! declaration and seal carriage, snapshot restoration, lineage proof
//! validation, and canonical wire spellings. The pre-registered PRD 0028
//! falsifiers stay beside the door whose invariant they exercise.
//!
//! The argument is PRD 0028 R2 (the carrier rule) and the R-89 entry in
//! `owner-comments.adoc`.

extern crate alloc;

use alloc::collections::BTreeSet;
use alloc::vec::Vec;
use core::convert::Infallible;
use core::num::NonZeroUsize;

use crate::kairos::Kairos;
use crate::metis::{
    Admission, ArrivalRefusal, CandidateContentCommitment, Cut, Departure, Dot, DotSet,
    EpochAddress, EpochLedgerDecodeBudget, EpochLedgerSnapshot, EpochRefusal, Epochs, LineageNode,
    LineageProofEntry, LineageProofRecord, PredecessorRecordCommitment, RetainedBoundary,
    RetainedGroundClaim, RetainedGroundVerifier, RetainedMembership, SealRecord, Stability,
    VerifiedRetainedGround, VersionVector, Vouched,
};

/// Builds an identity literal. Panics on the non-dot counter zero (R-91).
#[track_caller]
fn d(station: u32, counter: u64) -> Dot {
    Dot::from_parts(station, counter).expect("test literal names the non-dot counter zero")
}

const ROSTER: [u32; 2] = [1, 2];
/// The station every basic pin admits.
const JOINER: u32 = 3;

fn horizon() -> NonZeroUsize {
    NonZeroUsize::new(4).expect("positive")
}

struct AcceptGround;

impl RetainedGroundVerifier for AcceptGround {
    type Error = Infallible;

    fn verify(&self, _: &RetainedGroundClaim) -> Result<(), Self::Error> {
        Ok(())
    }
}

fn verified_ground(
    roster: impl IntoIterator<Item = u32>,
    family: impl IntoIterator<Item = u32>,
    proof: LineageProofRecord,
) -> VerifiedRetainedGround {
    let roster: BTreeSet<u32> = roster.into_iter().collect();
    let family: BTreeSet<u32> = family.into_iter().collect();
    let oldest = proof.entries()[0].seal().declaration();
    let boundary = if oldest.generation() == 1 {
        RetainedBoundary::origin(LineageNode::new([0u8; 32]))
    } else {
        RetainedBoundary::predecessor(
            EpochAddress::try_from_parts(
                oldest.generation() - 1,
                (
                    oldest.declaration().station(),
                    oldest.declaration().counter(),
                ),
            )
            .expect("fixture predecessor is a valid address"),
            LineageNode::new([0u8; 32]),
        )
    };
    let departures: Vec<_> = roster
        .difference(&family)
        .copied()
        .map(|station| (station, 0))
        .collect();
    let membership = RetainedMembership::try_new(roster, family, departures)
        .expect("fixture membership is structurally valid");
    RetainedGroundClaim::try_new(membership, boundary, proof)
        .expect("fixture ground is structurally valid")
        .verify(&AcceptGround)
        .expect("test verifier accepts")
}

fn cut(entries: &[(u32, u64)]) -> Cut {
    let mut vector = VersionVector::new();
    for &(station, counter) in entries {
        vector.observe(station, counter);
    }
    Cut::from_witnessed(vector)
}

/// A tracker over `roster` with every member reporting `reported`.
fn tracker(roster: &[u32], reported: &Cut) -> Stability {
    let mut stability = Stability::new(roster.iter().copied());
    for &station in roster {
        stability
            .report_cut(crate::metis::Vouched::trust(station, reported))
            .expect("on roster");
    }
    stability
}

/// Drives every machine in `fleet` through one identical first seal:
/// station 1 declares, every roster member confirms and adopts, and each
/// machine retires the window. Returns the sealed address.
fn seal_first(fleet: &mut [Epochs], roster: &[u32]) -> EpochAddress {
    let reported = cut(&roster.iter().map(|&s| (s, 4)).collect::<Vec<_>>());
    let stability = tracker(roster, &reported);
    let declaration = fleet[0]
        .declare(
            d(1, 5),
            Kairos::new(5, 0, 1, 0u16),
            &stability,
            &Cut::bottom(),
        )
        .expect("the watermark licenses the declaration");
    let winner = declaration.address();
    for machine in &mut fleet[1..] {
        machine
            .deliver(declaration.clone(), &stability, &Cut::bottom())
            .expect("the declaration enters the window");
    }
    let delivered = cut(&roster.iter().map(|&s| (s, 5)).collect::<Vec<_>>());
    let risen = tracker(roster, &delivered);
    for machine in fleet.iter_mut() {
        for &station in roster {
            machine
                .confirm(winner, &Vouched::trust(station, delivered.clone()))
                .expect("a confirmation folds");
        }
    }
    for (index, machine) in fleet.iter_mut().enumerate() {
        let own = roster[index];
        let _ = machine
            .adopt(own, 5, &risen)
            .expect("the confirmation round is complete under the watermark");
        for &station in roster {
            if station != own {
                machine
                    .adopt_report(winner, &Vouched::trust(station, 5))
                    .expect("a peer adoption folds");
            }
        }
        assert!(
            machine.try_seal(&risen).is_some(),
            "the adoption round is complete under the watermark"
        );
    }
    winner
}

/// A two-machine fleet (stations 1 and 2) one seal deep, with the tracker
/// both machines share.
fn founded() -> (Vec<Epochs>, EpochAddress, Stability) {
    let mut fleet = alloc::vec![
        Epochs::new(ROSTER, horizon()),
        Epochs::new(ROSTER, horizon()),
    ];
    let base = seal_first(&mut fleet, &ROSTER);
    let stability = tracker(&ROSTER, &cut(&[(1, 5), (2, 5)]));
    (fleet, base, stability)
}

/// The boundary admitting [`JOINER`] at `base`.
fn boundary(base: EpochAddress) -> Admission {
    Admission::new(base, [JOINER]).expect("one joiner")
}

/// The caller-minted record commitment every basic pin endorses under
/// (PRD 0028 R7): opaque bytes, like the lineage node.
const COMMIT: PredecessorRecordCommitment = PredecessorRecordCommitment::new([7u8; 32]);

mod carriage;
mod proof;
mod round;
mod snapshot;
mod wire;
