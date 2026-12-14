//! The bootstrap admission door (S292): a verified lineage proof becomes
//! a joiner's recognizer horizon.
//!
//! The one law is agreement: a machine bootstrapped from a proof exported
//! by a sealed machine *equals* that machine, so every recognizer verdict,
//! duplicate absorption, and future lifecycle round is inherited rather
//! than re-pinned. Beside it, the refusal suite drives each typed
//! [`EpochBootstrapError`] through hand-built seal frames: every refusal
//! is a state no honest export can carry, constructible only by a hostile
//! or corrupted frame, and each is pinned with its evidence.

extern crate alloc;

use alloc::vec;
use alloc::vec::Vec;
use core::convert::Infallible;
use core::num::NonZeroUsize;

use crate::kairos::Kairos;
use crate::metis::{
    Cut, Dot, DotSet, EpochAddress, EpochBootstrapError, EpochRefusal, Epochs, LineageNode,
    LineageProofEntry, LineageProofRecord, RetainedBoundary, RetainedGroundClaim,
    RetainedGroundVerifier, RetainedMembership, SealRecord, SealedEpoch, Stability,
    VerifiedRetainedGround, VersionVector, Vouched,
};

use super::wire::lifecycle::displaced_window;
use crate::metis::dot::RawDot;

/// Builds an identity literal. Panics on the non-dot counter zero (R-91).
#[track_caller]
fn d(station: u32, counter: u64) -> Dot {
    Dot::from_parts(station, counter).expect("test literal names the non-dot counter zero")
}

/// One epoch address from raw parts, unwrapped: the fixture spelling.
fn address(generation: u64, dot: (u32, u64)) -> EpochAddress {
    EpochAddress::try_from_parts(generation, dot).unwrap()
}

/// A witnessed cut over `entries`.
fn cut(entries: &[(u32, u64)]) -> Cut {
    let mut vector = VersionVector::new();
    for &(station, counter) in entries {
        vector.observe(station, counter);
    }
    Cut::from_witnessed(vector)
}

/// A proof over `seals` with opaque boundary-node values.
fn proof(seals: Vec<SealRecord>) -> LineageProofRecord {
    proof_with_node(seals, LineageNode::new([0u8; 32]))
}

fn proof_with_node(seals: Vec<SealRecord>, node: LineageNode) -> LineageProofRecord {
    LineageProofRecord::try_new(
        seals
            .into_iter()
            .map(|seal| LineageProofEntry::new(seal, node))
            .collect(),
    )
    .unwrap()
}

struct AcceptGround;

impl RetainedGroundVerifier for AcceptGround {
    type Error = Infallible;

    fn verify(&self, _: &RetainedGroundClaim) -> Result<(), Self::Error> {
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum GroundSpliceRefusal {
    WrongLineage,
    StaleGround,
    WrongPredecessor,
}

struct PinnedGround {
    expected: RetainedGroundClaim,
}

impl RetainedGroundVerifier for PinnedGround {
    type Error = GroundSpliceRefusal;

    fn verify(&self, claim: &RetainedGroundClaim) -> Result<(), Self::Error> {
        if claim.boundary().record() != self.expected.boundary().record() {
            return Err(GroundSpliceRefusal::WrongPredecessor);
        }
        if claim.boundary().node() != self.expected.boundary().node() {
            return Err(GroundSpliceRefusal::WrongLineage);
        }
        if !claim.roster().eq(self.expected.roster())
            || !claim.family().eq(self.expected.family())
            || !claim.departures().eq(self.expected.departures())
        {
            return Err(GroundSpliceRefusal::StaleGround);
        }

        let offered = claim.proof().entries();
        let expected = self.expected.proof().entries();
        if offered.len() != expected.len()
            || offered
                .iter()
                .zip(expected)
                .any(|(offered, expected)| offered.seal() != expected.seal())
        {
            return Err(GroundSpliceRefusal::StaleGround);
        }
        if offered
            .iter()
            .zip(expected)
            .any(|(offered, expected)| offered.node() != expected.node())
        {
            return Err(GroundSpliceRefusal::WrongLineage);
        }
        Ok(())
    }
}

fn verified_ground(
    roster: &[u32],
    family: &[u32],
    proof: LineageProofRecord,
) -> VerifiedRetainedGround {
    verified_ground_with_membership(retained_membership(roster, family), proof)
}

fn verified_ground_with_membership(
    membership: RetainedMembership,
    proof: LineageProofRecord,
) -> VerifiedRetainedGround {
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
            .expect("oldest is above generation one"),
            LineageNode::new([0u8; 32]),
        )
    };
    RetainedGroundClaim::try_new(membership, boundary, proof)
        .expect("fixture ground is structurally valid")
        .verify(&AcceptGround)
        .expect("test verifier accepts")
}

fn retained_membership(roster: &[u32], family: &[u32]) -> RetainedMembership {
    RetainedMembership::try_new(
        roster.iter().copied(),
        family.iter().copied(),
        roster
            .iter()
            .copied()
            .filter(|station| !family.contains(station))
            .map(|station| (station, 0)),
    )
    .expect("fixture membership is structurally valid")
}

fn bootstrap(
    roster: &[u32],
    family: &[u32],
    horizon: NonZeroUsize,
    proof: LineageProofRecord,
) -> Result<Epochs, EpochBootstrapError> {
    Epochs::bootstrap(&verified_ground(roster, family, proof), horizon)
}

fn bootstrap_recorded(
    membership: RetainedMembership,
    horizon: NonZeroUsize,
    proof: LineageProofRecord,
) -> Result<Epochs, EpochBootstrapError> {
    let proof = proof
        .migrate_legacy_recorded(&membership)
        .expect("recorded fixture explicitly upgrades legacy seal semantics");
    Epochs::bootstrap_recorded(&verified_ground_with_membership(membership, proof), horizon)
}

/// Hand-builds one canonical `SEAL_WIRE_V1` frame and decodes it: the
/// only door to a [`SealRecord`] whose retained sets the machine would
/// never produce, which is exactly what the bootstrap refusal suite
/// needs (the decode layer is structural by design; the door owns the
/// semantics).
fn seal_record(
    winner: (u64, (u32, u64)),
    candidates: &[(u64, (u32, u64))],
    ledger: &[(u32, u64)],
    join: &[(u32, u64)],
) -> SealRecord {
    let mut frame = vec![0x01];
    frame.extend_from_slice(&winner.0.to_be_bytes());
    frame.extend_from_slice(&winner.1.0.to_be_bytes());
    frame.extend_from_slice(&winner.1.1.to_be_bytes());
    frame.extend_from_slice(&u32::try_from(candidates.len()).unwrap().to_be_bytes());
    for &(generation, dot) in candidates {
        frame.extend_from_slice(&generation.to_be_bytes());
        frame.extend_from_slice(&dot.0.to_be_bytes());
        frame.extend_from_slice(&dot.1.to_be_bytes());
    }
    frame.extend_from_slice(&u32::try_from(ledger.len()).unwrap().to_be_bytes());
    for &(station, counter) in ledger {
        frame.extend_from_slice(&station.to_be_bytes());
        frame.extend_from_slice(&counter.to_be_bytes());
    }
    frame.extend_from_slice(
        DotSet::from_witnessed(&cut(join))
            .encode_v1()
            .expect("the bounded fixture cut is v1-encodable")
            .as_bytes(),
    );
    SealRecord::from_bytes(&frame).expect("the fixture frame is structurally canonical")
}

/// Rebrands a structural v1 fixture with the recorded no-act sibling.
fn recorded_seal_record(
    winner: (u64, (u32, u64)),
    candidates: &[(u64, (u32, u64))],
    ledger: &[(u32, u64)],
    join: &[(u32, u64)],
) -> SealRecord {
    let mut frame = seal_record(winner, candidates, ledger, join)
        .to_bytes()
        .expect("the fixture seal is encodable");
    frame[0] = 0x04;
    SealRecord::from_bytes(&frame).expect("the recorded fixture is structurally canonical")
}

/// Re-mints a declaration through the licensed door: a tracker whose
/// watermark is exactly `at`, a fresh dot above it (the lifecycle wire
/// suite's twin helper).
fn declaration(
    roster: &[u32],
    dot: Dot,
    tick: u64,
    at: &[(u32, u64)],
) -> crate::metis::Declaration {
    let witnessed = cut(at);
    let mut stability = Stability::new(roster.iter().copied());
    for &station in roster {
        stability
            .report_cut(crate::metis::Vouched::trust(station, &witnessed))
            .unwrap();
    }
    let mut epochs = Epochs::new(roster.iter().copied(), NonZeroUsize::new(1).unwrap());
    epochs
        .declare(
            dot,
            Kairos::new(tick, 0u16, 1, 0u16),
            &stability,
            &Cut::bottom(),
        )
        .expect("the fixture dot is fresh above the fixture cut")
}

/// The agreement law: bootstrapping from a sealed machine's exported
/// proof reconstructs that machine exactly, displaced-ledger distinction
/// included, so recognizer behavior is inherited wholesale.
#[test]
fn test_bootstrap_equals_the_exporting_machine() {
    let (exporter, sealed) = displaced_window();
    let lineage = proof(vec![SealRecord::from_sealed(&sealed)]);
    let joiner = bootstrap(&[1, 2], &[1, 2], NonZeroUsize::new(2).unwrap(), lineage).unwrap();
    assert_eq!(joiner, exporter);
}

/// The duplicate contract answers identically on the joiner: covered
/// old-addressed dots absorb, uncovered ones refuse with evidence,
/// off-lineage addresses refuse as beyond the horizon, and post-seal
/// replays of the round's own records absorb as no-ops.
#[test]
fn test_bootstrap_recognizer_holds_the_duplicate_contract() {
    let (_, sealed) = displaced_window();
    let epoch = sealed.declaration();
    let lineage = proof(vec![SealRecord::from_sealed(&sealed)]);
    let mut joiner = bootstrap(&[1, 2], &[1, 2], NonZeroUsize::new(2).unwrap(), lineage).unwrap();

    // Covered by the sealed join {1: 3, 2: 3}: the duplicate verdict.
    assert_eq!(joiner.recognize(epoch, d(1, 3)), Ok(()));
    // Above it: the typed violation.
    assert_eq!(
        joiner.recognize(epoch, d(2, 4)),
        Err(EpochRefusal::AddressMiss {
            epoch,
            dot: RawDot::new(2, 4)
        })
    );
    // An address never sealed: the machine refuses to guess.
    let foreign = address(1, (1, 3));
    assert_eq!(
        joiner.recognize(foreign, d(1, 1)),
        Err(EpochRefusal::BeyondHorizon { epoch: foreign })
    );

    // Replays of the sealed round's own records absorb as no-ops: the
    // winning declaration re-minted verbatim, then both report kinds.
    let replay = declaration(&[1, 2], d(2, 3), 7, &[(1, 2), (2, 2)]);
    let stability = Stability::new([1, 2]);
    assert_eq!(joiner.deliver(replay, &stability, &Cut::bottom()), Ok(()));
    assert_eq!(
        joiner.confirm(epoch, &Vouched::trust(1, cut(&[(1, 3), (2, 3)]))),
        Ok(())
    );
    assert_eq!(joiner.adopt_report(epoch, &Vouched::trust(2, 3)), Ok(()));
}

/// A joiner is a full lifecycle participant: it declares, confirms,
/// adopts, and seals the next generation, and a second bootstrap from
/// the grown proof equals the grown machine (the agreement law composes
/// across generations).
#[test]
fn test_bootstrap_continues_the_lifecycle() {
    let (_, sealed) = displaced_window();
    let lineage = proof(vec![SealRecord::from_sealed(&sealed)]);
    let mut joiner = bootstrap(&[1, 2], &[1, 2], NonZeroUsize::new(2).unwrap(), lineage).unwrap();

    // Drive generation 2 to its seal through the ordinary rounds.
    let mut stability = Stability::new([1, 2]);
    let at = cut(&[(1, 3), (2, 3)]);
    for station in [1, 2] {
        stability
            .report_cut(crate::metis::Vouched::trust(station, &at))
            .unwrap();
    }
    let next = joiner
        .declare(
            d(1, 9),
            Kairos::new(11, 0u16, 1, 0u16),
            &stability,
            &Cut::bottom(),
        )
        .expect("the joiner's watermark licenses the next declaration");
    assert_eq!(next.address().generation(), 2);
    let delivered = cut(&[(1, 9), (2, 3)]);
    let mut progressed = Stability::new([1, 2]);
    for station in [1, 2] {
        progressed
            .report_cut(crate::metis::Vouched::trust(station, &delivered))
            .unwrap();
        joiner
            .confirm(next.address(), &Vouched::trust(station, delivered.clone()))
            .unwrap();
    }
    let _ = joiner.adopt(1, 9, &progressed).expect("confirmed");
    joiner
        .adopt_report(next.address(), &Vouched::trust(2, 3))
        .unwrap();
    let second = joiner.try_seal(&progressed).expect("seals").clone();
    assert_eq!(second.declaration().generation(), 2);

    // Export both generations; the fresh joiner equals the grown one.
    let grown = proof(vec![
        SealRecord::from_sealed(&sealed),
        SealRecord::from_sealed(&second),
    ]);
    let second_joiner = bootstrap(&[1, 2], &[1, 2], NonZeroUsize::new(2).unwrap(), grown).unwrap();
    assert_eq!(second_joiner, joiner);
}

/// The two restore doors compose: a bootstrapped machine's own local
/// checkpoint rehydrates to the same machine.
#[test]
fn test_bootstrap_then_snapshot_round_trips() {
    let (_, sealed) = displaced_window();
    let lineage = proof(vec![SealRecord::from_sealed(&sealed)]);
    let joiner = bootstrap(&[1, 2], &[1, 2], NonZeroUsize::new(2).unwrap(), lineage).unwrap();
    let restored =
        Epochs::rehydrate_crash_only(&joiner.snapshot(), [1, 2], NonZeroUsize::new(2).unwrap())
            .unwrap();
    assert_eq!(restored, joiner);
}

/// A proof may start mid-history (the exporter's horizon already evicted
/// older generations): the joiner opens at the newest seal's successor
/// and refuses evicted generations as beyond the horizon.
#[test]
fn test_bootstrap_admits_a_truncated_suffix() {
    let five = seal_record((5, (1, 4)), &[(5, (1, 4))], &[(1, 4)], &[(1, 4), (2, 2)]);
    let six = seal_record((6, (2, 5)), &[(6, (2, 5))], &[(2, 5)], &[(1, 4), (2, 5)]);
    let lineage = proof(vec![five, six]);
    let joiner = bootstrap(&[1, 2], &[1, 2], NonZeroUsize::new(3).unwrap(), lineage).unwrap();
    assert_eq!(joiner.sealed().count(), 2);
    assert_eq!(joiner.recognize(address(6, (2, 5)), d(1, 4)), Ok(()));
    let evicted = address(4, (1, 1));
    assert_eq!(
        joiner.recognize(evicted, d(1, 1)),
        Err(EpochRefusal::BeyondHorizon { epoch: evicted })
    );
}

#[test]
fn retained_ground_verifier_refuses_a_foreign_lineage() {
    let seal = seal_record((1, (1, 1)), &[(1, (1, 1))], &[(1, 1)], &[(1, 1)]);
    let expected = RetainedGroundClaim::try_new(
        retained_membership(&[1], &[1]),
        RetainedBoundary::origin(LineageNode::new([3; 32])),
        proof_with_node(vec![seal.clone()], LineageNode::new([5; 32])),
    )
    .unwrap();
    let verifier = PinnedGround { expected };
    let offered = RetainedGroundClaim::try_new(
        retained_membership(&[1], &[1]),
        RetainedBoundary::origin(LineageNode::new([4; 32])),
        proof_with_node(vec![seal], LineageNode::new([5; 32])),
    )
    .unwrap();

    assert_eq!(
        offered.verify(&verifier).unwrap_err(),
        GroundSpliceRefusal::WrongLineage
    );
}

#[test]
fn retained_ground_verifier_refuses_stale_membership() {
    let seal = seal_record((5, (1, 1)), &[(5, (1, 1))], &[(1, 1)], &[(1, 1), (2, 1)]);
    let boundary = RetainedBoundary::predecessor(address(4, (1, 1)), LineageNode::new([3; 32]));
    let retained = proof_with_node(vec![seal], LineageNode::new([5; 32]));
    let expected = RetainedGroundClaim::try_new(
        retained_membership(&[1, 2, 3], &[1, 2]),
        boundary,
        retained.clone(),
    )
    .unwrap();
    let verifier = PinnedGround { expected };
    let offered = RetainedGroundClaim::try_new(
        retained_membership(&[1, 2, 3], &[1, 2, 3]),
        boundary,
        retained,
    )
    .unwrap();

    assert_eq!(
        offered.verify(&verifier).unwrap_err(),
        GroundSpliceRefusal::StaleGround
    );
}

#[test]
fn retained_ground_verifier_refuses_the_wrong_predecessor() {
    let seal = seal_record((5, (1, 1)), &[(5, (1, 1))], &[(1, 1)], &[(1, 1)]);
    let retained = proof_with_node(vec![seal], LineageNode::new([5; 32]));
    let expected = RetainedGroundClaim::try_new(
        retained_membership(&[1], &[1]),
        RetainedBoundary::predecessor(address(4, (1, 1)), LineageNode::new([3; 32])),
        retained.clone(),
    )
    .unwrap();
    let verifier = PinnedGround { expected };
    let offered = RetainedGroundClaim::try_new(
        retained_membership(&[1], &[1]),
        RetainedBoundary::predecessor(address(4, (2, 7)), LineageNode::new([3; 32])),
        retained,
    )
    .unwrap();

    assert_eq!(
        offered.verify(&verifier).unwrap_err(),
        GroundSpliceRefusal::WrongPredecessor
    );
}

#[test]
fn bootstrap_requires_recorded_profile_for_departed_seats() {
    let first = seal_record((1, (1, 1)), &[(1, (1, 1))], &[(1, 1)], &[(1, 1), (2, 1)]);
    let retained = proof_with_node(vec![first], LineageNode::new([5; 32]));
    let boundary = RetainedBoundary::origin(LineageNode::new([3; 32]));
    let claim = RetainedGroundClaim::try_new(
        retained_membership(&[1, 2, 3], &[1, 2]),
        boundary,
        retained.clone(),
    )
    .unwrap();
    let authority = PinnedGround {
        expected: claim.clone(),
    };
    let ground = claim.verify(&authority).unwrap();

    let stale = RetainedGroundClaim::try_new(
        retained_membership(&[1, 2, 3], &[1, 2, 3]),
        boundary,
        retained.clone(),
    )
    .unwrap();
    assert_eq!(
        stale.verify(&authority).unwrap_err(),
        GroundSpliceRefusal::StaleGround
    );

    let horizon = NonZeroUsize::new(3).unwrap();
    assert_eq!(
        Epochs::bootstrap(&ground, horizon),
        Err(EpochBootstrapError::RecordedProfileRequired)
    );
    assert!(matches!(
        Epochs::bootstrap_recorded(&ground, horizon),
        Err(EpochBootstrapError::SealProfileMismatch { .. })
    ));
    let membership = retained_membership(&[1, 2, 3], &[1, 2]);
    let recorded = retained
        .migrate_legacy_recorded(&membership)
        .expect("authenticated ground upgrades the legacy seal semantics");
    let recorded_claim = RetainedGroundClaim::try_new(membership, boundary, recorded).unwrap();
    let recorded_ground = recorded_claim.verify(&AcceptGround).unwrap();
    let epochs = Epochs::bootstrap_recorded(&recorded_ground, horizon).unwrap();
    assert!(epochs.roster().eq([1, 2, 3]));
    assert!(epochs.family().eq([1, 2]));

    let snapshot = epochs.snapshot();
    let encoded = snapshot.to_bytes().unwrap();
    assert_eq!(&encoded[..2], [0x05, 0x01]);
    let restored = Epochs::rehydrate_recorded(&snapshot, [1, 2, 3], horizon, |_| {
        crate::metis::CandidateContentCommitment::new([0; 32])
    })
    .unwrap();
    assert_eq!(restored, epochs);
    assert!(restored.roster().eq([1, 2, 3]));
    assert!(restored.family().eq([1, 2]));
}

/// The empty proof refuses: fresh join already has its door, and a
/// second, weaker spelling of the same claim is exactly what the kind-9
/// boundary refuses on the other side of the seam.
#[test]
fn test_bootstrap_refuses_the_empty_proof() {
    let empty = LineageProofRecord::try_new(Vec::new()).unwrap();
    assert_eq!(
        RetainedGroundClaim::try_new(
            retained_membership(&[1, 2], &[1, 2]),
            RetainedBoundary::origin(LineageNode::new([0u8; 32])),
            empty,
        ),
        Err(crate::metis::RetainedGroundError::EmptyProof)
    );
}

#[test]
fn retained_ground_construction_refuses_invalid_membership_and_boundaries() {
    let one = proof(vec![seal_record(
        (1, (1, 1)),
        &[(1, (1, 1))],
        &[(1, 1)],
        &[(1, 1)],
    )]);
    let node = LineageNode::new([0u8; 32]);
    assert_eq!(
        RetainedMembership::try_new([1], [], []).map(|membership| {
            RetainedGroundClaim::try_new(membership, RetainedBoundary::origin(node), one.clone())
        }),
        Err(crate::metis::RetainedGroundError::EmptyFamily)
    );
    assert_eq!(
        RetainedGroundClaim::try_new(
            RetainedMembership::try_new([], [], []).unwrap(),
            RetainedBoundary::origin(node),
            one.clone(),
        ),
        Err(crate::metis::RetainedGroundError::EmptyFamily)
    );
    assert_eq!(
        RetainedMembership::try_new([1], [2], []).map(|membership| {
            RetainedGroundClaim::try_new(membership, RetainedBoundary::origin(node), one.clone())
        }),
        Err(crate::metis::RetainedGroundError::FamilyOutsideRoster { station: 2 })
    );
    assert_eq!(
        RetainedMembership::try_new([1, 2], [1], [(2, 0), (2, 1)]),
        Err(crate::metis::RetainedGroundError::DuplicateDeparture { station: 2 })
    );
    assert_eq!(
        RetainedMembership::try_new([1, 2], [1], [(1, 0), (2, 0)]),
        Err(crate::metis::RetainedGroundError::UnexpectedDeparture { station: 1 })
    );
    assert_eq!(
        RetainedMembership::try_new([1, 2], [1], []),
        Err(crate::metis::RetainedGroundError::MissingDeparture { station: 2 })
    );
    assert_eq!(
        RetainedGroundClaim::try_new(
            retained_membership(&[1], &[1]),
            RetainedBoundary::predecessor(address(1, (1, 1)), node),
            one,
        ),
        Err(crate::metis::RetainedGroundError::PredecessorBeforeGenerationOne)
    );

    let five = proof(vec![seal_record(
        (5, (1, 5)),
        &[(5, (1, 5))],
        &[(1, 5)],
        &[(1, 5)],
    )]);
    assert_eq!(
        RetainedGroundClaim::try_new(
            retained_membership(&[1], &[1]),
            RetainedBoundary::origin(node),
            five.clone(),
        ),
        Err(crate::metis::RetainedGroundError::MissingPredecessor { oldest: 5 })
    );
    assert_eq!(
        RetainedGroundClaim::try_new(
            retained_membership(&[1], &[1]),
            RetainedBoundary::predecessor(address(3, (1, 3)), node),
            five,
        ),
        Err(crate::metis::RetainedGroundError::NonAdjacentPredecessor {
            oldest: 5,
            predecessor: 3,
        })
    );
}

/// A proof past the declared horizon refuses loudly; trimming to the
/// newest suffix is the caller's visible act.
#[test]
fn test_bootstrap_refuses_past_the_horizon() {
    let one = seal_record((1, (1, 1)), &[(1, (1, 1))], &[(1, 1)], &[(1, 1)]);
    let two = seal_record((2, (1, 2)), &[(2, (1, 2))], &[(1, 2)], &[(1, 2)]);
    let lineage = proof(vec![one, two]);
    assert_eq!(
        bootstrap(&[1], &[1], NonZeroUsize::new(1).unwrap(), lineage),
        Err(EpochBootstrapError::HorizonExceeded {
            generations: 2,
            horizon: 1
        })
    );
}

/// A proof at or directly below the generation ceiling refuses: at
/// `u64::MAX` no successor exists, and at `u64::MAX - 1` the next
/// window would open at the ceiling itself, which `try_seal` refuses
/// terminally, so admitting the proof would hand the joiner a wedge
/// (the review-round finding).
#[test]
fn test_bootstrap_refuses_the_generation_ceiling() {
    for newest in [u64::MAX, u64::MAX - 1] {
        let ceiling = seal_record((newest, (1, 1)), &[(newest, (1, 1))], &[(1, 1)], &[(1, 1)]);
        let lineage = proof(vec![ceiling]);
        assert_eq!(
            bootstrap(&[1], &[1], NonZeroUsize::new(1).unwrap(), lineage),
            Err(EpochBootstrapError::CeilingGeneration),
            "newest generation {newest} must refuse"
        );
    }
}

/// The lifecycle near the ceiling: a proof ending at `u64::MAX - 2`
/// admits, its next window (at `u64::MAX - 1`) seals normally, and the
/// window after that (at the ceiling itself) completes every round yet
/// never seals: `try_seal`'s terminal refusal fires before any
/// mutation, so lineage and the open window are untouched rather than
/// aliased (the review-round finding's continuation half).
#[test]
fn test_the_ceiling_window_never_seals() {
    let near = seal_record(
        (u64::MAX - 2, (1, 1)),
        &[(u64::MAX - 2, (1, 1))],
        &[(1, 1)],
        &[(1, 1)],
    );
    let lineage = proof(vec![near]);
    let mut joiner = bootstrap(&[1], &[1], NonZeroUsize::new(3).unwrap(), lineage).unwrap();

    // One full round at u64::MAX - 1: seals normally.
    let drive = |epochs: &mut Epochs, dot: Dot, tick: u64| {
        let mut stability = Stability::new([1]);
        stability
            .report_cut(crate::metis::Vouched::trust(
                1,
                &cut(&[(1, dot.counter() - 1)]),
            ))
            .unwrap();
        let declaration = epochs
            .declare(
                dot,
                Kairos::new(tick, 0u16, 1, 0u16),
                &stability,
                &Cut::bottom(),
            )
            .expect("licensed");
        let delivered = cut(&[(1, dot.counter())]);
        let mut progressed = Stability::new([1]);
        progressed
            .report_cut(crate::metis::Vouched::trust(1, &delivered))
            .unwrap();
        epochs
            .confirm(declaration.address(), &Vouched::trust(1, delivered.clone()))
            .unwrap();
        if declaration.address().generation() == u64::MAX {
            let before = epochs.clone();
            assert!(epochs.try_seal(&progressed).is_none());
            assert_eq!(*epochs, before, "terminal refusal cannot latch a winner");
        }
        let _ = epochs
            .adopt(1, dot.counter(), &progressed)
            .expect("confirmed");
        epochs.try_seal(&progressed).map(SealedEpoch::declaration)
    };
    let sealed = drive(&mut joiner, d(1, 2), 5);
    assert_eq!(sealed.map(EpochAddress::generation), Some(u64::MAX - 1));

    // The ceiling window completes its rounds and refuses to seal.
    assert_eq!(drive(&mut joiner, d(1, 3), 7), None);
    assert!(joiner.adopted(), "the round itself completed");
    assert_eq!(
        joiner
            .sealed()
            .last()
            .map(|sealed| sealed.declaration().generation()),
        Some(u64::MAX - 1),
        "lineage is untouched by the refused ceiling seal"
    );
}

/// A crash-only sealed join whose support leaves the active family refuses:
/// `recognize`
/// grants the duplicate verdict off the join alone, so an installed
/// foreign entry would absorb non-roster traffic the deliver door
/// refuses. The foreign station rides only the join (candidates and
/// ledger stay lawful), so this pin holds the join walk alone.
#[test]
fn test_bootstrap_refuses_a_foreign_join_station() {
    let crafted = seal_record((1, (1, 1)), &[(1, (1, 1))], &[(1, 1)], &[(1, 1), (9, 1)]);
    let lineage = proof(vec![crafted]);
    assert_eq!(
        bootstrap(&[1, 2], &[1, 2], NonZeroUsize::new(1).unwrap(), lineage),
        Err(EpochBootstrapError::StationOutsideFamily {
            generation: 1,
            station: 9
        })
    );
}

#[test]
fn test_bootstrap_refuses_a_changed_carried_departure() {
    let first = recorded_seal_record((1, (1, 1)), &[(1, (1, 1))], &[(1, 1)], &[(1, 1), (3, 1)]);
    let changed = recorded_seal_record((2, (2, 1)), &[(2, (2, 1))], &[(2, 1)], &[(2, 1), (3, 2)]);
    let membership = RetainedMembership::try_new([1, 2, 3], [1, 2], [(3, 1)]).unwrap();
    assert_eq!(
        Epochs::bootstrap_recorded(
            &verified_ground_with_membership(membership, proof(vec![first, changed])),
            NonZeroUsize::new(2).unwrap(),
        ),
        Err(EpochBootstrapError::CarriedDepartureMismatch {
            generation: 2,
            station: 3,
            sealed: 2,
            expected: 1,
        })
    );
}

#[test]
fn test_bootstrap_accepts_a_sparse_zero_carried_departure() {
    let seal = seal_record((1, (1, 1)), &[(1, (1, 1))], &[(1, 1)], &[(1, 1)]);
    let joiner = bootstrap_recorded(
        RetainedMembership::try_new([1, 2, 3], [1, 2], [(3, 0)]).unwrap(),
        NonZeroUsize::new(1).unwrap(),
        proof(vec![seal]),
    )
    .expect("an absent sparse coordinate authenticates departure bound zero");
    assert!(joiner.roster().eq([1, 2, 3]));
    assert!(joiner.family().eq([1, 2]));
}

#[test]
fn test_crash_only_bootstrap_refuses_a_narrowed_ground_without_a_retained_eviction() {
    let seal = seal_record((1, (1, 1)), &[(1, (1, 1))], &[(1, 1)], &[(1, 1)]);
    assert_eq!(
        bootstrap(
            &[1, 2, 3],
            &[1, 2],
            NonZeroUsize::new(1).unwrap(),
            proof(vec![seal]),
        ),
        Err(EpochBootstrapError::RecordedProfileRequired)
    );
}

/// A candidate claiming a foreign generation refuses: one window seals
/// one generation.
#[test]
fn test_bootstrap_refuses_a_candidate_outside_its_generation() {
    let crafted = seal_record((1, (1, 1)), &[(2, (1, 1))], &[(1, 1)], &[(1, 1)]);
    let lineage = proof(vec![crafted]);
    assert_eq!(
        bootstrap(&[1], &[1], NonZeroUsize::new(1).unwrap(), lineage),
        Err(EpochBootstrapError::CandidateOutsideGeneration {
            generation: 1,
            found: 2
        })
    );
}

/// A candidate minted outside the caller's roster refuses: the deliver
/// door would have refused it before it could ever be retained. The
/// foreign station rides only the candidate set (the winner and ledger
/// stay lawful), so this pin holds the candidate walk alone and cannot
/// be masked by the ledger's twin check.
#[test]
fn test_bootstrap_refuses_a_foreign_candidate_station() {
    let crafted = seal_record(
        (1, (1, 1)),
        &[(1, (1, 1)), (1, (9, 1))],
        &[(1, 1)],
        &[(1, 1)],
    );
    let lineage = proof(vec![crafted]);
    assert_eq!(
        bootstrap(&[1, 2], &[1, 2], NonZeroUsize::new(1).unwrap(), lineage),
        Err(EpochBootstrapError::StationOutsideFamily {
            generation: 1,
            station: 9
        })
    );
}

/// A ledger dot minted outside the roster refuses through the same
/// vocabulary. The join stays roster-clean, so this pin holds the
/// ledger walk alone: were its roster check dropped, the dot would
/// misclassify as uncovered rather than foreign.
#[test]
fn test_bootstrap_refuses_a_foreign_ledger_station() {
    let crafted = seal_record((1, (1, 1)), &[(1, (1, 1))], &[(1, 1), (9, 1)], &[(1, 1)]);
    let lineage = proof(vec![crafted]);
    assert_eq!(
        bootstrap(&[1, 2], &[1, 2], NonZeroUsize::new(1).unwrap(), lineage),
        Err(EpochBootstrapError::StationOutsideFamily {
            generation: 1,
            station: 9
        })
    );
}

/// A seal whose winner is missing from its own candidate set refuses:
/// such a recognizer could not absorb the winning declaration's replay.
#[test]
fn test_bootstrap_refuses_a_winner_outside_its_candidates() {
    let crafted = seal_record((1, (1, 1)), &[], &[(1, 1)], &[(1, 1)]);
    let lineage = proof(vec![crafted]);
    assert_eq!(
        bootstrap(&[1], &[1], NonZeroUsize::new(1).unwrap(), lineage),
        Err(EpochBootstrapError::WinnerNotCandidate {
            generation: 1,
            winner: d(1, 1)
        })
    );
}

/// A ledger dot above the sealed join refuses: the seal canonicalizes
/// its ledger against the join, so the claim is one no machine can seal.
#[test]
fn test_bootstrap_refuses_an_uncovered_ledger_dot() {
    let crafted = seal_record((1, (1, 1)), &[(1, (1, 1))], &[(1, 1), (1, 3)], &[(1, 1)]);
    let lineage = proof(vec![crafted]);
    assert_eq!(
        bootstrap(&[1], &[1], NonZeroUsize::new(1).unwrap(), lineage),
        Err(EpochBootstrapError::UncoveredLedgerDot {
            generation: 1,
            dot: d(1, 3)
        })
    );
}
