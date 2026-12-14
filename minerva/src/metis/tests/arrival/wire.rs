use super::*;

/// Recorded-membership content moves every spelling to its version-2
/// sibling and rides the checkpoint whole; a machine with none spells
/// version 1, byte-compatibly with every older reader.
#[test]
fn recorded_content_rides_version_two_and_dormant_machines_spell_version_one() {
    let (mut fleet, base, stability) = founded();
    // Dormant: version 1, exactly as before this slice.
    let dormant = fleet[1].snapshot().to_bytes().expect("snapshot encodes");
    assert_eq!(dormant[0], 0x01);
    let plain_record = SealRecord::from_sealed(fleet[1].newest_sealed().expect("retained"));
    assert_eq!(plain_record.to_bytes().unwrap()[0], 0x01);
    // An open round moves the checkpoint to version 2 and round-trips
    // exactly.
    let e = fleet[0]
        .open_arrival(boundary(base), COMMIT, 1, &stability)
        .expect("opens");
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, e), &stability)
        .expect("completes");
    let frame = fleet[0].snapshot().to_bytes().expect("snapshot encodes");
    assert_eq!(frame[0], 0x02);
    let budget = EpochLedgerDecodeBudget::new(8, 8, 8, 64, 8);
    let decoded = EpochLedgerSnapshot::from_bytes(&frame, budget).expect("the sibling decodes");
    assert_eq!(
        decoded.to_bytes().expect("decoded snapshot encodes"),
        frame,
        "canonical bijection"
    );
    let restored =
        Epochs::rehydrate_crash_only(&decoded, ROSTER, horizon()).expect("the checkpoint restores");
    assert_eq!(restored, fleet[0], "the round rides the checkpoint whole");
    // A tagged declaration spells version 2 and round-trips.
    let reported = cut(&[(1, 5), (2, 5)]);
    let risen = tracker(&ROSTER, &reported);
    let tagged = fleet[0]
        .declare(d(1, 6), Kairos::new(6, 0, 1, 0u16), &risen, &reported)
        .expect("tags");
    let bytes = tagged
        .to_bytes()
        .expect("the bounded fixture is v1-encodable");
    assert_eq!(bytes[0], 0x02);
    assert_eq!(bytes.len(), tagged.encoded_len().unwrap());
    assert_eq!(
        crate::metis::Declaration::from_bytes(&bytes).expect("decodes"),
        tagged
    );
    // A tagged open window rides the checkpoint too.
    let mid = fleet[0].snapshot().to_bytes().expect("snapshot encodes");
    assert_eq!(mid[0], 0x02);
    // Freeze the pre-S807 v2 layout, including both copies of `COMMIT`.
    assert_eq!(
        mid,
        [
            2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1,
            0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0,
            0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0,
            0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
            0, 5, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0,
            0, 0, 0, 0, 0, 0, 6, 1, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 2,
            0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 0, 0,
            0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 7,
            7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
            7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1,
            0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 1, 0,
            0, 0, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
            7, 7, 7, 7, 7, 7, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 1,
        ]
    );
    let decoded = EpochLedgerSnapshot::from_bytes(&mid, budget).expect("decodes");
    assert_eq!(
        Epochs::rehydrate_crash_only(&decoded, ROSTER, horizon()).expect("restores"),
        fleet[0]
    );
}

/// The review gate's sixth round (S342): the candidate and joiner counts
/// are unrelated, so a tight candidate budget must not refuse legitimate
/// membership growth --- a one-candidate record admitting two stations
/// decodes under `SealDecodeBudget::new(1)`, and joiners stay bounded by
/// the input bytes alone.
#[test]
fn a_tight_candidate_budget_does_not_refuse_membership_growth() {
    let (mut fleet, base, _) = founded();
    let admission = Admission::new(base, [3, 4]).expect("two joiners");
    let reported = cut(&[(1, 5), (2, 5)]);
    let stability = tracker(&ROSTER, &reported);
    let e = fleet[0]
        .open_arrival(admission.clone(), COMMIT, 1, &stability)
        .expect("opens");
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, e), &stability)
        .expect("completes");
    let declaration = fleet[0]
        .declare(d(1, 6), Kairos::new(6, 0, 1, 0u16), &stability, &reported)
        .expect("tags");
    let winner = declaration.address();
    let delivered = cut(&[(1, 6), (2, 5)]);
    let risen = tracker(&ROSTER, &delivered);
    for &station in &ROSTER {
        fleet[0]
            .confirm(winner, &Vouched::trust(station, delivered.clone()))
            .expect("confirms");
    }
    let _ = fleet[0].adopt(1, 6, &risen).expect("adopts");
    fleet[0]
        .adopt_report(winner, &Vouched::trust(2, 5))
        .expect("peer adoption");
    let sealed = fleet[0].try_seal(&risen).expect("seals").clone();
    let record = SealRecord::from_sealed(&sealed);
    let bytes = record
        .to_bytes()
        .expect("the bounded fixture is v1-encodable");
    let decoded =
        SealRecord::from_bytes_with_budget(&bytes, crate::metis::SealDecodeBudget::new(1))
            .expect("one candidate fits the budget; joiners are not candidates");
    assert_eq!(decoded.admission(), Some(&admission));
}

/// The joiner ceiling is its own knob (the review gate's tenth round): a
/// tight joiner budget refuses a wide admission even with candidates in
/// budget, and the ceiling never couples back to the candidate one.
#[test]
fn the_joiner_ceiling_is_independent_and_bounds_the_decoder() {
    let (mut fleet, base, _) = founded();
    let admission = Admission::new(base, [3, 4]).expect("two joiners");
    let reported = cut(&[(1, 5), (2, 5)]);
    let stability = tracker(&ROSTER, &reported);
    let e = fleet[0]
        .open_arrival(admission, COMMIT, 1, &stability)
        .expect("opens");
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, e), &stability)
        .expect("completes");
    let declaration = fleet[0]
        .declare(d(1, 6), Kairos::new(6, 0, 1, 0u16), &stability, &reported)
        .expect("tags");
    let winner = declaration.address();
    let delivered = cut(&[(1, 6), (2, 5)]);
    let risen = tracker(&ROSTER, &delivered);
    for &station in &ROSTER {
        fleet[0]
            .confirm(winner, &Vouched::trust(station, delivered.clone()))
            .expect("confirms");
    }
    let _ = fleet[0].adopt(1, 6, &risen).expect("adopts");
    fleet[0]
        .adopt_report(winner, &Vouched::trust(2, 5))
        .expect("peer adoption");
    let bytes = SealRecord::from_sealed(fleet[0].try_seal(&risen).expect("seals"))
        .to_bytes()
        .expect("the bounded fixture is v1-encodable");
    assert!(matches!(
        SealRecord::from_bytes_with_budget(
            &bytes,
            crate::metis::SealDecodeBudget::new(1).with_max_joiners(1),
        ),
        Err(crate::metis::SealDecodeError::TooManyJoiners {
            count: 2,
            budget: 1
        })
    ));
    assert!(
        SealRecord::from_bytes_with_budget(&bytes, crate::metis::SealDecodeBudget::new(1)).is_ok(),
        "the default ceiling admits legitimate growth under a tight candidate budget"
    );
}

/// The proof frame versions by content too (the review gate's eleventh
/// round): an admission-bearing proof never begins with `0x01`, its
/// serialized form round-trips, a nominally version-1 proof embedding a
/// version-2 seal refuses, and a version-2 proof without admissions is
/// non-canonical.
#[test]
fn a_heterogeneous_proof_spells_version_two_and_round_trips() {
    let (mut fleet, base, _) = founded();
    let founding = SealRecord::from_sealed(fleet[0].newest_sealed().expect("sealed"));
    let reported = cut(&[(1, 5), (2, 5)]);
    let stability = tracker(&ROSTER, &reported);
    let e = fleet[0]
        .open_arrival(boundary(base), COMMIT, 1, &stability)
        .expect("opens");
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, e), &stability)
        .expect("completes");
    let declaration = fleet[0]
        .declare(d(1, 6), Kairos::new(6, 0, 1, 0u16), &stability, &reported)
        .expect("tags");
    let winner = declaration.address();
    let delivered = cut(&[(1, 6), (2, 5)]);
    let risen = tracker(&ROSTER, &delivered);
    for &station in &ROSTER {
        fleet[0]
            .confirm(winner, &Vouched::trust(station, delivered.clone()))
            .expect("confirms");
    }
    let _ = fleet[0].adopt(1, 6, &risen).expect("adopts");
    fleet[0]
        .adopt_report(winner, &Vouched::trust(2, 5))
        .expect("peer adoption");
    let widening = SealRecord::from_sealed(fleet[0].try_seal(&risen).expect("seals"));
    let proof = LineageProofRecord::try_new(alloc::vec![
        LineageProofEntry::new(founding.clone(), LineageNode::new([0u8; 32])),
        LineageProofEntry::new(widening, LineageNode::new([0u8; 32])),
    ])
    .expect("two entries");
    let bytes = proof
        .to_bytes()
        .expect("the bounded fixture is v1-encodable");
    assert_eq!(bytes[0], 0x02, "an admission-bearing proof is version 2");
    assert_eq!(bytes.len(), proof.encoded_len().unwrap());
    assert_eq!(
        LineageProofRecord::from_bytes(&bytes).expect("round-trips"),
        proof
    );
    // A nominally version-1 spelling of the same body refuses at the
    // embedded version-2 seal: the frozen v1 contract embeds only v1.
    let mut downgraded = bytes;
    downgraded[0] = 0x01;
    assert!(matches!(
        LineageProofRecord::from_bytes(&downgraded),
        Err(crate::metis::LineageProofDecodeError::AdmissionInVersionOne { generation: 2 })
    ));
    // And a version-2 spelling of an admissionless proof is
    // non-canonical.
    let plain = LineageProofRecord::try_new(alloc::vec![LineageProofEntry::new(
        founding,
        LineageNode::new([0u8; 32]),
    )])
    .expect("one entry");
    let mut upgraded = plain.to_bytes().unwrap();
    assert_eq!(upgraded[0], 0x01);
    upgraded[0] = 0x02;
    assert!(matches!(
        LineageProofRecord::from_bytes(&upgraded),
        Err(crate::metis::LineageProofDecodeError::VersionTwoWithoutAdmissions)
    ));
}

/// The recorded-eviction siblings append exactly the frozen twelve-byte
/// section, preserve mutual exclusion, and make lineage v3 track the highest
/// embedded seal version.
#[test]
fn recorded_eviction_frames_are_canonical_version_three_siblings() {
    let (mut fleet, _, stability) = founded();
    let reported = cut(&[(1, 5), (2, 5)]);
    let declaration = fleet[0]
        .declare(d(1, 6), Kairos::new(6, 0, 1, 0u16), &stability, &reported)
        .expect("opens an untagged window");
    let mut declaration_bytes = declaration.to_bytes().expect("encodes");
    assert_eq!(declaration_bytes[0], 0x01);
    declaration_bytes[0] = 0x03;
    declaration_bytes.extend_from_slice(&2u32.to_be_bytes());
    declaration_bytes.extend_from_slice(&5u64.to_be_bytes());
    let decoded = crate::metis::Declaration::from_bytes(&declaration_bytes)
        .expect("the eviction sibling decodes");
    assert_eq!(decoded.admission(), None);
    assert_eq!(
        decoded
            .eviction()
            .map(crate::metis::RecordedEviction::station),
        Some(2)
    );
    assert_eq!(
        decoded
            .eviction()
            .map(crate::metis::RecordedEviction::bound),
        Some(5)
    );
    assert_eq!(decoded.to_bytes().expect("re-encodes"), declaration_bytes);

    let plain = SealRecord::from_sealed(fleet[0].newest_sealed().expect("retained"));
    let bound = plain.sealed_join().get(2);
    let mut seal_bytes = plain.to_bytes().expect("encodes");
    assert_eq!(seal_bytes[0], 0x01);
    seal_bytes[0] = 0x03;
    seal_bytes.extend_from_slice(&2u32.to_be_bytes());
    seal_bytes.extend_from_slice(&bound.to_be_bytes());
    let evicting = SealRecord::from_bytes(&seal_bytes).expect("the eviction sibling decodes");
    assert_eq!(evicting.admission(), None);
    assert_eq!(
        evicting
            .eviction()
            .map(crate::metis::RecordedEviction::station),
        Some(2)
    );
    assert_eq!(
        evicting
            .eviction()
            .map(crate::metis::RecordedEviction::bound),
        Some(bound)
    );
    assert_eq!(evicting.to_bytes().expect("re-encodes"), seal_bytes);

    let proof = LineageProofRecord::try_new(alloc::vec![LineageProofEntry::new(
        evicting,
        LineageNode::new([0u8; 32]),
    )])
    .expect("one entry");
    let bytes = proof.to_bytes().expect("encodes");
    assert_eq!(bytes[0], 0x03);
    assert_eq!(
        LineageProofRecord::from_bytes(&bytes).expect("decodes"),
        proof
    );

    let membership = RetainedMembership::try_new(ROSTER, ROSTER, []).unwrap();
    let recorded = proof
        .migrate_legacy_recorded(&membership)
        .expect("authenticated membership upgrades the legacy proof");
    let recorded_bytes = recorded.to_bytes().expect("recorded proof encodes");
    assert_eq!(recorded_bytes[0], 0x04);
    assert_eq!(recorded_bytes[5 + 32], 0x06);
    assert_eq!(
        LineageProofRecord::from_bytes(&recorded_bytes).expect("recorded proof decodes"),
        recorded
    );

    let mut downgraded = bytes;
    downgraded[0] = 0x02;
    assert!(matches!(
        LineageProofRecord::from_bytes(&downgraded),
        Err(crate::metis::LineageProofDecodeError::EvictionInVersionTwo { generation: 1 })
    ));

    let plain_proof = LineageProofRecord::try_new(alloc::vec![LineageProofEntry::new(
        plain,
        LineageNode::new([0u8; 32]),
    )])
    .expect("one entry");
    let mut noncanonical = plain_proof.to_bytes().expect("encodes");
    noncanonical[0] = 0x03;
    assert_eq!(
        LineageProofRecord::from_bytes(&noncanonical),
        Err(crate::metis::LineageProofDecodeError::VersionThreeWithoutEvictions)
    );
}

/// Peer bootstrap and trusted checkpoint restore both derive the active family
/// from a retained eviction without shrinking the permanent roster.
#[test]
fn retained_eviction_narrows_family_across_bootstrap_and_checkpoint() {
    let (fleet, _, _) = founded();
    let plain = SealRecord::from_sealed(fleet[0].newest_sealed().expect("retained"));
    let bound = plain.sealed_join().get(2);
    let mut bytes = plain.to_bytes().expect("encodes");
    bytes[0] = 0x03;
    bytes.extend_from_slice(&2u32.to_be_bytes());
    bytes.extend_from_slice(&bound.to_be_bytes());
    let evicting = SealRecord::from_bytes(&bytes).expect("decodes");
    let proof = LineageProofRecord::try_new(alloc::vec![LineageProofEntry::new(
        evicting,
        LineageNode::new([0u8; 32]),
    )])
    .expect("one entry");
    let membership = RetainedMembership::try_new(ROSTER, ROSTER, []).unwrap();
    let proof = proof
        .migrate_legacy_recorded(&membership)
        .expect("authenticated membership upgrades the legacy proof");
    let ground = verified_ground(ROSTER, ROSTER, proof);
    let epochs = Epochs::bootstrap_recorded(&ground, horizon()).expect("eviction fold is valid");
    assert!(epochs.roster().eq(ROSTER));
    assert!(epochs.family().eq([1]));

    let frame = epochs.snapshot().to_bytes().expect("v5 checkpoint encodes");
    assert_eq!(&frame[..2], [0x05, 0x01]);
    let budget = EpochLedgerDecodeBudget::new(8, 8, 8, 64, 8);
    let snapshot = EpochLedgerSnapshot::from_bytes(&frame, budget).expect("checkpoint decodes");
    assert_eq!(snapshot.to_bytes().expect("re-encodes"), frame);
    let restored = Epochs::rehydrate_recorded(&snapshot, ROSTER, horizon(), |_| {
        CandidateContentCommitment::new([0; 32])
    })
    .expect("restores");
    assert!(restored.roster().eq(ROSTER));
    assert!(restored.family().eq([1]));
}

/// An endorsement travels as its parts (the review gate's fifteenth
/// round): a remote receiver rebuilds it with
/// [`Endorsement::from_parts`] from the transported boundary and
/// commitment, the caller's transport authenticates the speaker, and
/// the rebuilt claim folds and completes the round exactly as the
/// minted original.
#[test]
fn an_endorsement_travels_as_its_parts() {
    let (mut fleet, base, stability) = founded();
    let minted = fleet[1]
        .open_arrival(boundary(base), COMMIT, 2, &stability)
        .expect("the peer endorses at its own machine");
    let _ = fleet[0]
        .open_arrival(boundary(base), COMMIT, 1, &stability)
        .expect("opens");
    // The wire carries (boundary, commitment); the receiver rebuilds.
    let rebuilt =
        crate::metis::Endorsement::from_parts(minted.admission().clone(), minted.commitment());
    assert_eq!(rebuilt, minted);
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, rebuilt), &stability)
        .expect("the rebuilt claim folds");
    assert!(fleet[0].arrival().expect("held").complete());
}

/// The endorsement frame closes the transport loop (S346; PRD 0028 R7,
/// sequencing step six): the claim a machine mints travels as its
/// canonical bytes, the receiver decodes the identical claim, binds it
/// to the envelope's authenticated speaker, and the round completes ---
/// no hand-carried parts anywhere on the path.
#[test]
fn an_endorsement_travels_as_its_wire_frame() {
    let (mut fleet, base, stability) = founded();
    let minted = fleet[1]
        .open_arrival(boundary(base), COMMIT, 2, &stability)
        .expect("the peer endorses at its own machine");
    let _ = fleet[0]
        .open_arrival(boundary(base), COMMIT, 1, &stability)
        .expect("opens");
    let frame = minted.to_bytes();
    assert_eq!(minted.encoded_len(), frame.len());
    let decoded = crate::metis::Endorsement::from_bytes(&frame).expect("the frame decodes");
    assert_eq!(decoded, minted);
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, decoded), &stability)
        .expect("the decoded claim folds");
    assert!(fleet[0].arrival().expect("held").complete());
}
