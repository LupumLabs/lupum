use super::*;

/// Falsifier 6's sharp half at the proof door: a joiner's coordinate in
/// a generation before its admission refuses, because bootstrap proves
/// each retained entry against the roster of that entry's own
/// generation.
#[test]
fn a_joiners_dots_before_its_admission_refuse_at_bootstrap() {
    let (mut fleet, base, _) = founded();
    let founding_bytes = SealRecord::from_sealed(fleet[0].newest_sealed().expect("sealed"))
        .to_bytes()
        .expect("the bounded fixture is v1-encodable");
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
    // Rewrite the founding record's join entry for station 2 into one for the
    // future joiner: ascending, but one generation before its seat exists.
    let entry: Vec<u8> = 2u32
        .to_be_bytes()
        .iter()
        .chain(5u64.to_be_bytes().iter())
        .copied()
        .collect();
    let at = founding_bytes
        .windows(entry.len())
        .rposition(|window| window == entry)
        .expect("the founding join carries station 2 at counter 5");
    let mut crafted = founding_bytes;
    crafted[at..at + 4].copy_from_slice(&JOINER.to_be_bytes());
    let founding = SealRecord::from_bytes(&crafted).expect("structurally canonical");
    let proof = LineageProofRecord::try_new(alloc::vec![
        LineageProofEntry::new(founding, LineageNode::new([0u8; 32])),
        LineageProofEntry::new(widening, LineageNode::new([0u8; 32])),
    ])
    .expect("two entries");
    let ground = verified_ground(ROSTER, ROSTER, proof);
    assert!(matches!(
        Epochs::bootstrap(&ground, horizon()),
        Err(crate::metis::EpochBootstrapError::StationOutsideFamily {
            generation: 1,
            station: JOINER,
        })
    ));
}

/// The review gate's fourteenth round: the oldest roster is the caller's
/// independent ground, never derived by subtracting the proof's own
/// admissions --- so a crafted proof that "admits" a founding member
/// refuses as already present instead of rewriting membership history.
#[test]
fn a_founding_member_cannot_be_re_admitted_by_a_crafted_proof() {
    let (mut fleet, base, _) = founded();
    let founding_record = SealRecord::from_sealed(fleet[0].newest_sealed().expect("sealed"));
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
    let bytes = SealRecord::from_sealed(fleet[0].try_seal(&risen).expect("seals"))
        .to_bytes()
        .expect("the bounded fixture is v1-encodable");
    // Rewrite the widening record's joiner into founding member 2: the
    // admission's last joiner spelling sits right before the trailing
    // 32-byte commitment.
    let pattern = JOINER.to_be_bytes();
    let at = bytes
        .windows(4)
        .rposition(|window| window == pattern)
        .expect("the joiner is spelled in the admission section");
    let mut crafted = bytes;
    crafted[at..at + 4].copy_from_slice(&2u32.to_be_bytes());
    let widening = SealRecord::from_bytes(&crafted).expect("structurally canonical");
    let proof = LineageProofRecord::try_new(alloc::vec![
        LineageProofEntry::new(founding_record, LineageNode::new([0u8; 32])),
        LineageProofEntry::new(widening, LineageNode::new([0u8; 32])),
    ])
    .expect("two entries");
    let ground = verified_ground(ROSTER, ROSTER, proof);
    assert!(matches!(
        Epochs::bootstrap(&ground, horizon()),
        Err(crate::metis::EpochBootstrapError::AdmissionAlreadyMember {
            generation: 2,
            station: 2,
        })
    ));
}
