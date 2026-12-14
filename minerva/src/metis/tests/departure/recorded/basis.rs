use super::*;

#[test]
fn a_same_address_fork_cannot_supply_the_current_basis() {
    let mut epochs = Epochs::recorded(ROSTER, horizon());
    let stability = seal_recorded_eviction(&mut epochs);
    let mut fork = Epochs::recorded(ROSTER, horizon());
    let _ = seal_recorded_eviction_through(&mut fork, 3);
    let offered = test_basis(&fork, &base());
    let expected = epochs.newest_sealed().unwrap().declaration();
    assert_eq!(offered.predecessor(), Some(expected));
    assert_ne!(epochs.newest_sealed(), fork.newest_sealed());
    let before = epochs.clone();
    let refusal = EpochRefusal::BasisMismatch {
        expected: Some(expected),
        offered: Some(expected),
    };
    assert_eq!(
        epochs.declare_recorded(d(1, 3), rank(), &stability, &offered, |_| {
            panic!("a foreign basis refuses before content binding")
        }),
        Err(refusal),
    );
    assert_eq!(
        epochs.adopt_recorded(1, 3, &stability, &offered),
        Err(refusal)
    );
    assert!(epochs.try_seal_recorded(&stability, &offered).is_none());

    let mut issuer = epochs.clone();
    let basis = test_basis(&issuer, &base());
    let (declaration, reference) = issuer
        .declare_recorded(d(1, 3), rank(), &stability, &basis, |_| {
            CandidateContentCommitment::new([8; 32])
        })
        .unwrap();
    assert_eq!(
        epochs.deliver_recorded(declaration, reference.content(), &stability, &offered),
        Err(refusal),
    );
    assert_eq!(epochs, before);
}

#[test]
fn restoring_a_snapshot_does_not_earn_a_successor_basis() {
    let mut epochs = Epochs::recorded(ROSTER, horizon());
    let stability = seal_recorded_eviction(&mut epochs);
    let frame = epochs.snapshot().to_bytes().unwrap();
    let snapshot = EpochLedgerSnapshot::from_bytes(&frame, snapshot_budget()).unwrap();
    let mut restored =
        Epochs::rehydrate_recorded(&snapshot, ROSTER, horizon(), |_| unreachable!()).unwrap();
    let before = restored.clone();
    assert_eq!(
        restored.declare_recorded(
            d(1, 3),
            rank(),
            &stability,
            &EpochBasis::founding(),
            |_| unreachable!()
        ),
        Err(EpochRefusal::BasisMismatch {
            expected: epochs.newest_sealed().map(SealedEpoch::declaration),
            offered: None,
        }),
    );
    assert_eq!(restored, before);
    let basis = test_basis(&restored, &base());
    let _ = restored
        .declare_recorded(d(1, 3), rank(), &stability, &basis, |_| {
            CandidateContentCommitment::new([8; 32])
        })
        .unwrap();
}

fn seal_zero_basis_successor(epochs: &mut Epochs) {
    let mut stability = settled(&ROSTER, &Cut::bottom());
    let _ = stability
        .abandon_attested(&attested(&[(1, 0), (2, 0)]))
        .unwrap();
    let basis = test_basis(epochs, &Cut::bottom());
    let (_, reference) = epochs
        .declare_recorded(d(1, 1), rank(), &stability, &basis, |_| {
            CandidateContentCommitment::new([9; 32])
        })
        .unwrap();
    let delivered = Cut::from_witnessed(vector(&[(1, 1)]));
    for station in SURVIVORS {
        stability
            .report_cut(Vouched::trust(station, &delivered))
            .unwrap();
        epochs
            .confirm_recorded(reference, &Vouched::trust(station, delivered.clone()))
            .unwrap();
    }
    let _ = epochs.adopt_recorded(1, 1, &stability, &basis).unwrap();
    epochs
        .adopt_report_recorded(reference, &Vouched::trust(2, 0))
        .unwrap();
    let _ = epochs.try_seal_recorded(&stability, &basis).unwrap();
    assert_eq!(epochs.newest_sealed().unwrap().sealed_join().get(GONE), 0);
}

#[test]
fn legacy_snapshot_migration_does_not_guess_intermediate_coordinates() {
    let mut epochs = Epochs::recorded(ROSTER, NonZeroUsize::new(3).unwrap());
    let _ = seal_recorded_eviction(&mut epochs);
    seal_zero_basis_successor(&mut epochs);
    let snapshot = epochs.snapshot();
    let mut frame = snapshot.to_bytes().unwrap();
    strip_v5_departure_bounds(&mut frame);
    frame[0] = 4;
    assert_eq!(
        EpochLedgerSnapshot::from_recorded_v4_bytes(
            &frame,
            snapshot_budget(),
            &retained_membership(0)
        ),
        Ok(snapshot),
    );

    seal_zero_basis_successor(&mut epochs);
    let mut frame = epochs.snapshot().to_bytes().unwrap();
    strip_v5_departure_bounds(&mut frame);
    frame[0] = 4;
    assert_eq!(
        EpochLedgerSnapshot::from_recorded_v4_bytes(
            &frame,
            snapshot_budget(),
            &retained_membership(0)
        ),
        Err(EpochLedgerDecodeError::InvalidState(
            "legacy departure requires authenticated per-plane bounds"
        )),
    );
}

#[test]
fn legacy_lineage_does_not_guess_a_decreased_coordinate() {
    let mut epochs = Epochs::recorded(ROSTER, horizon());
    let _ = seal_recorded_eviction(&mut epochs);
    seal_zero_basis_successor(&mut epochs);
    let entries = epochs
        .sealed()
        .map(|sealed| {
            let mut bytes = SealRecord::from_sealed(sealed).to_bytes().unwrap();
            bytes[0] -= 3;
            LineageProofEntry::new(
                SealRecord::from_bytes(&bytes).unwrap(),
                LineageNode::new([0; 32]),
            )
        })
        .collect();
    let legacy = LineageProofRecord::try_new(entries).unwrap();
    let oldest = RetainedMembership::try_new(ROSTER, ROSTER, []).unwrap();
    assert_eq!(
        legacy.migrate_legacy_recorded(&oldest),
        Err(crate::metis::LineageProofDecodeError::AmbiguousDeparture {
            generation: 2,
            station: GONE
        })
    );
}

#[test]
fn a_restored_basis_cannot_add_retired_or_foreign_dots() {
    let mut epochs = Epochs::recorded(ROSTER, horizon());
    let _ = seal_recorded_eviction(&mut epochs);
    let record = epochs.newest_sealed().unwrap();
    for (station, opening, sealed) in [(GONE, 2, 1), (4, 1, 0)] {
        assert_eq!(
            EpochBasis::vouch(record.clone(), &prefix(station, opening)),
            Err(crate::metis::EpochBasisError {
                station,
                opening,
                sealed
            })
        );
    }
    let mut ragged = DotSet::new();
    let _ = ragged.insert(d(GONE, 3));
    assert_eq!(
        EpochBasis::vouch(record.clone(), &ragged),
        Err(crate::metis::EpochBasisError {
            station: GONE,
            opening: 3,
            sealed: 1
        })
    );
}

#[test]
fn legacy_snapshot_refuses_eviction_of_an_authenticated_active_seat() {
    let mut epochs = Epochs::recorded(ROSTER, horizon());
    let _ = seal_recorded_eviction(&mut epochs);
    seal_zero_basis_successor(&mut epochs);
    let mut frame = epochs.snapshot().to_bytes().unwrap();
    let family_end = v5_departure_bounds_offset(&frame);
    let family_count = family_end - 8 - SURVIVORS.len() * 4;
    strip_v5_departure_bounds(&mut frame);
    frame[0] = 4;
    frame[family_count..family_count + 8].copy_from_slice(&(ROSTER.len() as u64).to_be_bytes());
    let _ = frame.splice(family_end..family_end, GONE.to_be_bytes());
    let membership = RetainedMembership::try_new(ROSTER, ROSTER, []).unwrap();
    assert_eq!(
        EpochLedgerSnapshot::from_recorded_v4_bytes(&frame, snapshot_budget(), &membership),
        Err(EpochLedgerDecodeError::InvalidState(
            "legacy eviction station is not an authenticated inactive seat"
        )),
    );
}
