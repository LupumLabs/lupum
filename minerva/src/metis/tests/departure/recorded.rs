use super::*;

use alloc::vec::Vec;

use crate::metis::{
    CandidateContentCommitment, CandidateReference, Declaration, EpochAddress, EpochBasis,
    EpochBootstrapError, EpochLedgerDecodeBudget, EpochLedgerDecodeError, EpochLedgerSnapshot,
    LineageNode, LineageProofEntry, LineageProofRecord, RawDot, RecordedEviction,
    RetainedMembership, SealRecord,
};

// Captured from the S810 encoder: v3, one retained eviction seal, and the
// mandatory absent departure slot.
const S810_RECORDED_V3_FIXTURE: &[u8] = &[
    3, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 0, 0,
    2, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 3, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
];

fn test_basis(epochs: &Epochs, opening: &Cut) -> EpochBasis {
    epochs
        .newest_sealed()
        .map_or_else(EpochBasis::founding, |record| {
            EpochBasis::vouch(record.clone(), &DotSet::from_witnessed(opening))
                .expect("fixture base is covered")
        })
}

fn snapshot_budget() -> EpochLedgerDecodeBudget {
    EpochLedgerDecodeBudget::new(8, 8, 8, 32, 32)
}

fn retained_membership(bound: u64) -> RetainedMembership {
    RetainedMembership::try_new(ROSTER, SURVIVORS, [(GONE, bound)])
        .expect("fixture membership is exact")
}

fn v5_departure_bounds_offset(frame: &[u8]) -> usize {
    let mut offset = 2 + 8 + 8;
    let roster_count = usize::try_from(u64::from_be_bytes(
        frame[offset..offset + 8].try_into().unwrap(),
    ))
    .unwrap();
    offset += 8 + roster_count * 4;
    let family_count = usize::try_from(u64::from_be_bytes(
        frame[offset..offset + 8].try_into().unwrap(),
    ))
    .unwrap();
    offset += 8 + family_count * 4;
    offset
}

fn strip_v5_departure_bounds(frame: &mut Vec<u8>) {
    let offset = v5_departure_bounds_offset(frame);
    let departure_count = usize::try_from(u64::from_be_bytes(
        frame[offset..offset + 8].try_into().unwrap(),
    ))
    .unwrap();
    let _ = frame.drain(offset..offset + 8 + departure_count * 12);
}

fn legacy_v3(mut frame: Vec<u8>) -> Vec<u8> {
    strip_v5_departure_bounds(&mut frame);
    frame[0] = 0x03;
    let _ = frame.remove(1);
    frame
}

fn complete_departure(epochs: &mut Epochs, own_bound: u64, peer_bound: u64) -> Departed {
    complete_departure_as(epochs, 1, 2, own_bound, peer_bound)
}

fn complete_departure_as(
    epochs: &mut Epochs,
    own: u32,
    peer: u32,
    own_bound: u64,
    peer_bound: u64,
) -> Departed {
    epochs
        .open_departure(GONE, own)
        .expect("the recorded machine owns the round");
    let _ = epochs
        .propose_departure(&prefix(GONE, own_bound), &DotSet::new())
        .expect("the local prefix is gap-free");
    epochs
        .fold_departure(&Vouched::trust(peer, peer_bound))
        .expect("the peer is a survivor");
    epochs
        .try_seal_departure()
        .expect("every survivor proposed")
        .clone()
}

fn seal_recorded_eviction(epochs: &mut Epochs) -> Stability {
    seal_recorded_eviction_through(epochs, 2)
}

fn seal_recorded_eviction_through(epochs: &mut Epochs, counter: u64) -> Stability {
    let delivered = Cut::from_witnessed(vector(&[(1, counter), (2, 1), (GONE, 1)]));
    let departed = complete_departure(epochs, 1, 1);
    let mut stability = settled(&ROSTER, &base());
    let _ = stability
        .abandon_attested(&departed)
        .expect("the exact departure activates");
    let (_, reference) = epochs
        .declare_recorded(
            DECLARATION,
            rank(),
            &stability,
            &test_basis(epochs, &Cut::bottom()),
            |_| CandidateContentCommitment::new([6; 32]),
        )
        .expect("the completed departure opens the eviction window");
    for station in SURVIVORS {
        stability
            .report_cut(Vouched::trust(station, &delivered))
            .expect("the survivor is active");
        epochs
            .confirm_recorded(reference, &Vouched::trust(station, delivered.clone()))
            .expect("the eviction candidate confirms");
    }
    let _ = epochs
        .adopt_recorded(1, counter, &stability, &test_basis(epochs, &Cut::bottom()))
        .expect("the departure owner adopts");
    epochs
        .adopt_report_recorded(reference, &Vouched::trust(2, 1))
        .expect("the other survivor adopts");
    let _ = epochs
        .try_seal_recorded(&stability, &test_basis(epochs, &Cut::bottom()))
        .expect("the recorded eviction seals");
    stability
}

#[test]
fn later_recorded_joins_retain_carried_departure_coordinates() {
    let mut epochs = Epochs::recorded(ROSTER, horizon());
    let mut stability = seal_recorded_eviction(&mut epochs);
    let next_declaration = d(1, 3);
    let next_delivered = Cut::from_witnessed(vector(&[(1, 3), (2, 1), (GONE, 1)]));
    let (_, reference) = epochs
        .declare_recorded(
            next_declaration,
            rank(),
            &stability,
            &test_basis(&epochs, &base()),
            |_| CandidateContentCommitment::new([7; 32]),
        )
        .expect("the reduced family opens its successor window");
    for station in SURVIVORS {
        stability
            .report_cut(Vouched::trust(station, &next_delivered))
            .expect("the survivor reports the carried base");
        epochs
            .confirm_recorded(reference, &Vouched::trust(station, next_delivered.clone()))
            .expect("the successor candidate confirms");
    }
    let _ = epochs
        .adopt_recorded(1, 3, &stability, &test_basis(&epochs, &base()))
        .expect("the declarer adopts the successor");
    epochs
        .adopt_report_recorded(reference, &Vouched::trust(2, 1))
        .expect("the peer adopts the successor");

    let sealed = epochs
        .try_seal_recorded(&stability, &test_basis(&epochs, &base()))
        .expect("the carried departure is covered by the survivor watermark");
    assert_eq!(sealed.eviction(), None);
    assert_eq!(sealed.sealed_join().get(GONE), 1);
    let frame = epochs.snapshot().to_bytes().expect("snapshot encodes");
    let _ = EpochLedgerSnapshot::from_bytes(&frame, snapshot_budget())
        .expect("the carried coordinate remains roster-valid after eviction");

    let mut legacy_v4 = frame;
    strip_v5_departure_bounds(&mut legacy_v4);
    legacy_v4[0] = 0x04;
    assert_eq!(
        EpochLedgerSnapshot::from_bytes(&legacy_v4, snapshot_budget()),
        Err(EpochLedgerDecodeError::InvalidState(
            "recorded v4 requires authenticated historical-bound migration",
        ))
    );
    let migrated = EpochLedgerSnapshot::from_recorded_v4_bytes(
        &legacy_v4,
        snapshot_budget(),
        &retained_membership(1),
    )
    .expect("authenticated nonzero history upgrades legacy v4");
    assert_eq!(migrated, epochs.snapshot());
    assert_eq!(migrated.to_bytes().unwrap()[0], 0x05);
}

#[test]
fn zero_bound_departure_survives_horizon_rollover_without_profile_downgrade() {
    let horizon = NonZeroUsize::new(1).expect("positive");
    let mut epochs = Epochs::recorded(ROSTER, horizon);
    let departed = complete_departure(&mut epochs, 0, 0);
    let mut stability = settled(&ROSTER, &Cut::bottom());
    let _ = stability
        .abandon_attested(&departed)
        .expect("zero is a lawful authenticated departure bound");

    let drive =
        |epochs: &mut Epochs, stability: &mut Stability, declaration: Dot, commitment: [u8; 32]| {
            let basis = test_basis(epochs, &Cut::bottom());
            let (_, reference) = epochs
                .declare_recorded(declaration, rank(), stability, &basis, |_| {
                    CandidateContentCommitment::new(commitment)
                })
                .expect("the reduced family opens its window");
            let delivered = Cut::from_witnessed(vector(&[(1, declaration.counter())]));
            for station in SURVIVORS {
                stability
                    .report_cut(Vouched::trust(station, &delivered))
                    .expect("the survivor advances");
                epochs
                    .confirm_recorded(reference, &Vouched::trust(station, delivered.clone()))
                    .expect("the candidate confirms");
            }
            let _ = epochs
                .adopt_recorded(1, declaration.counter(), stability, &basis)
                .expect("the declarer adopts");
            epochs
                .adopt_report_recorded(reference, &Vouched::trust(2, 0))
                .expect("the peer's zero coordinate is lawful");
            let _ = epochs
                .try_seal_recorded(stability, &basis)
                .expect("the window seals");
        };

    drive(&mut epochs, &mut stability, d(1, 1), [8; 32]);
    assert!(
        epochs
            .newest_sealed()
            .and_then(SealedEpoch::eviction)
            .is_some(),
        "the first seal records the eviction"
    );
    drive(&mut epochs, &mut stability, d(1, 2), [9; 32]);
    let retained = epochs
        .newest_sealed()
        .expect("the successor remains inside the one-entry horizon");
    assert_eq!(retained.eviction(), None);
    assert_eq!(retained.sealed_join().get(GONE), 0);

    let frame = epochs.snapshot().to_bytes().expect("snapshot encodes");
    let departures = v5_departure_bounds_offset(&frame);
    assert_eq!(
        &frame[departures..departures + 20],
        &[
            0, 0, 0, 0, 0, 0, 0, 1, // one exact row
            0, 0, 0, 3, // departed station
            0, 0, 0, 0, 0, 0, 0, 0, // authenticated zero
        ]
    );
    let decoded = EpochLedgerSnapshot::from_bytes(&frame, snapshot_budget())
        .expect("sparse absence preserves the authenticated zero bound");
    assert_eq!(decoded, epochs.snapshot());
    let restored = Epochs::rehydrate_recorded(&decoded, ROSTER, horizon, |_| {
        CandidateContentCommitment::new([0; 32])
    })
    .expect("the zero-bound checkpoint rehydrates");
    assert_eq!(restored.snapshot(), epochs.snapshot());

    let proof = LineageProofRecord::try_new(alloc::vec![LineageProofEntry::new(
        SealRecord::from_sealed(retained),
        LineageNode::new([0; 32]),
    )])
    .expect("one retained seal is consecutive");
    assert_eq!(proof.entries()[0].seal().to_bytes().unwrap()[0], 0x04);
    assert_eq!(proof.to_bytes().unwrap()[0], 0x04);
    let ground = super::super::verified_ground(&ROSTER, &SURVIVORS, proof);
    assert_eq!(
        Epochs::bootstrap(&ground, horizon),
        Err(EpochBootstrapError::RecordedProfileRequired),
        "narrowed membership cannot be retagged crash-only after its eviction ages out"
    );
    let bootstrapped = Epochs::bootstrap_recorded(&ground, horizon)
        .expect("recorded bootstrap reconstructs the sparse zero bound");
    assert_eq!(bootstrapped.snapshot(), epochs.snapshot());

    let legacy = legacy_v3(frame.clone());
    let migrated = EpochLedgerSnapshot::from_recorded_v3_bytes(
        &legacy,
        snapshot_budget(),
        &retained_membership(0),
    )
    .expect("authenticated ground migrates an aged-out narrowed v3 checkpoint");
    assert_eq!(migrated, epochs.snapshot());

    let mut downgraded = frame;
    downgraded[1] = 0x00;
    assert_eq!(
        EpochLedgerSnapshot::from_bytes(&downgraded, snapshot_budget()),
        Err(EpochLedgerDecodeError::InvalidState(
            "a narrowed active family requires the recorded profile",
        ))
    );
}

#[test]
fn recorded_successors_require_the_exact_current_tracker_roster_and_bounds() {
    let mut epochs = Epochs::recorded(ROSTER, horizon());
    let exact = seal_recorded_eviction(&mut epochs);
    let before = epochs.snapshot();

    let mut missing = settled(&ROSTER, &base());
    for station in SURVIVORS {
        missing
            .report_cut(Vouched::trust(station, &delivered()))
            .expect("the survivor report matches the exact tracker");
    }
    let _ = missing
        .abandon(GONE)
        .expect("bare abandonment has no bound");
    assert_eq!(
        epochs.declare_recorded(
            d(1, 3),
            rank(),
            &missing,
            &test_basis(&epochs, &base()),
            |_| { CandidateContentCommitment::new([7; 32]) }
        ),
        Err(EpochRefusal::DepartureSubstitutionMismatch {
            station: GONE,
            expected: Some(1),
            attested: None,
        })
    );

    let mut different = settled(&ROSTER, &base());
    for station in SURVIVORS {
        different
            .report_cut(Vouched::trust(station, &delivered()))
            .expect("the survivor report matches the exact tracker");
    }
    let _ = different
        .abandon_attested(&attested(&[(1, 2), (2, 2)]))
        .expect("the conflicting bound is locally well formed");
    assert_eq!(
        epochs.declare_recorded(
            d(1, 3),
            rank(),
            &different,
            &test_basis(&epochs, &base()),
            |_| { CandidateContentCommitment::new([7; 32]) }
        ),
        Err(EpochRefusal::DepartureSubstitutionMismatch {
            station: GONE,
            expected: Some(1),
            attested: Some(2),
        })
    );

    let mut foreign = settled(&[1, 2, 3, 4], &base());
    for station in SURVIVORS {
        foreign
            .report_cut(Vouched::trust(station, &delivered()))
            .expect("the survivor report matches the exact tracker");
    }
    let _ = foreign
        .abandon(4)
        .expect("the foreign seat leaves the meet");
    let _ = foreign
        .abandon_attested(&attested(&[(1, 1), (2, 1)]))
        .expect("the historical bound matches");
    assert_eq!(
        epochs.declare_recorded(
            d(1, 3),
            rank(),
            &foreign,
            &test_basis(&epochs, &base()),
            |_| { CandidateContentCommitment::new([7; 32]) }
        ),
        Err(EpochRefusal::DepartureRosterMismatch {
            station: 4,
            expected_member: false,
        })
    );

    assert_eq!(epochs.snapshot(), before);
    let mut identical = epochs.clone();
    let _ = identical
        .declare_recorded(
            d(1, 3),
            rank(),
            &exact,
            &test_basis(&identical, &base()),
            |_| CandidateContentCommitment::new([7; 32]),
        )
        .expect("the exact current tracker remains admissible");
}

fn assert_retained_eviction_redelivery_absorbs(
    epochs: &mut Epochs,
    declaration: Declaration,
    reference: CandidateReference,
    stability: &Stability,
) {
    let before = epochs.snapshot();
    epochs
        .deliver_recorded(
            declaration,
            reference.content(),
            stability,
            &test_basis(epochs, &base()),
        )
        .expect("a retained eviction declaration absorbs without a live round");
    assert_eq!(epochs.snapshot(), before);
}

fn assert_recorded_v3_migrates() {
    assert_eq!(
        EpochLedgerSnapshot::from_bytes(S810_RECORDED_V3_FIXTURE, snapshot_budget()),
        Err(EpochLedgerDecodeError::InvalidState(
            "a narrowed active family requires the recorded profile",
        ))
    );
    let migrated = EpochLedgerSnapshot::from_recorded_v3_bytes(
        S810_RECORDED_V3_FIXTURE,
        snapshot_budget(),
        &retained_membership(1),
    )
    .expect("authenticated membership identifies the legacy recorded profile");
    assert_eq!(migrated.profile(), crate::metis::EpochProfile::Recorded);
    let v5 = migrated.to_bytes().expect("migration emits canonical v5");
    assert_eq!(&v5[..2], [0x05, 0x01]);
    assert_eq!(
        EpochLedgerSnapshot::from_bytes(&v5, snapshot_budget()),
        Ok(migrated)
    );
}

#[test]
fn recorded_departure_voice_binds_declaration_and_restored_adoption() {
    let mut foreign_voice = Epochs::recorded(ROSTER, horizon());
    let departed = complete_departure_as(&mut foreign_voice, 2, 1, 1, 1);
    let mut stability = settled(&ROSTER, &base());
    let _ = stability
        .abandon_attested(&departed)
        .expect("the exact departure activates");
    assert_eq!(
        foreign_voice.declare_recorded(
            DECLARATION,
            rank(),
            &stability,
            &test_basis(&foreign_voice, &Cut::bottom()),
            |_| { CandidateContentCommitment::new([4; 32]) }
        ),
        Err(EpochRefusal::DepartureVoiceMismatch {
            held: 2,
            station: 1,
        })
    );

    let mut local = Epochs::recorded(ROSTER, horizon());
    let departed = complete_departure(&mut local, 1, 1);
    let mut stability = settled(&ROSTER, &base());
    let _ = stability
        .abandon_attested(&departed)
        .expect("the exact departure activates");
    let (_, reference) = local
        .declare_recorded(
            DECLARATION,
            rank(),
            &stability,
            &test_basis(&local, &Cut::bottom()),
            |_| CandidateContentCommitment::new([4; 32]),
        )
        .expect("the round belongs to the declarer");
    for station in SURVIVORS {
        stability
            .report_cut(Vouched::trust(station, &delivered()))
            .expect("the survivor is active");
        local
            .confirm_recorded(reference, &Vouched::trust(station, delivered()))
            .expect("the candidate confirms");
    }
    let snapshot = local.snapshot();
    let mut restored = Epochs::rehydrate_recorded(&snapshot, ROSTER, horizon(), |_| {
        CandidateContentCommitment::new([4; 32])
    })
    .expect("the foreign checkpoint is structurally valid");
    assert_eq!(
        restored.adopt_recorded(2, 1, &stability, &test_basis(&restored, &Cut::bottom())),
        Err(EpochRefusal::DepartureVoiceMismatch {
            held: 1,
            station: 2,
        })
    );
}

fn open_confirmed_untagged_window() -> (Epochs, Stability, CandidateReference) {
    let mut stability = settled(&ROSTER, &base());
    let mut epochs = Epochs::recorded(ROSTER, horizon());
    let (_, reference) = epochs
        .declare_recorded(
            DECLARATION,
            rank(),
            &stability,
            &test_basis(&epochs, &Cut::bottom()),
            |_| CandidateContentCommitment::new([6; 32]),
        )
        .expect("an untagged recorded window opens");
    for station in ROSTER {
        epochs
            .confirm_recorded(reference, &Vouched::trust(station, delivered()))
            .expect("the captured family confirms");
    }
    for station in ROSTER {
        stability
            .report_cut(Vouched::trust(station, &delivered()))
            .expect("the live family advances");
    }
    (epochs, stability, reference)
}

#[test]
fn recorded_window_refuses_attestation_changes_before_latch() {
    let (mut epochs, mut stability, _) = open_confirmed_untagged_window();
    let departed = attested(&[(1, 1), (2, 1)]);
    let _ = stability
        .abandon_attested(&departed)
        .expect("the independent tracker accepts the departure");

    let mut unopened = Epochs::recorded(ROSTER, horizon());
    assert_eq!(
        unopened.declare_recorded(
            d(1, 3),
            rank(),
            &stability,
            &test_basis(&unopened, &Cut::bottom()),
            |_| { CandidateContentCommitment::new([6; 32]) }
        ),
        Err(EpochRefusal::DepartureSubstitutionMismatch {
            station: GONE,
            expected: None,
            attested: Some(1),
        })
    );

    assert_eq!(
        epochs.adopt_recorded(1, 2, &stability, &test_basis(&epochs, &Cut::bottom())),
        Err(EpochRefusal::DepartureSubstitutionMismatch {
            station: GONE,
            expected: None,
            attested: Some(1),
        })
    );
    assert!(epochs.fixed().is_none());
    assert!(!epochs.adopted());
}

#[test]
fn recorded_window_refuses_attestation_changes_after_latch() {
    let (mut epochs, mut stability, _) = open_confirmed_untagged_window();
    assert!(
        epochs
            .try_seal_recorded(&stability, &test_basis(&epochs, &Cut::bottom()))
            .is_none()
    );
    assert!(epochs.fixed().is_some());

    let departed = attested(&[(1, 1), (2, 1)]);
    let _ = stability
        .abandon_attested(&departed)
        .expect("the independent tracker accepts the departure");
    assert_eq!(
        epochs.adopt_recorded(1, 2, &stability, &test_basis(&epochs, &Cut::bottom())),
        Err(EpochRefusal::DepartureSubstitutionMismatch {
            station: GONE,
            expected: None,
            attested: Some(1),
        })
    );
    assert!(!epochs.adopted());
}

#[test]
fn recorded_window_defers_attestation_changes_after_adoption() {
    let (mut epochs, mut stability, _) = open_confirmed_untagged_window();
    let _ = epochs
        .adopt_recorded(1, 2, &stability, &test_basis(&epochs, &Cut::bottom()))
        .expect("the unchanged substitution permits adoption");
    assert!(epochs.adopted());

    let departed = attested(&[(1, 1), (2, 1)]);
    let _ = stability
        .abandon_attested(&departed)
        .expect("the independent tracker accepts the departure");
    let before = epochs.snapshot();
    assert!(
        epochs
            .try_seal_recorded(&stability, &test_basis(&epochs, &Cut::bottom()))
            .is_none()
    );
    assert_eq!(epochs.snapshot(), before);
}

#[test]
fn recorded_window_refuses_bare_family_drift() {
    let (mut epochs, mut stability, _) = open_confirmed_untagged_window();
    let _ = stability
        .abandon(GONE)
        .expect("the independent tracker narrows without an attestation");

    assert_eq!(
        epochs.adopt_recorded(1, 2, &stability, &test_basis(&epochs, &Cut::bottom())),
        Err(EpochRefusal::DepartureFamilyMismatch {
            station: GONE,
            expected_surviving: true,
            surviving: false,
        })
    );
    let before = epochs.snapshot();
    assert!(
        epochs
            .try_seal_recorded(&stability, &test_basis(&epochs, &Cut::bottom()))
            .is_none()
    );
    assert_eq!(epochs.snapshot(), before);
}

#[test]
fn recorded_profile_refuses_downgrade_and_incomplete_departures() {
    let stability = settled(&ROSTER, &base());
    let mut recorded = Epochs::recorded(ROSTER, horizon());
    assert!(matches!(
        recorded.declare(DECLARATION, rank(), &stability, &Cut::bottom()),
        Err(EpochRefusal::ProfileMismatch { .. })
    ));

    recorded
        .open_departure(GONE, 1)
        .expect("the round opens between windows");
    let plain = Epochs::new(ROSTER, horizon())
        .declare(DECLARATION, rank(), &stability, &Cut::bottom())
        .expect("the peer declaration is untagged");
    assert_eq!(
        recorded.deliver_recorded(
            plain,
            CandidateContentCommitment::new([1; 32]),
            &stability,
            &test_basis(&recorded, &Cut::bottom())
        ),
        Err(EpochRefusal::DepartureIncomplete { station: GONE })
    );
    assert_eq!(
        recorded
            .declare_recorded(
                DECLARATION,
                rank(),
                &stability,
                &test_basis(&recorded, &Cut::bottom()),
                |_| { CandidateContentCommitment::new([1; 32]) }
            )
            .unwrap_err(),
        EpochRefusal::DepartureIncomplete { station: GONE }
    );
    let frame = recorded.snapshot().to_bytes().expect("v5 snapshot encodes");
    assert_eq!(&frame[..2], [0x05, 0x01]);
    let snapshot =
        EpochLedgerSnapshot::from_bytes(&frame, EpochLedgerDecodeBudget::new(8, 8, 8, 32, 32))
            .expect("the refused delivery left a restorable round");
    let restored = Epochs::rehydrate_recorded(&snapshot, ROSTER, horizon(), |_| {
        CandidateContentCommitment::new([1; 32])
    })
    .expect("the explicit recorded profile restores");
    assert_eq!(restored, recorded);

    let mut held = Epochs::recorded(ROSTER, horizon());
    let departed = complete_departure(&mut held, 1, 1);
    let mut narrowed = settled(&ROSTER, &base());
    let _ = narrowed
        .abandon_attested(&departed)
        .expect("the exact round narrows the tracker");
    let plain = Epochs::new(ROSTER, horizon())
        .declare(DECLARATION, rank(), &stability, &Cut::bottom())
        .expect("the crash-only declaration is untagged");
    assert_eq!(
        held.deliver_recorded(
            plain,
            CandidateContentCommitment::new([3; 32]),
            &narrowed,
            &test_basis(&held, &Cut::bottom())
        ),
        Err(EpochRefusal::EvictionRequired {
            held: RecordedEviction::from_departed(&departed),
        })
    );
}

#[test]
fn crash_only_delivery_refuses_recorded_eviction_without_mutation() {
    let mut source = Epochs::recorded(ROSTER, horizon());
    let departed = complete_departure(&mut source, 1, 1);
    let mut narrowed = settled(&ROSTER, &base());
    let _ = narrowed
        .abandon_attested(&departed)
        .expect("the exact departure activates");
    let (declaration, _) = source
        .declare_recorded(
            DECLARATION,
            rank(),
            &narrowed,
            &test_basis(&source, &Cut::bottom()),
            |_| CandidateContentCommitment::new([8; 32]),
        )
        .expect("the recorded peer mints an eviction declaration");

    let mut crash_only = Epochs::new(ROSTER, horizon());
    let before = crash_only.snapshot();
    assert_eq!(
        crash_only.deliver(declaration, &narrowed, &Cut::bottom()),
        Err(EpochRefusal::ProfileMismatch {
            configured: crate::metis::EpochProfile::CrashOnly,
            required: crate::metis::EpochProfile::Recorded,
        })
    );
    assert_eq!(crash_only.snapshot(), before);

    let frame = before.to_bytes().expect("the unchanged checkpoint encodes");
    assert_eq!(
        EpochLedgerSnapshot::from_bytes(&frame, snapshot_budget()),
        Ok(before)
    );
}

#[test]
fn recorded_untagged_window_preserves_its_profile_across_recovery() {
    let stability = settled(&ROSTER, &base());
    let mut epochs = Epochs::recorded(ROSTER, horizon());
    let _ = epochs
        .declare_recorded(
            DECLARATION,
            rank(),
            &stability,
            &test_basis(&epochs, &Cut::bottom()),
            |_| CandidateContentCommitment::new([2; 32]),
        )
        .expect("an untagged window opens without a departure");
    assert!(matches!(
        epochs.open_departure(GONE, 1),
        Err(crate::metis::EpochDepartureError::WindowOpen { .. })
    ));
    let frame = epochs
        .snapshot()
        .to_bytes()
        .expect("the profile is explicit without a membership act");
    assert_eq!(&frame[..2], [0x05, 0x01]);
    let ambiguous_v3 = legacy_v3(frame.clone());
    assert_eq!(
        EpochLedgerSnapshot::from_recorded_v3_bytes(
            &ambiguous_v3,
            EpochLedgerDecodeBudget::new(8, 8, 8, 32, 32),
            &RetainedMembership::try_new(ROSTER, ROSTER, [])
                .expect("the full family has no departures"),
        ),
        Err(EpochLedgerDecodeError::InvalidState(
            "recorded migration requires narrowed quiescent v3 or recorded v4 input",
        ))
    );
    let mut bad_profile = frame.clone();
    bad_profile[1] = 0x7f;
    assert_eq!(
        EpochLedgerSnapshot::from_bytes(
            &bad_profile,
            EpochLedgerDecodeBudget::new(8, 8, 8, 32, 32),
        ),
        Err(EpochLedgerDecodeError::BadTag {
            field: "protocol profile",
            tag: 0x7f,
        })
    );
    let snapshot =
        EpochLedgerSnapshot::from_bytes(&frame, EpochLedgerDecodeBudget::new(8, 8, 8, 32, 32))
            .expect("the explicit profile decodes");
    assert_eq!(snapshot.profile(), crate::metis::EpochProfile::Recorded);
    assert_eq!(
        Epochs::rehydrate_crash_only(&snapshot, ROSTER, horizon()),
        Err(crate::metis::EpochLedgerRehydrateError::ProfileMismatch {
            checkpoint: crate::metis::EpochProfile::Recorded,
            configured: crate::metis::EpochProfile::CrashOnly,
        })
    );
    let restored = Epochs::rehydrate_recorded(&snapshot, ROSTER, horizon(), |_| {
        CandidateContentCommitment::new([2; 32])
    })
    .expect("the recorded door preserves the untagged window profile");
    assert_eq!(restored, epochs);
}

#[test]
fn recorded_v3_migration_refuses_an_open_pre_profile_window() {
    let mut epochs = Epochs::recorded(ROSTER, horizon());
    let mut stability = seal_recorded_eviction(&mut epochs);
    let next_declaration = d(1, 3);
    let next_delivered = Cut::from_witnessed(vector(&[(1, 3), (2, 1), (3, 1)]));
    let (_, reference) = epochs
        .declare_recorded(
            next_declaration,
            Kairos::new(3, 0, 1, 0u16),
            &stability,
            &test_basis(&epochs, &base()),
            |_| CandidateContentCommitment::new([7; 32]),
        )
        .expect("the next untagged window opens");
    for station in SURVIVORS {
        stability
            .report_cut(Vouched::trust(station, &next_delivered))
            .expect("the survivor advances");
        epochs
            .confirm_recorded(reference, &Vouched::trust(station, next_delivered.clone()))
            .expect("the pre-profile confirmation enters");
    }
    let _ = epochs
        .adopt_recorded(1, 2, &stability, &test_basis(&epochs, &base()))
        .expect("the local pre-profile adoption enters");
    epochs
        .adopt_report_recorded(reference, &Vouched::trust(2, 2))
        .expect("the peer pre-profile adoption enters");

    let frame = legacy_v3(epochs.snapshot().to_bytes().expect("v5 snapshot encodes"));
    assert_eq!(
        EpochLedgerSnapshot::from_recorded_v3_bytes(
            &frame,
            snapshot_budget(),
            &retained_membership(1),
        ),
        Err(EpochLedgerDecodeError::InvalidState(
            "recorded migration requires narrowed quiescent v3 or recorded v4 input",
        ))
    );
}

#[test]
fn empty_recorded_machine_round_trips() {
    let epochs = Epochs::recorded([], horizon());
    let frame = epochs.snapshot().to_bytes().expect("v5 snapshot encodes");
    let snapshot = EpochLedgerSnapshot::from_bytes(&frame, snapshot_budget())
        .expect("an empty roster carries an empty family");
    let restored = Epochs::rehydrate_recorded(&snapshot, [], horizon(), |_| unreachable!())
        .expect("no candidate binding is required");
    assert_eq!(restored, epochs);

    let mut legacy_v4 = frame;
    strip_v5_departure_bounds(&mut legacy_v4);
    legacy_v4[0] = 0x04;
    let membership = RetainedMembership::try_new([], [], []).expect("empty membership is exact");
    let migrated =
        EpochLedgerSnapshot::from_recorded_v4_bytes(&legacy_v4, snapshot_budget(), &membership)
            .expect("empty recorded v4 remains migratable");
    assert_eq!(migrated, epochs.snapshot());
    assert_eq!(migrated.to_bytes().unwrap()[0], 0x05);
}

#[test]
fn recorded_recovery_validates_configuration_before_binding() {
    let stability = settled(&ROSTER, &base());
    let mut epochs = Epochs::recorded(ROSTER, horizon());
    let _ = epochs
        .declare_recorded(
            DECLARATION,
            rank(),
            &stability,
            &test_basis(&epochs, &Cut::bottom()),
            |_| CandidateContentCommitment::new([2; 32]),
        )
        .expect("a candidate requires rebinding");
    let snapshot = epochs.snapshot();
    let calls = core::cell::Cell::new(0);
    let mut bind = |_: &crate::metis::Declaration| {
        calls.set(calls.get() + 1);
        CandidateContentCommitment::new([2; 32])
    };
    assert_eq!(
        Epochs::rehydrate_recorded(&snapshot, [1, 2], horizon(), &mut bind),
        Err(crate::metis::EpochLedgerRehydrateError::RosterMismatch)
    );
    assert_eq!(calls.get(), 0);
    assert!(matches!(
        Epochs::rehydrate_recorded(
            &snapshot,
            ROSTER,
            core::num::NonZeroUsize::new(3).expect("positive"),
            &mut bind,
        ),
        Err(crate::metis::EpochLedgerRehydrateError::HorizonMismatch { .. })
    ));
    assert_eq!(calls.get(), 0);
}

#[test]
fn recorded_candidate_entry_requires_the_exact_machine_held_departure() {
    let mut low = Epochs::recorded(ROSTER, horizon());
    let departed = complete_departure(&mut low, 1, 1);
    let mut stability = settled(&ROSTER, &base());
    assert!(matches!(
        low.declare_recorded(
            DECLARATION,
            rank(),
            &stability,
            &test_basis(&low, &Cut::bottom()),
            |_| { CandidateContentCommitment::new([7; 32]) }
        ),
        Err(EpochRefusal::DepartureNotActivated { attested: None, .. })
    ));
    let _ = stability
        .abandon_attested(&departed)
        .expect("the departure leaves survivors");

    let (declaration, reference) = low
        .declare_recorded(
            DECLARATION,
            rank(),
            &stability,
            &test_basis(&low, &Cut::bottom()),
            |_| CandidateContentCommitment::new([7; 32]),
        )
        .expect("the exact completed round rides");
    assert_eq!(
        declaration.eviction(),
        Some(RecordedEviction::from_departed(&departed))
    );

    let wrong = CandidateReference::new(
        reference.address(),
        CandidateContentCommitment::new([8; 32]),
    );
    assert!(matches!(
        low.confirm_recorded(wrong, &Vouched::trust(1, delivered())),
        Err(EpochRefusal::CandidateContentMismatch { .. })
    ));
    let unknown = CandidateReference::new(
        EpochAddress::try_from_parts(1, (2, 9)).expect("the address is valid"),
        reference.content(),
    );
    assert_eq!(
        low.confirm_recorded(unknown, &Vouched::trust(2, delivered())),
        Err(EpochRefusal::AddressMiss {
            epoch: unknown.address(),
            dot: RawDot::new(2, 0),
        })
    );
    assert_eq!(
        low.adopt_report_recorded(unknown, &Vouched::trust(2, 7)),
        Err(EpochRefusal::AddressMiss {
            epoch: unknown.address(),
            dot: RawDot::new(2, 7),
        })
    );

    let mut high = Epochs::recorded(ROSTER, horizon());
    let high_departed = complete_departure(&mut high, 1, 2);
    let mut high_stability = settled(&ROSTER, &base());
    let _ = high_stability
        .abandon_attested(&high_departed)
        .expect("the departure leaves survivors");
    assert!(matches!(
        high.deliver_recorded(declaration, reference.content(), &high_stability, &test_basis(&high, &Cut::bottom())),
        Err(EpochRefusal::EvictionMismatch { offered, held })
            if offered.bound() == 1 && held.bound() == 2
    ));
}

#[test]
fn recorded_substitution_seals_and_survives_checkpoint_round_trip() {
    let mut epochs = Epochs::recorded(ROSTER, horizon());
    let basis = EpochBasis::founding();
    let departed = complete_departure(&mut epochs, 1, 1);
    epochs
        .fold_departure(&Vouched::trust(2, 9))
        .expect("late evidence absorbs after seal");
    assert_eq!(
        epochs.fold_departure(&Vouched::trust(1, 9)),
        Err(crate::metis::EpochDepartureError::Departure(
            DepartureRefusal::Impersonated { station: 1 },
        ))
    );
    assert_eq!(
        epochs.fold_departure(&Vouched::trust(4, 9)),
        Err(crate::metis::EpochDepartureError::Departure(
            DepartureRefusal::UnknownStation { station: 4 },
        ))
    );
    assert_eq!(
        epochs.departure().and_then(Departure::sealed),
        Some(&departed)
    );
    let mut stability = settled(&ROSTER, &base());
    let _ = stability
        .abandon_attested(&departed)
        .expect("the tracker ranges over the survivors");
    let (declaration, reference) = epochs
        .declare_recorded(DECLARATION, rank(), &stability, &basis, |_| {
            CandidateContentCommitment::new([9; 32])
        })
        .expect("the completed departure opens the window");

    for station in SURVIVORS {
        stability
            .report_cut(Vouched::trust(station, &delivered()))
            .expect("the survivor is active");
        epochs
            .confirm_recorded(reference, &Vouched::trust(station, delivered()))
            .expect("the report is bound to the candidate content");
    }
    let (adopted, adopted_reference) = epochs
        .adopt_recorded(1, 2, &stability, &basis)
        .expect("the declared substitution completes confirmation");
    assert_eq!(adopted.address(), declaration.address());
    assert_eq!(adopted_reference, reference);
    epochs
        .adopt_report_recorded(reference, &Vouched::trust(2, 1))
        .expect("the other survivor adopts the same content");

    let frame = epochs.snapshot().to_bytes().expect("snapshot encodes");
    assert_recorded_v3_migrates();
    let decoded =
        EpochLedgerSnapshot::from_bytes(&frame, EpochLedgerDecodeBudget::new(8, 8, 8, 32, 32))
            .expect("departure state decodes");
    for keep in 0..frame.len() {
        assert!(
            EpochLedgerSnapshot::from_bytes(
                &frame[..keep],
                EpochLedgerDecodeBudget::new(8, 8, 8, 32, 32),
            )
            .is_err(),
            "truncation at {keep} must refuse",
        );
    }
    assert_eq!(
        Epochs::rehydrate_crash_only(&decoded, ROSTER, horizon()),
        Err(crate::metis::EpochLedgerRehydrateError::ProfileMismatch {
            checkpoint: crate::metis::EpochProfile::Recorded,
            configured: crate::metis::EpochProfile::CrashOnly,
        })
    );
    let mut restored = Epochs::rehydrate_recorded(&decoded, ROSTER, horizon(), |_| {
        CandidateContentCommitment::new([9; 32])
    })
    .expect("the external profile rebinds candidate content");
    assert!(!restored.adopted());
    assert_eq!(restored.departure(), epochs.departure());

    assert!(
        restored.try_seal_recorded(&stability, &basis).is_none(),
        "recorded recovery does not restore local adoption authority"
    );
    assert_eq!(
        restored.adopt_recorded(2, 1, &stability, &basis),
        Err(EpochRefusal::DepartureVoiceMismatch {
            held: 1,
            station: 2,
        })
    );
    let _ = restored
        .adopt_recorded(1, 2, &stability, &basis)
        .expect("the departure owner re-earns adoption");

    let sealed = restored
        .try_seal_recorded(&stability, &basis)
        .expect("the restored exact substitution seals");
    assert_eq!(sealed.eviction().map(RecordedEviction::bound), Some(1));
    assert_eq!(sealed.sealed_join().get(GONE), 1);
    assert!(restored.family().eq(SURVIVORS));
    assert!(restored.roster().eq(ROSTER));
    assert!(restored.departure().is_none());
    assert_retained_eviction_redelivery_absorbs(&mut restored, declaration, reference, &stability);
}

#[test]
fn recorded_snapshot_refuses_an_untagged_window_with_an_incomplete_departure() {
    let mut epochs = Epochs::recorded(ROSTER, horizon());
    let departed = complete_departure(&mut epochs, 1, 1);
    let mut stability = settled(&ROSTER, &base());
    let _ = stability
        .abandon_attested(&departed)
        .expect("the exact departure activates");
    let _ = epochs
        .declare_recorded(
            DECLARATION,
            rank(),
            &stability,
            &test_basis(&epochs, &Cut::bottom()),
            |_| CandidateContentCommitment::new([5; 32]),
        )
        .expect("the tagged window opens");
    let mut frame = epochs.snapshot().to_bytes().expect("v3 snapshot encodes");

    let mut eviction = alloc::vec![0x01];
    eviction.extend_from_slice(&GONE.to_be_bytes());
    eviction.extend_from_slice(&1_u64.to_be_bytes());

    let mut sealed_round = alloc::vec![0x01];
    sealed_round.extend_from_slice(&GONE.to_be_bytes());
    sealed_round.extend_from_slice(&1_u32.to_be_bytes());
    sealed_round.extend_from_slice(&2_u64.to_be_bytes());
    for station in SURVIVORS {
        sealed_round.extend_from_slice(&station.to_be_bytes());
        sealed_round.push(0x01);
        sealed_round.extend_from_slice(&1_u64.to_be_bytes());
    }
    sealed_round.push(0x01);
    sealed_round.extend_from_slice(&1_u64.to_be_bytes());
    sealed_round.extend_from_slice(&eviction);
    assert!(frame.ends_with(&sealed_round));
    let departure_start = frame.len() - sealed_round.len();

    let candidate_eviction = frame[..departure_start]
        .windows(eviction.len())
        .rposition(|window| window == eviction)
        .expect("the candidate carries the same eviction");
    let _ = frame.splice(
        candidate_eviction..candidate_eviction + eviction.len(),
        [0x00],
    );
    let departure_start = frame.len() - sealed_round.len();
    frame.truncate(departure_start);

    let mut incomplete_round = alloc::vec![0x01];
    incomplete_round.extend_from_slice(&GONE.to_be_bytes());
    incomplete_round.extend_from_slice(&1_u32.to_be_bytes());
    incomplete_round.extend_from_slice(&2_u64.to_be_bytes());
    incomplete_round.extend_from_slice(&1_u32.to_be_bytes());
    incomplete_round.push(0x01);
    incomplete_round.extend_from_slice(&1_u64.to_be_bytes());
    incomplete_round.extend_from_slice(&2_u32.to_be_bytes());
    incomplete_round.push(0x00);
    incomplete_round.push(0x01);
    incomplete_round.extend_from_slice(&1_u64.to_be_bytes());
    incomplete_round.push(0x00); // no seal
    frame.extend_from_slice(&incomplete_round);

    assert_eq!(
        EpochLedgerSnapshot::from_bytes(&frame, EpochLedgerDecodeBudget::new(8, 8, 8, 32, 32),),
        Err(EpochLedgerDecodeError::InvalidState(
            "window membership act disagrees with the departure round",
        ))
    );
}

mod basis;
