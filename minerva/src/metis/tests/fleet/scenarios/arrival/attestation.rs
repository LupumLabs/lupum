use super::*;

/// PRD 0028 falsifier 7, first half, composed with falsifier 8's carry:
/// a fleet that has attested a departure still admits. The departed
/// member's window slots are substituted, not awaited; the arrival round
/// ranges over the surviving family and completes without it; and the
/// widening seal carries the attestation across at the new base's own
/// compacted prefix, re-keyed over the family the new plane opens with
/// --- the schedule that panics without the `Departed::refounded` re-key,
/// so this exhibit is that cure's fleet-grade kill.
#[test]
fn an_attested_fleet_admits_and_the_carry_crosses_the_widening_seal() {
    let depth = horizon(4);
    let mut fleet = fleet_of(&ROSTER, depth);
    let mut fabric = Fabric::new(0xA221_7003, &ROSTER, 0);
    seal_once(&mut fabric, &mut fleet);
    assert_converged(&fleet);

    // Station 3 falls silent; the survivors evict it.
    fabric.sever(&[3]);
    for station in [1, 2] {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.abandon(3, out)
        });
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.open_departure(3, out)
        })
        .expect("a survivor proposes the departed member's prefix");
    }
    fabric.drain(&mut fleet);
    for station in [1, 2] {
        assert!(
            fleet[&station].attested(3).is_some(),
            "station {station}: the departure round sealed"
        );
    }

    // The attested fleet admits: the round ranges over the survivors.
    admit_at(&mut fabric, &mut fleet, &[1, 2], &[4]);
    for station in [1, 2] {
        let round = fleet[&station].epochs().arrival().expect("a held round");
        assert!(
            round.family().eq([1u32, 2]),
            "station {station}: the family is the surviving members, no substitution"
        );
    }

    for station in [1, 2] {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(0, out)
        });
    }
    fabric.drain(&mut fleet);
    let _ =
        act(&mut fabric, &mut fleet, 1, Replica::try_declare).expect("the surviving declarer tags");
    fabric.drain(&mut fleet);

    // The widening seal crossed with the attestation carried: the exact
    // schedule that refuses `FamilyMismatch` at the tracker rebuild
    // without the re-key.
    let frames: Vec<Vec<u8>> = [1u32, 2]
        .iter()
        .map(|station| {
            let replica = &fleet[station];
            assert_eq!(replica.generation(), 3);
            SealRecord::from_sealed(
                replica
                    .epochs()
                    .newest_sealed()
                    .expect("the widening record is retained"),
            )
            .to_bytes()
            .expect("the bounded fleet seal is v1-encodable")
        })
        .collect();
    assert_eq!(frames[0], frames[1], "one record, byte-identical");
    for station in [1, 2] {
        let replica = &fleet[&station];
        assert!(replica.epochs().roster().any(|seat| seat == 4));
        assert_eq!(
            replica.attested(3),
            Some(1),
            "station {station}: the attestation re-declared over the widened family, at the \
             compacted prefix the new base carries for the evictee"
        );
    }

    // The restore keeps the provenance: an incumbent that crashes after
    // the widening seal reconstructs the attestation from its checkpoint,
    // and the not-yet-bootstrapped joiner's word is coverage, never
    // possession --- derived from the newest record's own admission, the
    // one set of members whose first seal is still ahead of them. A
    // restore that refabricated the joiner's possession would let the
    // incumbents abandon every actual holder while an offline joiner's
    // entry serves the bound (the fourth review round's P1).
    crash(&mut fleet, depth, 1);
    assert_eq!(
        fleet[&1].attested_proposal(3, 4),
        Some(0),
        "the restored attestation claims no possession for the unbootstrapped joiner"
    );
    assert_eq!(
        fleet[&1].attested_proposal(3, 2),
        Some(1),
        "the restored attestation carries a holder's base prefix"
    );
    resync(&mut fabric, &fleet, 1);
    fabric.drain(&mut fleet);

    // The departed member never returns; the widened fleet completes
    // without it.
    let _ = fleet.remove(&3);
    install_admitted_joiner(&mut fabric, &mut fleet, 4, depth);
    let _ = act(&mut fabric, &mut fleet, 4, |replica, out| {
        replica.insert_visible(0, out)
    });
    fabric.drain(&mut fleet);
    let _ = act(&mut fabric, &mut fleet, 2, Replica::try_declare)
        .expect("the widened fleet declares its next boundary");
    fabric.drain(&mut fleet);
    assert_converged(&fleet);
}

/// PRD 0028 falsifier 7, second half, at fleet grade: a departure
/// attestation applied at one honest replica while the tagged window is
/// open --- and never at another --- moves no byte of either record. The
/// admission rides the winner and the join is value-forced (R-86), so
/// the attested fold's substituted slot and the unattested folds' spoken
/// word agree, and the records agree bit for bit. The unit pin drives
/// the machine; this drives the whole recipe, with the departing member
/// live and honest in every round.
#[test]
fn a_racing_attestation_cannot_split_the_widening_record() {
    let depth = horizon(4);
    let mut fleet = fleet_of(&ROSTER, depth);
    let mut fabric = Fabric::new(0xA221_7004, &ROSTER, 0);
    seal_once(&mut fabric, &mut fleet);
    admit_at(&mut fabric, &mut fleet, &ROSTER, &[4]);

    // Station 3 is being evicted but is still live and honest: its
    // spoken words are in every round. The survivors' proposals are
    // minted now and held in flight; nothing of station 3's is minted
    // after the proposals, so the agreed bound and its spoken counter
    // name one coordinate (R-86's forcing, arranged honestly).
    for station in [1, 2] {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.open_departure(3, out)
        })
        .expect("a survivor proposes");
    }

    for station in [1, 2] {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(0, out)
        });
    }
    // Everything but the departure proposals and the adoption reports
    // flows: the fleet reaches open, adopted, unsealed windows.
    fabric.drain_selected(&mut fleet, |_, note| {
        !matches!(note, Note::Depart { .. } | Note::Adoption { .. })
    });
    let _ = act(&mut fabric, &mut fleet, 1, Replica::try_declare)
        .expect("the complete round's declarer tags");
    fabric.drain_selected(&mut fleet, |_, note| {
        !matches!(note, Note::Depart { .. } | Note::Adoption { .. })
    });
    for station in ROSTER {
        assert!(
            fleet[&station].adopted(),
            "station {station}: the window is open and adopted"
        );
    }

    // The race: station 2's proposal reaches station 1 mid-window, so 1
    // attests and its seal substitutes station 3's slots. Stations 2 and
    // 3 never see an attestation this generation.
    fabric.drain_selected(&mut fleet, |dst, note| {
        dst == 1 && matches!(note, Note::Depart { .. })
    });
    assert!(
        fleet[&1].attested(3).is_some(),
        "the attestation landed mid-window at station 1"
    );
    assert!(fleet[&2].attested(3).is_none());

    // Release the adoption reports: every window seals. Only then may the
    // leftover proposal travel, reaching station 2 after its seal, where
    // a sealed generation's proposal is void.
    fabric.drain_selected(&mut fleet, |_, note| matches!(note, Note::Adoption { .. }));
    fabric.drain(&mut fleet);
    let frames: Vec<Vec<u8>> = ROSTER
        .iter()
        .map(|station| {
            let replica = &fleet[station];
            assert_eq!(replica.generation(), 3);
            SealRecord::from_sealed(
                replica
                    .epochs()
                    .newest_sealed()
                    .expect("the widening record is retained"),
            )
            .to_bytes()
            .expect("the bounded fleet seal is v1-encodable")
        })
        .collect();
    assert_eq!(
        frames[0], frames[1],
        "the attested and unattested folds seal one record"
    );
    assert_eq!(frames[1], frames[2]);
    assert!(
        fleet[&2].attested(3).is_none(),
        "station 2 sealed without ever applying the attestation"
    );
    for station in ROSTER {
        let sealed_admission = fleet[&station]
            .epochs()
            .newest_sealed()
            .and_then(|sealed| sealed.admission().cloned())
            .expect("the admission rode the winner at every member");
        assert!(sealed_admission.admits(4));
    }
}

/// PRD 0028 falsifier 7, third half: a departure attestation landing
/// while an arrival round is open freezes that round permanently --- the
/// delayed word is refused at the folding door, the tag license never
/// fires, and the window seals plain. The arrival re-agrees over the new
/// base with the surviving family and costs exactly one boundary: no
/// stall, no partial admission, no round surviving its base.
#[test]
fn a_racing_attestation_freezes_the_round_and_the_arrival_pays_one_boundary() {
    let depth = horizon(4);
    let mut fleet = fleet_of(&ROSTER, depth);
    let mut fabric = Fabric::new(0xA221_7005, &ROSTER, 0);
    seal_once(&mut fabric, &mut fleet);

    // Station 3 endorses --- its word is minted and in flight --- and the
    // survivors open their rounds. 3's word is withheld while their
    // departure round completes, so the attestation lands first.
    act(&mut fabric, &mut fleet, 3, |replica, out| {
        replica.open_arrival(&[4], out)
    })
    .expect("the departing member's own admission is honest");
    for station in [1, 2] {
        act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.open_arrival(&[4], out)
        })
        .expect("an incumbent admits");
    }
    fabric.drain_selected(&mut fleet, |_, note| {
        !matches!(note, Note::Endorse { by: 3, .. })
    });
    for station in [1, 2] {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.abandon(3, out)
        });
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.open_departure(3, out)
        })
        .expect("a survivor proposes");
    }
    fabric.drain_selected(&mut fleet, |dst, note| {
        dst != 3 && matches!(note, Note::Depart { .. })
    });
    for station in [1, 2] {
        assert!(fleet[&station].attested(3).is_some());
    }

    // The delayed word arrives and is refused: the freeze is enforced.
    fabric.drain_selected(&mut fleet, |_, note| matches!(note, Note::Endorse { .. }));
    for station in [1, 2] {
        let round = fleet[&station]
            .epochs()
            .arrival()
            .expect("the frozen round");
        assert!(
            !round.complete() && round.pending().eq([3u32]),
            "station {station}: the frozen slot never fills"
        );
    }

    // The window seals plain; the arrival cost itself the boundary.
    for station in [1, 2] {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(0, out)
        });
    }
    fabric.drain_selected(&mut fleet, |dst, _| dst != 3);
    let _ = act(&mut fabric, &mut fleet, 1, Replica::try_declare)
        .expect("the fleet declares plain past the frozen round");
    fabric.drain_selected(&mut fleet, |dst, _| dst != 3);
    for station in [1, 2] {
        let replica = &fleet[&station];
        assert_eq!(replica.generation(), 3);
        assert!(
            replica
                .epochs()
                .newest_sealed()
                .is_some_and(|sealed| sealed.admission().is_none()),
            "station {station}: the plain seal carries no admission"
        );
        assert!(
            replica.epochs().arrival().is_none(),
            "station {station}: the plain seal superseded the frozen round"
        );
    }

    // The re-agreement over the new base: the surviving family completes
    // without the attested member, the winner tags, and the admission
    // rides one boundary later than it hoped.
    fabric.sever(&[3]);
    let _ = fleet.remove(&3);
    admit_at(&mut fabric, &mut fleet, &[1, 2], &[4]);
    for station in [1, 2] {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(0, out)
        });
    }
    fabric.drain(&mut fleet);
    let _ = act(&mut fabric, &mut fleet, 2, Replica::try_declare)
        .expect("the surviving declarer tags over the new base");
    fabric.drain(&mut fleet);
    for station in [1, 2] {
        let replica = &fleet[&station];
        assert_eq!(replica.generation(), 4);
        assert!(
            replica
                .epochs()
                .newest_sealed()
                .is_some_and(|sealed| sealed.admission().is_some()),
            "station {station}: the re-agreed admission rode the next winner"
        );
        assert!(replica.epochs().roster().any(|seat| seat == 4));
    }
    assert_converged(&fleet);
}
