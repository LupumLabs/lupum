use super::*;

/// The checkpoint door never exports past a racing attestation (the
/// sixth review round's P1): an attestation lands mid-generation without
/// disturbing any at-seal field, so an export after it would omit the
/// departure --- and a bootstrap from that checkpoint would restore the
/// evicted identity as active while every peer fences it, because an
/// epoch roster never removes a seat. The door refuses the attested
/// target and any export whose live attestation state outran the
/// journal's; the next seal re-journals the attestations and export
/// resumes.
#[test]
fn a_checkpoint_never_exports_past_a_racing_attestation() {
    let depth = horizon(4);
    let mut fleet = fleet_of(&ROSTER, depth);
    let mut fabric = Fabric::new(0xA221_700B, &ROSTER, 0);
    seal_once(&mut fabric, &mut fleet);
    admit_at(&mut fabric, &mut fleet, &ROSTER, &[4]);
    for station in ROSTER {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(0, out)
        });
    }
    fabric.drain(&mut fleet);
    let _ = act(&mut fabric, &mut fleet, 1, Replica::try_declare)
        .expect("the complete round's declarer tags");
    fabric.drain(&mut fleet);
    assert!(
        fleet[&1].joiner_checkpoint_for(4).is_some(),
        "at the widening seal the joiner's checkpoint exports"
    );

    // The fleet evicts the never-bootstrapped joiner before anyone
    // exports: the departure round completes over the incumbents, and
    // the attestation lands mid-generation.
    for station in ROSTER {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.open_departure(4, out)
        })
        .expect("a survivor proposes the joiner's empty prefix");
    }
    fabric.drain(&mut fleet);
    assert_eq!(
        fleet[&1].attested(4),
        Some(0),
        "the joiner minted nothing, so the agreed bound is bottom"
    );
    assert!(
        fleet[&1].joiner_checkpoint_for(4).is_none(),
        "no checkpoint is ever re-stamped for an attested identity"
    );
    assert!(
        fleet[&1].joiner_checkpoint_for(2).is_none(),
        "no checkpoint exports while the live attestations outrun the journal's"
    );

    // The next seal re-journals the attestation, and export resumes.
    for station in ROSTER {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(0, out)
        });
    }
    fabric.drain(&mut fleet);
    let _ = act(&mut fabric, &mut fleet, 1, Replica::try_declare)
        .expect("the narrowed fleet declares past the eviction");
    fabric.drain(&mut fleet);
    assert!(
        fleet[&1].joiner_checkpoint_for(2).is_some(),
        "the seal re-journaled the attestation and the door reopened"
    );
    assert!(
        fleet[&1].joiner_checkpoint_for(4).is_none(),
        "the evicted identity stays refused, forever"
    );
    assert_converged(&fleet);
}

/// The admit door is idempotent in the journal, not only in the machine:
/// only the open that creates the round journals its mint, and an
/// operator's retry during a stalled round re-emits the already-durable
/// word without appending it --- the bounded-record rule at the one door
/// this slice added.
#[test]
fn a_reopened_round_journals_its_endorsement_once() {
    let depth = horizon(4);
    let mut fleet = fleet_of(&ROSTER, depth);
    let mut fabric = Fabric::new(0xA221_700A, &ROSTER, 0);
    seal_once(&mut fabric, &mut fleet);

    act(&mut fabric, &mut fleet, 1, |replica, out| {
        replica.open_arrival(&[4], out)
    })
    .expect("the operator admits");
    let journaled = fleet[&1].journal_notes_len();
    for _ in 0..3 {
        act(&mut fabric, &mut fleet, 1, |replica, out| {
            replica.open_arrival(&[4], out)
        })
        .expect("the identical retry absorbs");
    }
    assert_eq!(
        fleet[&1].journal_notes_len(),
        journaled,
        "a retried open re-emits the durable word without re-journaling it"
    );
}

/// R-35 falsifier 5's partition half at fleet grade: an incumbent that
/// misses the admitting window's tail seals late into the widened family
/// by re-deriving it from the record it seals --- no membership message
/// exists to miss, so there is no wrong-family read to make. The delayed
/// adoption reports arrive, the laggard seals the identical widening
/// record, and its rebuilt trackers range over the joiner it learned
/// from the record alone.
#[test]
fn a_partition_healed_incumbent_rederives_the_widened_family() {
    let depth = horizon(4);
    let mut fleet = fleet_of(&ROSTER, depth);
    let mut fabric = Fabric::new(0xA221_7007, &ROSTER, 0);
    seal_once(&mut fabric, &mut fleet);
    admit_at(&mut fabric, &mut fleet, &ROSTER, &[4]);
    for station in ROSTER {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(0, out)
        });
    }
    fabric.drain(&mut fleet);
    let _ = act(&mut fabric, &mut fleet, 1, Replica::try_declare)
        .expect("the complete round's declarer tags");
    // Station 3 receives everything except the adoption reports, so it
    // adopts but cannot seal: the partition begins at the window's tail.
    fabric.drain_selected(&mut fleet, |dst, note| {
        dst != 3 || !matches!(note, Note::Adoption { .. })
    });
    assert_eq!(fleet[&1].generation(), 3, "the connected members sealed");
    assert_eq!(
        fleet[&3].generation(),
        2,
        "the partitioned member holds the open window"
    );

    // The tail arrives; the laggard completes the round from the same
    // agreed inputs and seals the identical record.
    fabric.drain(&mut fleet);
    assert_eq!(fleet[&3].generation(), 3, "the healed member sealed");
    assert!(fleet[&3].epochs().roster().any(|seat| seat == 4));
    assert_eq!(
        SealRecord::from_sealed(fleet[&3].epochs().newest_sealed().expect("retained")).to_bytes(),
        SealRecord::from_sealed(fleet[&1].epochs().newest_sealed().expect("retained")).to_bytes(),
        "the healed member's widening record is byte-identical"
    );
    assert_eq!(
        fleet[&3].watermark(),
        VersionVector::new(),
        "the healed member's meet ranges over the joiner it learned from the record"
    );
    assert_converged(&fleet);
}

/// PRD 0028 falsifier 4's fleet half: a declarer that tagged and crashed
/// re-derives the same tagged content under the same dot from its
/// journal --- the round from the journaled endorsements, the
/// declaration from the journaled mint --- so a crash cannot turn a
/// tagged declaration into self-equivocation.
#[test]
fn a_crashed_declarer_rederives_its_tag() {
    let depth = horizon(4);
    let mut fleet = fleet_of(&ROSTER, depth);
    let mut fabric = Fabric::new(0xA221_7008, &ROSTER, 0);
    seal_once(&mut fabric, &mut fleet);
    admit_at(&mut fabric, &mut fleet, &ROSTER, &[4]);
    for station in ROSTER {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(0, out)
        });
    }
    fabric.drain(&mut fleet);
    let _ = act(&mut fabric, &mut fleet, 1, Replica::try_declare)
        .expect("the complete round's declarer tags");
    let spoken: Vec<_> = fleet[&1]
        .epochs()
        .candidates()
        .filter(|declaration| declaration.dot().station() == 1)
        .map(|declaration| {
            (
                declaration.dot(),
                declaration.admission().cloned(),
                declaration.admission_commitment(),
            )
        })
        .collect();
    assert_eq!(spoken.len(), 1, "one tagged candidate stands");
    assert!(
        spoken[0].1.is_some(),
        "the declaration carries the boundary"
    );

    crash(&mut fleet, depth, 1);
    let rederived: Vec<_> = fleet[&1]
        .epochs()
        .candidates()
        .filter(|declaration| declaration.dot().station() == 1)
        .map(|declaration| {
            (
                declaration.dot(),
                declaration.admission().cloned(),
                declaration.admission_commitment(),
            )
        })
        .collect();
    assert_eq!(
        spoken, rederived,
        "the restored declarer re-derives the same tagged content for the same dot"
    );
    assert!(
        fleet[&1]
            .epochs()
            .arrival()
            .is_some_and(ArrivalRound::complete),
        "the journaled endorsements rebuild the complete round"
    );

    resync(&mut fabric, &fleet, 1);
    fabric.drain(&mut fleet);
    for station in ROSTER {
        assert_eq!(fleet[&station].generation(), 3);
        assert!(
            fleet[&station]
                .epochs()
                .newest_sealed()
                .is_some_and(|sealed| sealed.admission().is_some()),
            "station {station}: the admission survived the declarer's crash"
        );
    }
    assert_converged(&fleet);
}

/// The defect this slice's exhibits caught in the *shipped* S339 carry,
/// pinned as its regression: no arrival machinery is involved. An
/// attested departure used to re-declare at bottom across every
/// boundary, but the re-foundation compacts the evictee's surviving
/// elements to `1..=held` in the new base --- so the *second*
/// post-attestation seal substituted an understated coordinate into its
/// join and wedged every honest member at the consignment door
/// (`BeyondSeal` over a base dot the join did not cover). The cure is
/// `Departed::refounded` carrying the base's compacted prefix: real
/// testimony, since every survivor holds those dots through the base it
/// agrees on. This exhibit is the minimal reproduction: evict a member
/// whose element survives, then cross two boundaries.
#[test]
fn an_evictees_survivors_cross_the_second_boundary() {
    let depth = horizon(4);
    let mut fleet = fleet_of(&ROSTER, depth);
    let mut fabric = Fabric::new(0xDEAD_0001, &ROSTER, 0);
    // Every member writes (station 3's element will survive compaction),
    // then the fleet seals once.
    seal_once(&mut fabric, &mut fleet);
    // 3 falls silent; survivors evict it.
    fabric.sever(&[3]);
    for station in [1, 2] {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.abandon(3, out)
        });
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.open_departure(3, out)
        })
        .expect("a survivor proposes");
    }
    fabric.drain(&mut fleet);
    assert!(fleet[&1].attested(3).is_some());
    // First post-attestation boundary.
    for station in [1, 2] {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(0, out)
        });
    }
    fabric.drain(&mut fleet);
    let _ = act(&mut fabric, &mut fleet, 1, Replica::try_declare).expect("declares");
    fabric.drain(&mut fleet);
    assert_eq!(fleet[&1].generation(), 3, "first post-attestation seal");
    assert_eq!(
        fleet[&1].attested(3),
        Some(1),
        "the carry re-declared at the evictee's compacted base prefix"
    );
    // A restart between the boundaries: the restore path re-derives the
    // same coordinate from the restored base, so the crash changes
    // nothing about the second seal.
    crash(&mut fleet, depth, 1);
    assert_eq!(
        fleet[&1].attested(3),
        Some(1),
        "the restored attestation speaks the restored base's own prefix"
    );
    resync(&mut fabric, &fleet, 1);
    fabric.drain(&mut fleet);
    // Second boundary: the shipped-carry hazard. A carry or restore at
    // bottom understates the evictee's coordinate and wedges exactly
    // here, at every honest member's consignment door.
    for station in [1, 2] {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(0, out)
        });
    }
    fabric.drain(&mut fleet);
    let _ = act(&mut fabric, &mut fleet, 1, Replica::try_declare).expect("declares again");
    fabric.drain(&mut fleet);
    assert_eq!(fleet[&1].generation(), 4, "second post-attestation seal");
}
