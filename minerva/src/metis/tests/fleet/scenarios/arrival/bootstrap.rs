use super::*;

/// The headline carriage: three incumbents admit station 4, the winner
/// carries the boundary, the seal widens the roster, and the joiner
/// bootstraps from a re-stamped checkpoint, mints from bottom, and
/// co-seals the next window.
///
/// R-35 falsifier 6 (join-during-window) is discharged at the sealed
/// join: the admitting window's record carries no station-4 entry, so the
/// joiner counted nothing toward the minima of the window that admitted
/// it --- membership starts at the successor generation, by construction
/// rather than by staging rule. The delayed cross-epoch replay (the
/// strengthened half of falsifier 5) rides the tail: a pre-admission
/// old-plane note replayed at the joiner reads against the retained
/// record of its own generation and teaches nothing.
#[test]
fn an_admitted_joiner_bootstraps_at_bottom_and_co_seals() {
    let depth = horizon(4);
    let mut fleet = fleet_of(&ROSTER, depth);
    let mut fabric = Fabric::new(0xA221_7001, &ROSTER, 8);
    seal_once(&mut fabric, &mut fleet);
    assert_converged(&fleet);

    admit_at(&mut fabric, &mut fleet, &ROSTER, &[4]);

    // Window traffic, and one pre-admission note kept for the replay tail.
    let mut replay = None;
    for station in ROSTER {
        let replica = fleet.get_mut(&station).expect("roster member");
        let mut outbox = Vec::new();
        let _ = replica.insert_visible(0, &mut outbox);
        let _ = replay.get_or_insert_with(|| {
            outbox
                .iter()
                .find(|note| matches!(note, Note::Old { .. }))
                .cloned()
                .expect("an insert emits old-addressed traffic")
        });
        fabric.post(station, outbox);
    }
    fabric.drain(&mut fleet);

    let _ = act(&mut fabric, &mut fleet, 1, Replica::try_declare)
        .expect("the complete round's declarer tags");
    fabric.drain(&mut fleet);

    for station in ROSTER {
        let replica = &fleet[&station];
        assert_eq!(replica.generation(), 3, "the admitting window sealed");
        let sealed = replica
            .epochs()
            .newest_sealed()
            .expect("the widening record is retained");
        let admission = sealed
            .admission()
            .expect("the record carries what its winner declared");
        assert!(admission.admits(4));
        assert_eq!(
            sealed.sealed_join().get(4),
            0,
            "station {station}: the joiner counted nothing toward the admitting window's minima"
        );
        assert!(
            replica.epochs().roster().any(|seat| seat == 4),
            "station {station}: the roster widened at the seal"
        );
        assert_eq!(
            replica.watermark(),
            VersionVector::new(),
            "station {station}: the meet ranges over the joiner's bottom slot from this seal on"
        );
        assert!(
            replica.epochs().arrival().is_none(),
            "station {station}: the seal consumed the round"
        );
    }

    install_admitted_joiner(&mut fabric, &mut fleet, 4, depth);

    // The allocator answer: the joiner's plane coordinate is bottom, so
    // its first mint is exactly `(4, 1)` --- a re-stamp that carried the
    // exporter's counter would open the sequence at a gap no floor could
    // ever close.
    let dot = act(&mut fabric, &mut fleet, 4, |replica, out| {
        replica.insert_visible(0, out)
    });
    assert_eq!(dot, d(4, 1), "the admitted joiner mints from bottom");
    fabric.drain(&mut fleet);

    let _ = act(&mut fabric, &mut fleet, 4, Replica::try_declare)
        .expect("the admitted joiner declares the next boundary");
    fabric.drain(&mut fleet);
    assert_converged(&fleet);
    for replica in fleet.values() {
        assert_eq!(
            replica.generation(),
            4,
            "the joiner co-sealed the next window"
        );
    }

    // The delayed cross-epoch replay, delivered straight to the joiner: a
    // generation-2 note from before the admission. The recognizer answers
    // from the retained record of that generation --- the per-generation
    // roster the lineage proved --- and the machine state does not move.
    let replay = replay.expect("captured pre-admission traffic");
    let before = fleet[&4].epochs().clone();
    let mut discard = Vec::new();
    fleet
        .get_mut(&4)
        .expect("the joiner is installed")
        .handle(&replay, &mut discard);
    assert_eq!(
        &before,
        fleet[&4].epochs(),
        "a pre-admission replay reads as a duplicate and teaches nothing"
    );
}

/// The R-87 question answered by exhibit: retirement evidence widens with
/// the roster. After the admitting seal the meet ranges over the joiner,
/// so an incumbent's condense waits for the joiner's acknowledgement ---
/// a tracker left narrow would have licensed the excision while the
/// joiner could still anchor through the removed dot, which is the
/// unrecoverable direction (R-41's strand). Widening merely stalls
/// reclamation until the word arrives: the safe direction, priced and
/// then released.
#[test]
fn retirement_evidence_widens_with_the_roster() {
    let depth = horizon(4);
    let mut fleet = fleet_of(&ROSTER, depth);
    let mut fabric = Fabric::new(0xA221_7002, &ROSTER, 0);
    seal_once(&mut fabric, &mut fleet);
    admit_at(&mut fabric, &mut fleet, &ROSTER, &[4]);
    seal_once(&mut fabric, &mut fleet);
    install_admitted_joiner(&mut fabric, &mut fleet, 4, depth);

    // Fresh element, everywhere --- the joiner included.
    let _ = act(&mut fabric, &mut fleet, 2, |replica, out| {
        replica.insert_visible(0, out)
    });
    fabric.drain(&mut fleet);

    // The joiner goes quiet; the incumbents delete and acknowledge.
    fabric.sever(&[4]);
    let deleted = act(&mut fabric, &mut fleet, 1, |replica, out| {
        replica.delete_visible(0, out)
    });
    assert!(deleted.is_some(), "the plane has an element to delete");
    fabric.drain(&mut fleet);
    assert_eq!(
        condense_at(&mut fleet, 1),
        0,
        "the widened meet waits on the joiner's acknowledgement"
    );

    // The word arrives; the meet completes; the excision fires.
    fabric.heal();
    fabric.drain(&mut fleet);
    assert_eq!(
        condense_at(&mut fleet, 1),
        1,
        "the complete widened meet licenses the excision"
    );
    for station in [2, 3, 4] {
        assert_eq!(condense_at(&mut fleet, station), 1);
    }
    assert_converged(&fleet);
}
