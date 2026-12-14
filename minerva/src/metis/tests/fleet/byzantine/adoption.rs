use super::*;

/// The control: one voice, one truth, one record.
#[test]
fn an_honest_round_seals_one_record() {
    let (first, sealed_first) = round(1, 2, LIAR_TRUTH);
    let (second, sealed_second) = round(2, 1, LIAR_TRUTH);

    assert_eq!(
        sealed_first, sealed_second,
        "honest members seal the same record"
    );
    let sealed = sealed_first.expect("the round seals");
    assert_eq!(
        sealed.sealed_join().get(LIAR),
        LIAR_TRUTH,
        "the join carries the liar's honest counter"
    );
    for machine in [&first, &second] {
        assert_eq!(
            machine.recognize(address(), liar_dot(LIAR_TRUTH)),
            Ok(()),
            "both grant the duplicate verdict for a covered dot"
        );
    }
}

/// Overstating the adoption counter to one peer **fails closed**: the victim
/// never seals.
///
/// The inflated join must clear `try_seal`'s `join <= watermark` gate, and
/// the watermark is held down by the liar's own *honest* stability reports,
/// which it did not inflate. So the lie defeats itself: the window wedges
/// open exactly as a silent member wedges it, and repair cures it. This is
/// the direction that needs no defending.
#[test]
fn an_overstated_adoption_wedges_the_window() {
    let (_, honest) = round(1, 2, LIAR_TRUTH);
    let (victim, overstated) = round(2, 1, LIAR_TRUTH + 4);

    assert!(honest.is_some(), "the undeceived member seals");
    assert!(
        overstated.is_none(),
        "an overstated join cannot clear the watermark, so nothing seals"
    );
    assert_eq!(
        victim.recognize(address(), liar_dot(LIAR_TRUTH)),
        Err(EpochRefusal::WindowOpen { open: address() }),
        "the victim's window is still open: wedged, not diverged"
    );
}

/// Understating the adoption counter to one peer **diverges the seal
/// record**, and nothing at the seal catches it.
///
/// A smaller join trivially satisfies `join <= watermark`, so the victim
/// seals a record its peers do not hold. The two honest members then answer
/// the duplicate contract differently for the same dot. This is the crack,
/// and it is in the artifact Alma's certificate binds over rather than in
/// the document plane.
#[test]
fn an_understated_adoption_diverges_the_seal_record() {
    let (honest, sealed_honest) = round(1, 2, LIAR_TRUTH);
    let (victim, sealed_victim) = round(2, 1, LIAR_TRUTH - 1);

    let sealed_honest = sealed_honest.expect("the undeceived member seals");
    let sealed_victim = sealed_victim.expect("the understated join seals too: nothing refuses it");
    assert_ne!(
        sealed_honest, sealed_victim,
        "one voice saying two things splits the sealed record"
    );
    assert_eq!(sealed_honest.sealed_join().get(LIAR), LIAR_TRUTH);
    assert_eq!(
        sealed_victim.sealed_join().get(LIAR),
        LIAR_TRUTH - 1,
        "the victim's join carries the counter it was told"
    );
    assert_eq!(
        sealed_honest.declaration(),
        sealed_victim.declaration(),
        "the winner still agrees: the split is in the join, not the choice"
    );

    // The duplicate contract (R6) splits with it: the same old-addressed dot
    // absorbs at one honest member and is refused as a violation at the
    // other. This is the R-82 recognizer hole reached by equivocation rather
    // than by a trimmed proof, and it does not heal by sealing forward.
    assert_eq!(honest.recognize(address(), liar_dot(LIAR_TRUTH)), Ok(()));
    assert_eq!(
        victim.recognize(address(), liar_dot(LIAR_TRUTH)),
        Err(EpochRefusal::AddressMiss {
            epoch: address(),
            dot: RawDot::new(LIAR, LIAR_TRUTH),
        }),
        "the victim refuses what its peer grants"
    );
}

/// The backstop: an understated adoption reaches the document plane and is
/// **refused at the consignment door**, so an honest consumer halts instead
/// of folding a divergent base.
///
/// End-to-end through the whole shipped stack, with the lie seated in the
/// transport and the replicas composed entirely of shipped parts. The
/// refusal is the consignment's no-less-and-no-more coverage check catching
/// the shrunken join, and it is why the table's second row reads "caught one
/// door later" rather than "corrupts".
///
/// The halt is the point, and so is its lateness: the seal record had
/// already diverged and `recognize` had already split before this door said
/// no.
#[test]
fn an_understated_adoption_halts_the_consumer_at_the_consignment_door() {
    let mut fleet = fleet_of(&ROSTER, NonZeroUsize::new(2).expect("positive"));
    for replica in fleet.values_mut() {
        replica.tolerate_refusals();
    }
    let mut fabric = Fabric::new(0xB17E_0002, &ROSTER, 0);
    fabric.corrupt(
        Equivocator::within(1).speaking(LIAR, Box::new(ForkedAdoption { to: 2, delta: -1 })),
    );

    for (offset, &station) in ROSTER.iter().enumerate() {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(offset, out)
        });
    }
    fabric.drain(&mut fleet);
    let _ = act(&mut fabric, &mut fleet, 1, |replica, out| {
        replica.try_declare(out)
    })
    .expect("station 1 declares over the settled watermark");
    fabric.drain(&mut fleet);

    let halted: Vec<u32> = fleet
        .values()
        .filter(|replica| replica.halted().is_some())
        .map(Replica::id)
        .collect();
    assert!(
        !halted.is_empty(),
        "the consignment door must refuse a divergent sealed join, not fold it"
    );
    assert!(
        halted.contains(&2),
        "the deceived member is the one that halts, got {halted:?}"
    );
}

/// The fault set refuses to outgrow the budget it declares.
///
/// A harness that silently over-corrupted would produce findings outside the
/// model it cites, which is worse than no finding: every claim in the table
/// above is scoped to one voice, and this is what keeps that scope honest.
#[test]
#[should_panic(expected = "may not exceed its declared budget")]
fn the_fault_set_refuses_to_outgrow_its_budget() {
    let _ = Equivocator::within(1)
        .speaking(2, Box::new(ForkedAdoption { to: 1, delta: -1 }))
        .speaking(3, Box::new(ForkedAdoption { to: 1, delta: -1 }));
}

/// Builds the wedge: station 3 understates its adoption counter to station
/// 2 only, and the fleet runs to quiescence.
fn wedged_fleet() -> (alloc::collections::BTreeMap<u32, Replica>, Fabric) {
    let mut fleet = fleet_of(&ROSTER, NonZeroUsize::new(2).expect("positive"));
    for replica in fleet.values_mut() {
        replica.tolerate_refusals();
    }
    let mut fabric = Fabric::new(0xB17E_0002, &ROSTER, 0);
    fabric.corrupt(
        Equivocator::within(1).speaking(LIAR, Box::new(ForkedAdoption { to: 2, delta: -1 })),
    );
    for (offset, &station) in ROSTER.iter().enumerate() {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(offset, out)
        });
    }
    fabric.drain(&mut fleet);
    let _ = act(&mut fabric, &mut fleet, 1, |replica, out| {
        replica.try_declare(out)
    })
    .expect("station 1 declares over the settled watermark");
    fabric.drain(&mut fleet);
    (fleet, fabric)
}

/// The wedge is **durable**, and no shipped door recovers from it.
///
/// This is the recovery question the exposure table left open, answered. The
/// asymmetry is exactly one generation: the wedged replica's epoch ledger
/// sealed while its document plane did not follow. Two candidate recoveries
/// exist in the crate, and neither works:
///
/// * *Crash and restart* does not cure it. The equivocated adoption report
///   was fenced into the journal before the seal (the durability duty
///   requires exactly that), so the replay re-derives the identical
///   divergent seal and refuses again at the same door. Restart is the cure
///   for *lost* state, and this state is not lost, it is wrong.
/// * *Re-join through the bootstrap door* cannot start. `Replica::bootstrap`
///   composes a peer's verified lineage proof with the joiner's **own**
///   sealed checkpoint, and a wedged replica has no such checkpoint to
///   offer: `joiner_checkpoint` requires the document plane to stand
///   exactly at the seal, which is precisely the invariant the wedge broke.
///
/// So a station wedged this way stays wedged. That is fail-closed and it
/// never corrupts the fleet's document plane, but it is a *permanent*
/// liveness loss for that member, and recovering it would need a door that
/// does not exist here: adopting a peer's agreed plane while keeping one's
/// own identity and counter. Naming that door is a design question and this
/// test does not answer it; it pins that the question is real.
#[test]
fn the_wedge_is_durable_and_no_shipped_door_recovers_it() {
    let (mut fleet, mut fabric) = wedged_fleet();

    let wedged = fleet.get(&2).expect("roster member");
    assert!(wedged.halted().is_some(), "station 2 is wedged");
    assert_eq!(
        (wedged.generation(), wedged.epochs().generation()),
        (1, 2),
        "the ledger stands exactly one generation ahead of the plane"
    );
    assert!(
        wedged.joiner_checkpoint().is_none(),
        "a wedged replica cannot offer the sealed checkpoint the bootstrap door needs"
    );
    for &station in &[1u32, 3] {
        assert!(
            fleet[&station].halted().is_none(),
            "station {station} was told the truth and crossed the seal"
        );
    }

    // Restart from the durable journal: the fenced report replays and the
    // same seal is re-derived, so the wedge returns rather than clearing.
    let journal = fleet[&2].journal().clone();
    let _ = fleet.insert(
        2,
        Replica::rehydrate_tolerating_refusals(
            2,
            &ROSTER,
            NonZeroUsize::new(2).expect("positive"),
            &journal,
        ),
    );
    resync(&mut fabric, &fleet, 2);
    fabric.drain(&mut fleet);

    let restarted = fleet.get(&2).expect("roster member");
    assert!(
        restarted.halted().is_some(),
        "restart re-derives the divergent seal: the wedge is durable, not volatile"
    );
    assert_ne!(
        fleet[&1].epochs(),
        fleet[&2].epochs(),
        "the ledgers stay split across the restart"
    );
}

/// The divergent seal record **never becomes certifiable**, and that is the
/// crack closed rather than merely mapped.
///
/// The exposure table's second row is that an understated adoption counter
/// diverges the seal record and is caught one door later, at the
/// consignment. Until S335 "one door later" was a *duty stated in prose*: a
/// consumer assembling Alma's B5 checkpoint certificate read
/// `Epochs::try_seal`'s record, and nothing in the types stopped it reading
/// the one its peers reject.
///
/// [`Consigned`](crate::metis::Consigned) closes that window. The wedged
/// replica's ledger holds the divergent record --- `try_seal` retired it and
/// a seal does not roll back --- but its certifiable list does not, because
/// the only mint is the door that refused. So the two planes disagree by
/// exactly one generation, and every certifiable record the fleet holds is
/// one its peers hold too.
///
/// The wedge is still a wedge: the type does not recover the member, and
/// [`the_wedge_is_durable_and_no_shipped_door_recovers_it`] says so. What it
/// removes is the *silent* failure beside it, where a halted member's
/// divergent record reaches a certificate anyway and the quorum argument
/// weakens from "`Q` members signed *the* digest" to "*a* digest".
#[test]
fn a_divergent_seal_record_never_reaches_the_certifiable_grade() {
    let (fleet, _) = wedged_fleet();

    let wedged = fleet.get(&2).expect("roster member");
    assert!(wedged.halted().is_some(), "station 2 is wedged");

    // Non-vacuity: the divergent record really is retired in the ledger.
    let retired = wedged
        .epochs()
        .sealed()
        .next()
        .expect("the wedged member retired the divergent record");
    assert_eq!(
        retired.sealed_join().get(LIAR),
        LIAR_TRUTH - 1,
        "the retired record carries the counter the liar forked"
    );
    // The law: it is not certifiable, because the door that refused it is
    // the only door that grants the grade.
    assert_eq!(
        wedged.certified().count(),
        0,
        "the divergent record reached the certifiable grade"
    );

    // And the members that crossed hold a certifiable record, identical to
    // one another and *not* the divergent one.
    for &station in &[1u32, 3] {
        let certified: Vec<&SealedEpoch> = fleet[&station].certified().collect();
        assert_eq!(
            certified.len(),
            1,
            "station {station} accepted exactly one consignment"
        );
        assert_eq!(
            certified[0].sealed_join().get(LIAR),
            LIAR_TRUTH,
            "station {station} certified a record carrying the honest counter"
        );
    }
    assert_eq!(
        fleet[&1].certified().collect::<Vec<_>>(),
        fleet[&3].certified().collect::<Vec<_>>(),
        "the certifiable grade must agree across every member that holds it"
    );
}

/// A **composed** adversary: one station that replays a stale confirmation
/// *and* equivocates on its adoption counter, which is the simultaneity
/// Alma's B8 rung names.
///
/// The point is not a new failure mode but that the family composes and that
/// composition does not escape the fail-closed envelope: members either
/// agree or refuse, and none proceeds on a base its peers do not hold.
///
/// Note what is asserted *positively*. A first cut of this test checked
/// agreement only across the members that crossed, and under its schedule
/// nobody crossed at all, so the headline law held vacuously and the test
/// measured nothing (a review round caught it). The lesson is pinned here as
/// assertions rather than prose: this schedule must produce a real crossing
/// and a real halt, or it is not exercising the composition.
#[test]
fn a_composed_adversary_still_cannot_fold_divergent_state() {
    fn is_confirm(note: &Note) -> bool {
        matches!(note, Note::Confirm { .. })
    }

    let mut fleet = fleet_of(&ROSTER, NonZeroUsize::new(2).expect("positive"));
    for replica in fleet.values_mut() {
        replica.tolerate_refusals();
    }
    let mut fabric = Fabric::new(0xB17E_0003, &ROSTER, 0);
    fabric.corrupt(Equivocator::within(1).speaking(
        LIAR,
        Box::new(Then(
            Replaying::of(is_confirm),
            ForkedAdoption { to: 2, delta: -1 },
        )),
    ));

    for (offset, &station) in ROSTER.iter().enumerate() {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(offset, out)
        });
    }
    fabric.drain(&mut fleet);
    let _ = act(&mut fabric, &mut fleet, 1, |replica, out| {
        replica.try_declare(out)
    })
    .expect("station 1 declares over the settled watermark");
    fabric.drain(&mut fleet);

    let crossed: Vec<u32> = fleet
        .values()
        .filter(|replica| replica.halted().is_none() && replica.generation() > 1)
        .map(Replica::id)
        .collect();
    let halted: Vec<u32> = fleet
        .values()
        .filter(|replica| replica.halted().is_some())
        .map(Replica::id)
        .collect();

    // Non-vacuity first: the schedule must actually exercise both outcomes.
    assert_eq!(
        crossed,
        [1, 3],
        "the truthfully-told members must really cross, or the law below is vacuous"
    );
    assert_eq!(
        halted,
        [2],
        "the deceived member must really halt, or the composition reached nothing"
    );

    // Then the law: every member that crossed folded the same plane.
    for &station in &crossed {
        assert_eq!(
            fleet[&station]
                .text()
                .store()
                .to_bytes()
                .expect("bounded rhapsody encodes"),
            fleet[&crossed[0]]
                .text()
                .store()
                .to_bytes()
                .expect("bounded rhapsody encodes"),
            "station {station} folded a document plane its fellow crossers do not hold"
        );
        assert_eq!(
            fleet[&station].epochs(),
            fleet[&crossed[0]].epochs(),
            "station {station} crossed on a ledger its fellow crossers do not hold"
        );
    }
}
