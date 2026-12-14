use super::*;

/// A liar cannot profit from a lie **it must itself believe**: a forked
/// stability report reaches the victim's latch and dies at the adoption
/// round.
///
/// This is the sharpest form of the stability-channel attack, and the one
/// the accountability intake (S204--S206) named as the safety-critical
/// surface to harden first. Station 3 is genuinely *behind* (it never
/// receives station 2's insert) and tells **both** peers that it is not, so
/// their watermarks rise above the fleet's true meet. The lie works exactly
/// as far as it can: stations 1 and 2 latch a winner on stability that does
/// not exist.
///
/// And then it stops. Sealing needs an adoption report from *every* roster
/// member, and a member adopts only under its **own** watermark, which is a
/// meet over its own honest slot. So to make anyone seal prematurely the
/// liar must first convince itself, which it cannot do by speaking: only by
/// actually delivering. Nothing seals, nothing halts, and no member folds a
/// base its peers do not hold.
///
/// The corollary is the crate's Byzantine posture in one line. The
/// roster-wide unanimity that costs *all* the liveness under a withholding
/// member ([`withholding_from_one_peer_freezes_the_whole_fleet`]) is the
/// same mechanism that buys this safety. They are one trade, not two facts,
/// and a quorum-sized adoption round would sell the second to buy the first.
#[test]
fn a_forked_report_cannot_force_a_seal_the_liar_has_not_licensed() {
    fn is_report(note: &Note) -> bool {
        matches!(note, Note::Report { .. })
    }
    /// The dot station 3 never receives and claims to hold anyway.
    const UNHELD_STATION: u32 = 2;
    let unheld = d(UNHELD_STATION, 1);

    let mut fleet = fleet_of(&ROSTER, NonZeroUsize::new(2).expect("positive"));
    for replica in fleet.values_mut() {
        replica.tolerate_refusals();
    }
    let mut fabric = Fabric::new(0x5EED_0C17, &ROSTER, 0);
    fabric.corrupt(Equivocator::within(1).speaking(
        LIAR,
        Box::new(Then(
            ForkedCut {
                to: 1,
                kind: is_report,
                at: UNHELD_STATION,
                delta: 1,
            },
            ForkedCut {
                to: 2,
                kind: is_report,
                at: UNHELD_STATION,
                delta: 1,
            },
        )),
    ));

    let held = |dst: u32, note: &Note| matches!(note, Note::Old { dots, .. } if dst == LIAR && dots.contains(&unheld));
    for (offset, &station) in ROSTER.iter().enumerate() {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(offset, out)
        });
    }
    fabric.drain_selected(&mut fleet, |dst, note| !held(dst, note));
    let _ = act(&mut fabric, &mut fleet, 1, |replica, out| {
        replica.try_declare(out)
    })
    .expect("station 1 declares over the watermark the lie inflated");
    fabric.drain_selected(&mut fleet, |dst, note| !held(dst, note));

    assert_eq!(
        fabric.in_flight(),
        1,
        "exactly the withheld delta waits: the liar is genuinely behind"
    );
    // Non-vacuity: the lie must really reach the latch, or the law is empty.
    for &station in &[1u32, 2] {
        assert!(
            fleet[&station].epochs().fixed().is_some(),
            "station {station} did not latch: the forked report reached nothing"
        );
    }
    assert!(
        fleet[&LIAR].epochs().fixed().is_none(),
        "the liar latched under its own honest meet"
    );
    // The law: no seal anywhere, and no halt anywhere.
    for &station in &ROSTER {
        let replica = &fleet[&station];
        assert_eq!(
            replica.generation(),
            1,
            "station {station} sealed on stability no member licensed"
        );
        assert!(
            replica.epochs().sealed().next().is_none(),
            "station {station} retired a seal the incomplete adoption round cannot license"
        );
        assert!(
            replica.halted().is_none(),
            "station {station} halted: the block must be a stall, never a refusal"
        );
    }
}

/// Withholding the delta that would expose an understated adoption counter
/// **freezes the fleet instead of hiding the lie**.
///
/// This closes the sufficiency question the certification duty leaves open.
/// The consignment door catches the understated join because it checks the
/// seal record against an *independent* channel: the sealed join is built
/// from peer **reports**, and the coverage check reads the deltas this
/// replica actually **delivered**. So the obvious escalation is to silence
/// the second channel too --- understate the counter to one peer *and*
/// withhold from that same peer the delta the counter would have named.
///
/// It degenerates. The delta channel is what the watermark is made of: a
/// victim that never receives the delta reports a smaller cut, the
/// roster-wide meet falls with it, and the honest members' confirmation cuts
/// still name the withheld dot, so no member's latch clears. Nothing seals
/// anywhere.
///
/// The two-line result: an understated adoption report either reaches a
/// victim that holds the covering delta, and is **refused at the consignment
/// door**, or reaches one that does not, and **nothing seals at all**. The
/// cross-check cannot be evaded by silencing its second source, because that
/// source is also the protocol's clock.
#[test]
fn withholding_the_covering_delta_freezes_instead_of_hiding_the_lie() {
    fn is_old_plane(note: &Note) -> bool {
        matches!(note, Note::Old { .. })
    }

    let mut fleet = fleet_of(&ROSTER, NonZeroUsize::new(2).expect("positive"));
    for replica in fleet.values_mut() {
        replica.tolerate_refusals();
    }
    let mut fabric = Fabric::new(0xB17E_0002, &ROSTER, 0);
    fabric.corrupt(Equivocator::within(1).speaking(
        LIAR,
        Box::new(Then(
            Withholding {
                from: 2,
                kind: is_old_plane,
            },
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

    for &station in &ROSTER {
        let replica = &fleet[&station];
        assert_eq!(
            replica.generation(),
            1,
            "station {station} sealed under a watermark the withheld delta holds down"
        );
        assert!(
            replica.epochs().sealed().next().is_none(),
            "station {station} retired a seal the frozen round cannot license"
        );
        assert!(
            replica.halted().is_none(),
            "station {station} halted: the composed lie must stall, never diverge"
        );
    }
}
