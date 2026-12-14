use super::*;

/// The R-89 counterweight, live: a member excluded from the round's
/// family by a *local* abandon --- but neither attested nor substituted
/// --- is still required to adopt, and a lawfully tagged winner waits at
/// that member's own adopt door until its operator endorses the
/// boundary. The N-of-N veto surfacing at a new door, priced as the cost
/// of abandoning a live member, and cured caller-side: the late
/// `open_arrival` folds the parked endorsements, assents, and the fleet
/// seals wide.
#[test]
fn an_unassenting_member_stalls_the_window_until_its_operator_admits() {
    let depth = horizon(4);
    let mut fleet = fleet_of(&ROSTER, depth);
    let mut fabric = Fabric::new(0xA221_7006, &ROSTER, 0);
    seal_once(&mut fabric, &mut fleet);

    // Stations 1 and 2 abandon 3 locally (heterogeneous operator policy;
    // 3 is honest and live) and admit station 4 over their two-member
    // surviving family.
    for station in [1, 2] {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.abandon(3, out)
        });
    }
    admit_at(&mut fabric, &mut fleet, &[1, 2], &[4]);

    for station in ROSTER {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(0, out)
        });
    }
    fabric.drain(&mut fleet);
    let _ = act(&mut fabric, &mut fleet, 1, Replica::try_declare)
        .expect("the two-member round's declarer tags");
    fabric.drain(&mut fleet);

    // The stall: station 3 confirmed the winner but holds no round, so
    // its adopt door refuses assent; it is not attested, so no
    // substitution covers its slot, and nobody seals.
    for station in ROSTER {
        assert_eq!(
            fleet[&station].generation(),
            2,
            "station {station}: the window waits on the unassenting member"
        );
    }
    assert!(fleet[&1].adopted() && fleet[&2].adopted());
    assert!(
        !fleet[&3].adopted(),
        "the abandoned member stalls at its own adopt door"
    );

    // The caller-side cure: 3's operator endorses the boundary. The
    // parked endorsements fold, the round completes, the assent stands,
    // and the fleet seals the admission.
    act(&mut fabric, &mut fleet, 3, |replica, out| {
        replica.open_arrival(&[4], out)
    })
    .expect("the stalled member's operator endorses");
    fabric.drain(&mut fleet);
    for station in ROSTER {
        let replica = &fleet[&station];
        assert_eq!(replica.generation(), 3, "station {station}: sealed wide");
        let sealed = replica
            .epochs()
            .newest_sealed()
            .expect("the widening record is retained");
        assert!(
            sealed
                .admission()
                .is_some_and(|admission| admission.admits(4))
        );
        assert!(
            sealed.sealed_join().get(3) > 0,
            "station {station}: the cured member's own word is in the join, unsubstituted"
        );
        assert!(replica.epochs().roster().any(|seat| seat == 4));
    }
    assert_converged(&fleet);
}

/// A peer's word spoken before this operator's decision waits parked,
/// and the late `open_arrival` folds it in the same act --- so the last
/// operator to decide can open and immediately declare the tag, with no
/// intervening delivery. Two mechanisms pinned together because each is
/// only observable through the other: the `NoRound` park (a dropped word
/// would leave the late round incomplete forever, no peer re-speaks an
/// endorsement outside repair) and the open door's full drive (a bare
/// poll would leave the parked words waiting for the next unrelated
/// delivery, and the tag license reads the round *now*).
#[test]
fn a_late_operators_open_folds_the_waiting_words_in_one_act() {
    let depth = horizon(4);
    let mut fleet = fleet_of(&ROSTER, depth);
    let mut fabric = Fabric::new(0xA221_7009, &ROSTER, 0);
    seal_once(&mut fabric, &mut fleet);

    for station in [1, 2] {
        act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.open_arrival(&[4], out)
        })
        .expect("an early operator admits");
    }
    fabric.drain(&mut fleet);
    assert!(
        fleet[&3].parked_len() >= 2,
        "the early words wait parked for this operator's own decision"
    );

    for station in ROSTER {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(0, out)
        });
    }
    fabric.drain(&mut fleet);

    // The late operator's one act: open, fold the waiting words, and the
    // round is complete before anything else is delivered.
    act(&mut fabric, &mut fleet, 3, |replica, out| {
        replica.open_arrival(&[4], out)
    })
    .expect("the late operator admits");
    assert!(
        fleet[&3]
            .epochs()
            .arrival()
            .is_some_and(ArrivalRound::complete),
        "the open folded the parked words in the same act"
    );
    let _ = act(&mut fabric, &mut fleet, 3, Replica::try_declare)
        .expect("the late operator declares immediately");
    fabric.drain(&mut fleet);
    for station in ROSTER {
        let replica = &fleet[&station];
        assert_eq!(replica.generation(), 3);
        assert!(
            replica
                .epochs()
                .newest_sealed()
                .is_some_and(|sealed| sealed.admission().is_some()),
            "station {station}: the late opener's declaration carried the tag"
        );
    }
    assert_converged(&fleet);
}
