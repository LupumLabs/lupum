use super::*;

/// Selective withholding by one station is a **fleet-wide liveness attack**,
/// and it dominates every other lie.
///
/// Station 3 simply declines to send its stability reports to station 1,
/// telling everyone else the truth. Because the watermark is a roster-wide
/// meet, station 1's can never rise, so station 1 never confirms, so no
/// member's confirmation round completes and *nothing anywhere seals*. This
/// is the silent-member freeze reached by a lie rather than a failure, and
/// it is why the composed adversary above deliberately omits withholding:
/// composed with anything, withholding wins first and masks the rest.
///
/// Fail-closed and total: no member crosses, no member halts on a divergent
/// record, and nothing is folded. Liveness is the price, exactly as the
/// charter's R8 honesty says it is.
#[test]
fn withholding_from_one_peer_freezes_the_whole_fleet() {
    fn is_report(note: &Note) -> bool {
        matches!(note, Note::Report { .. })
    }

    let mut fleet = fleet_of(&ROSTER, NonZeroUsize::new(2).expect("positive"));
    for replica in fleet.values_mut() {
        replica.tolerate_refusals();
    }
    let mut fabric = Fabric::new(0xB17E_0004, &ROSTER, 0);
    fabric.corrupt(Equivocator::within(1).speaking(
        LIAR,
        Box::new(Withholding {
            from: 1,
            kind: is_report,
        }),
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
    .expect("station 1 declares over the watermark it had before the withholding bit");
    fabric.drain(&mut fleet);

    for &station in &ROSTER {
        let replica = &fleet[&station];
        assert_eq!(
            replica.generation(),
            1,
            "station {station} sealed under a withheld watermark"
        );
        assert!(
            replica.halted().is_none(),
            "station {station} halted: the freeze must be a stall, never a refusal"
        );
        assert!(
            replica.epochs().sealed().next().is_none(),
            "station {station} retired a seal the frozen round cannot license"
        );
    }
}

/// Abandoning the withholder releases the meet, and that cures *this*
/// freeze completely (S336).
///
/// R-83 left eviction as the sole liveness path under a withholder.
/// `Stability::abandon` narrows the family the meet ranges over, and here
/// the meet was the only thing short: the withholder equivocates on the
/// report channel alone, so both epoch rounds already held its testimony.
/// Releasing the meet therefore carries the fleet all the way through ---
/// seal, consignment, certifiable grade, identical records --- from a state
/// that was stalled forever a moment earlier.
///
/// The rounds themselves deliberately do **not** narrow, and that is the
/// other half of the design rather than an omission.
///
/// A `sealed_join` is built from the family's *self*-reports. Each member's
/// adoption report is its own-station counter, so an honest member's own
/// traffic enters the join *because that member is there to report it*.
/// Narrow the rounds and the join loses the departed member's coordinate ---
/// but the survivors' shadows still hold deltas it minted above the declared
/// cut. `EpochShadow::consign` then refuses `BeyondSeal`, one door *after*
/// `Epochs::try_seal` has advanced the lineage, and a seal does not roll
/// back: the recoverable stall becomes the durable wedge measured at
/// [`the_wedge_is_durable_and_no_shipped_door_recovers_it`]. Measured, not
/// argued: that is exactly what the first cut of this session shipped.
///
/// Here the meet was the *only* thing short --- the withholder equivocates
/// on the report channel alone, so both epoch rounds already had its
/// testimony --- and releasing the meet cures the freeze end to end: the
/// survivors seal, consign, and reach the certifiable grade on the identical
/// record. That is the whole of the liveness R-83 said membership had to
/// buy, for this fault.
///
/// It is not the whole of membership. A member silent on *every* channel
/// leaves the rounds themselves short, and there the tracker's cure stops:
/// `membership::abandoning_cures_the_watermark_and_leaves_the_rounds_frozen`
/// pins that the stall stays, recoverably, rather than being traded for the
/// wedge. Closing it needs an abandonment bound that is **agreed** across
/// survivors and **enforced** against later traffic --- R-35's eviction
/// attestation, reached from the other end, and the charter's first
/// requirement (`docs/metis-membership-departure.adoc`).
#[test]
fn abandoning_the_withholder_releases_the_meet_and_cures_this_freeze() {
    fn is_report(note: &Note) -> bool {
        matches!(note, Note::Report { .. })
    }

    let mut fleet = fleet_of(&ROSTER, NonZeroUsize::new(2).expect("positive"));
    for replica in fleet.values_mut() {
        replica.tolerate_refusals();
    }
    let mut fabric = Fabric::new(0xB17E_0005, &ROSTER, 0);
    fabric.corrupt(Equivocator::within(1).speaking(
        LIAR,
        Box::new(Withholding {
            from: 1,
            kind: is_report,
        }),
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
    .expect("station 1 declares over the watermark it had before the withholding bit");
    fabric.drain(&mut fleet);

    let pinned = fleet[&1].watermark();
    for &station in &SURVIVING {
        let abandoned = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.abandon(LIAR, out)
        });
        assert_eq!(abandoned.station(), LIAR);
        assert_eq!(
            abandoned.counter(),
            1,
            "the bound is what the survivors vouched for of the withholder's minting"
        );
    }
    fabric.drain(&mut fleet);

    assert!(
        fleet[&1].watermark() > pinned,
        "the meet is released: every watermark consumer moves again"
    );
    let survivors: Vec<&Replica> = SURVIVING.iter().map(|station| &fleet[station]).collect();
    for replica in &survivors {
        assert_eq!(
            replica.generation(),
            2,
            "and the rounds, which were never short, complete and seal"
        );
        assert!(
            replica.halted().is_none(),
            "with no replica wedged at the consignment door"
        );
    }
    // The read's honest character, in one line: it answers differently
    // depending on whom you ask. Station 2 still receives the withholder's
    // reports and sees it resurgent --- correctly, since it is alive.
    // Station 1, the one the lie targeted, sees nothing at all.
    assert_eq!(
        fleet[&2].resurgent().collect::<Vec<_>>(),
        [LIAR],
        "the survivor still being reported to observes the departed member speaking"
    );
    assert!(
        fleet[&1].resurgent().next().is_none(),
        "the survivor the lie targeted observes nothing, on the same fleet at the same moment"
    );
    let first: Vec<&SealedEpoch> = survivors[0].certified().collect();
    assert!(!first.is_empty(), "a record reached the certifiable grade");
    for replica in &survivors[1..] {
        assert_eq!(
            replica.certified().collect::<Vec<_>>(),
            first,
            "and every survivor accepted the identical record"
        );
    }
    assert_eq!(
        first[0].sealed_join().get(LIAR),
        1,
        "carrying the withholder's own coordinate, because it reported on this channel"
    );
}

/// Attesting the departure of a member silent on **every** channel carries
/// the fleet through the seal (S339).
///
/// This is the half [`abandoning_the_withholder_releases_the_meet_and_cures_this_freeze`]
/// named as left uncured, and it is the harder one: the withholder there
/// equivocated on the report channel alone, so both epoch rounds already
/// held its testimony and the meet was the only thing short. Here the member
/// is severed --- crash, partition, and total withholding reach the same
/// state --- so the rounds themselves are short, and narrowing the family
/// under them is what the departure note measured as a durable wedge.
///
/// What closes it is the departure *round*. Each survivor proposes the
/// gap-free prefix of the silent member's dots it holds and fences there;
/// the survivors' join is the agreed bound; and the epoch rounds substitute
/// that bound for the testimony that is not coming. Both directions matter
/// and both are asserted below: the fleet completes, and it completes on
/// *identical* records that every survivor accepts at the consignment door.
///
/// The bound is not a free parameter. It is what the survivors hold, and the
/// seal still waits for the watermark to cover it, so the record a departure
/// licenses is one the survivors can actually consign.
#[test]
fn attesting_the_silent_members_departure_carries_the_fleet_through_the_seal() {
    let mut fleet = fleet_of(&ROSTER, NonZeroUsize::new(2).expect("positive"));
    for replica in fleet.values_mut() {
        replica.tolerate_refusals();
    }
    let mut fabric = Fabric::new(0xB17E_0006, &ROSTER, 0);

    for (offset, &station) in ROSTER.iter().enumerate() {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(offset, out)
        });
    }
    fabric.drain(&mut fleet);

    // The member goes silent on every channel at once, after its own
    // traffic reached the survivors.
    fabric.sever(&[LIAR]);
    let _ = act(&mut fabric, &mut fleet, 1, |replica, out| {
        replica.try_declare(out)
    })
    .expect("station 1 declares over the settled watermark");
    fabric.drain(&mut fleet);

    for &station in &SURVIVING {
        let replica = &fleet[&station];
        assert_eq!(
            replica.generation(),
            1,
            "station {station} sealed a window the silent member never confirmed"
        );
        assert!(replica.epochs().sealed().next().is_none());
    }

    // The operators evict. Each survivor proposes what it holds of the
    // silent member and fences there; the proposals cross the (still
    // severed) fabric between the survivors.
    for &station in &SURVIVING {
        let prefix = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.open_departure(LIAR, out)
        })
        .expect("a gap-free holding of the silent member's traffic");
        assert_eq!(
            prefix, LIAR_TRUTH,
            "station {station} proposes exactly the prefix it holds"
        );
    }
    fabric.drain(&mut fleet);

    let survivors: Vec<&Replica> = SURVIVING.iter().map(|station| &fleet[station]).collect();
    for replica in &survivors {
        assert_eq!(
            replica.attested(LIAR),
            Some(1),
            "the departure crossed the boundary at the compacted prefix the \
             new base carries for the evictee (its surviving element), never \
             at the old plane's number"
        );
        assert_eq!(
            replica.generation(),
            2,
            "and the rounds the silence froze complete and seal"
        );
        assert!(
            replica.halted().is_none(),
            "with no replica wedged at the consignment door: the bound the \
             record names is one the survivors hold"
        );
    }
    let first: Vec<&SealedEpoch> = survivors[0].certified().collect();
    assert!(!first.is_empty(), "a record reached the certifiable grade");
    for replica in &survivors[1..] {
        assert_eq!(
            replica.certified().collect::<Vec<_>>(),
            first,
            "and every survivor accepted the identical record"
        );
    }
    assert_eq!(
        first[0].sealed_join().get(LIAR),
        LIAR_TRUTH,
        "carrying the agreed bound, which no self-report of the silent \
         member's supplied"
    );
    for replica in &survivors {
        assert!(
            replica.resurgences().next().is_none(),
            "and nothing arrived above the fence, so no verdict is claimed"
        );
    }
}

/// A departed member that speaks again is refused **at the fence**, and that
/// refusal is the crate's only resurgence *verdict* (S339).
///
/// [`Stability::resurgent`] observes a report absorbed after local
/// abandonment, and R-84's counterweight is that the read proves nothing: an
/// in-flight report is a false positive, an abandoned member's traffic on
/// another channel leaves no mark, and two survivors of one fleet answer it
/// differently at the same moment. All three failings have the same cause
/// --- there is no fence, so an observation is not evidence about anything.
///
/// The departure round supplies one. Every survivor promised to admit
/// nothing of the departed member's above the agreed bound, and the promise
/// is what makes the refusal mean something: the dot named below reached a
/// replica that had already written it off, on a fleet whose seal record
/// says it does not exist.
///
/// What it does *not* prove is the member's liveness, and the fixture is
/// built so that distinction is visible: the traffic here is old-plane
/// traffic minted before the healing, arriving late. The verdict is about
/// the decision, not the station.
///
/// The counterfactual is measured rather than argued. Absorb this delta and
/// the shadow carries a dot above its sealed join, which is the refusal
/// [`the_wedge_is_durable_and_no_shipped_door_recovers_it`] measures as
/// unrecoverable.
#[test]
fn a_departed_member_that_speaks_again_is_refused_at_the_fence() {
    let mut fleet = fleet_of(&ROSTER, NonZeroUsize::new(2).expect("positive"));
    for replica in fleet.values_mut() {
        replica.tolerate_refusals();
    }
    let mut fabric = Fabric::new(0xB17E_0007, &ROSTER, 0);
    for (offset, &station) in ROSTER.iter().enumerate() {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(offset, out)
        });
    }
    fabric.drain(&mut fleet);
    fabric.sever(&[LIAR]);
    let _ = act(&mut fabric, &mut fleet, 1, |replica, out| {
        replica.try_declare(out)
    })
    .expect("station 1 declares over the settled watermark");
    fabric.drain(&mut fleet);
    for &station in &SURVIVING {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.open_departure(LIAR, out)
        })
        .expect("a gap-free holding");
    }
    fabric.drain(&mut fleet);
    let sealed: Vec<&SealedEpoch> = fleet[&1].certified().collect();
    let record = sealed[0].clone();
    assert_eq!(record.sealed_join().get(LIAR), LIAR_TRUTH);

    // The departed member, which never heard any of it, keeps editing its
    // own plane and is healed back into the fabric.
    let _ = act(&mut fabric, &mut fleet, LIAR, |replica, out| {
        replica.insert_visible(9, out)
    });
    fabric.heal();
    fabric.drain(&mut fleet);

    for &station in &SURVIVING {
        let replica = &fleet[&station];
        let verdicts: Vec<&crate::metis::Fenced> = replica.resurgences().collect();
        assert_eq!(
            verdicts.len(),
            1,
            "station {station} recorded exactly one resurgence verdict"
        );
        assert_eq!(verdicts[0].station, LIAR);
        assert!(
            verdicts[0].counter > record.sealed_join().get(LIAR),
            "and the dot it names is one the sealed record says does not exist"
        );
        assert!(
            verdicts[0].is_resurgence(),
            "a sealed fence refused it, so it is evidence rather than a prompt"
        );
        assert!(
            replica.halted().is_none(),
            "station {station} halted: the fence is what keeps this a refusal \
             at the door rather than a wedge one door later"
        );
        assert_eq!(
            replica.certified().collect::<Vec<_>>(),
            [&record],
            "and the record it accepted is untouched"
        );
    }
}

/// A crash between the promise and the seal does not lower the fence
/// (S339).
///
/// A proposal is a promise about this replica's *future* intake, and peers
/// price the agreed bound on it the moment they hear it. So the fence has to
/// be durable before the proposal is emitted, and re-derived at its recorded
/// value rather than from whatever the rebuilt state happens to hold: a
/// restart that re-derived a lower number would admit exactly the traffic its
/// peers have already sealed over.
///
/// This crashes the proposer immediately after it promises, which is the
/// worst moment available --- the promise is on the wire, the round is not
/// sealed, and every receipt since the last emission is gone.
#[test]
fn a_crash_between_the_promise_and_the_seal_does_not_lower_the_fence() {
    let horizon = NonZeroUsize::new(2).expect("positive");
    let mut fleet = fleet_of(&ROSTER, horizon);
    let mut fabric = Fabric::new(0xB17E_0008, &ROSTER, 0);
    for (offset, &station) in ROSTER.iter().enumerate() {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(offset, out)
        });
    }
    fabric.drain(&mut fleet);
    fabric.sever(&[LIAR]);

    let promised = act(&mut fabric, &mut fleet, 1, |replica, out| {
        replica.open_departure(LIAR, out)
    })
    .expect("a gap-free holding");
    assert_eq!(promised, LIAR_TRUTH);

    crash(&mut fleet, horizon, 1);
    let restarted = &fleet[&1];
    assert_eq!(
        restarted.departure_fence(LIAR),
        Some(promised),
        "the promise came back at the value it was emitted at"
    );
    assert!(
        restarted.attested(LIAR).is_none(),
        "and the round is still open: a restart re-enters, it does not seal"
    );

    // The other survivor completes the round against the restarted replica,
    // and the fleet goes through on the same bound.
    let _ = act(&mut fabric, &mut fleet, 2, |replica, out| {
        replica.open_departure(LIAR, out)
    })
    .expect("a gap-free holding");
    let _ = act(&mut fabric, &mut fleet, 1, |replica, out| {
        replica.try_declare(out)
    })
    .expect("station 1 declares over the settled watermark");
    fabric.drain(&mut fleet);
    for &station in &SURVIVING {
        assert_eq!(
            fleet[&station].attested(LIAR),
            Some(1),
            "station {station} sealed and carried the departure across, at \
             the compacted prefix the new base holds of the evictee"
        );
        assert!(fleet[&station].certified().next().is_some());
    }
}

/// Two departures survive a restart, in the order they were agreed (S339).
///
/// Each attestation names the family that was surviving when it was agreed,
/// so a replica rebuilding from its checkpoint must re-apply them in that
/// order: the second names a family the tracker has not narrowed to until the
/// first has been applied. The checkpoint therefore carries the departures as
/// a sequence rather than a set, and this is the fixture that tells the
/// difference --- a `BTreeSet` would replay station 2 before station 3 and
/// present a family that never existed.
#[test]
fn two_departures_survive_a_restart_in_the_order_they_were_agreed() {
    let horizon = NonZeroUsize::new(2).expect("positive");
    let mut fleet = fleet_of(&ROSTER, horizon);
    let mut fabric = Fabric::new(0xB17E_000A, &ROSTER, 0);
    for (offset, &station) in ROSTER.iter().enumerate() {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(offset, out)
        });
    }
    fabric.drain(&mut fleet);

    // Station 3 leaves first, agreed by 1 and 2; then station 2 leaves,
    // agreed by 1 alone.
    for &station in &SURVIVING {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.open_departure(LIAR, out)
        })
        .expect("a gap-free holding");
    }
    fabric.drain(&mut fleet);
    let _ = act(&mut fabric, &mut fleet, 1, |replica, out| {
        replica.open_departure(2, out)
    })
    .expect("a gap-free holding");
    fabric.drain(&mut fleet);
    assert_eq!(fleet[&1].attested(LIAR), Some(1));
    assert_eq!(fleet[&1].attested(2), Some(1));

    crash(&mut fleet, horizon, 1);
    let restarted = &fleet[&1];
    assert_eq!(
        restarted.attested(LIAR),
        Some(1),
        "the earlier departure came back"
    );
    assert_eq!(
        restarted.attested(2),
        Some(1),
        "and so did the one agreed over the family the first one left"
    );
    assert_eq!(restarted.departure_fence(LIAR), Some(1));
    assert_eq!(restarted.departure_fence(2), Some(1));
}

/// The successor plane's fence: a departing member's native traffic never
/// rides the seal into the next generation (S339).
///
/// The old-plane fence bounds what a departing member minted *before* the
/// eviction. A member that has already adopted can also mint in the plane the
/// epoch founds, and that plane's attestation is bottom
/// (`Departed::refounded`), so its coordinate in the next generation's record
/// is bottom too. Traffic that slipped into the transition would therefore
/// sit above the coordinate the next round's record names --- the same
/// `BeyondSeal` shape the old-plane fence exists to prevent, one generation
/// later.
#[test]
fn a_departing_members_native_traffic_does_not_ride_the_seal() {
    let mut fleet = fleet_of(&ROSTER, NonZeroUsize::new(2).expect("positive"));
    for replica in fleet.values_mut() {
        replica.tolerate_refusals();
    }
    let mut fabric = Fabric::new(0xB17E_0009, &ROSTER, 0);
    for (offset, &station) in ROSTER.iter().enumerate() {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(offset, out)
        });
    }
    fabric.drain(&mut fleet);

    // The survivors evict, and the member is never told: it keeps taking
    // part in the protocol, which is what makes this the hard case.
    for &station in &SURVIVING {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.open_departure(LIAR, out)
        })
        .expect("a gap-free holding");
    }
    fabric.drain(&mut fleet);
    let _ = act(&mut fabric, &mut fleet, 1, |replica, out| {
        replica.try_declare(out)
    })
    .expect("station 1 declares over the settled watermark");
    fabric.drain(&mut fleet);
    for &station in &SURVIVING {
        assert_eq!(
            fleet[&station].generation(),
            2,
            "station {station} should have sealed over the substituted bound"
        );
    }
    assert!(
        fleet[&LIAR].adopted() || fleet[&LIAR].generation() == 2,
        "the evicted member adopted the epoch it was never told it left"
    );

    // And now it writes in the plane the epoch founded.
    let native = act(&mut fabric, &mut fleet, LIAR, |replica, out| {
        replica.insert_visible(0, out)
    });
    fabric.drain(&mut fleet);

    for &station in &SURVIVING {
        let replica = &fleet[&station];
        assert!(
            !replica.effective_order().contains(&native),
            "station {station} folded the evicted member's successor-plane \
             dot {native:?}"
        );
        assert!(
            replica.halted().is_none(),
            "station {station} halted: the refusal must be at the fence, not \
             at the consignment door"
        );
        assert!(
            replica.resurgences().any(|verdict| verdict.station == LIAR),
            "station {station} refused it silently rather than as a verdict"
        );
    }
}

/// Successor-plane traffic minted **before** the departure round seals is
/// refused too, and the refusal is what keeps the boundary safe (S339).
///
/// The dangerous schedule, and it is an honest one. The target adopts, mints
/// in the plane the epoch founds, and only then does its round complete. If
/// the successor fence waited for the seal, a survivor would judge that dot
/// against the *old*-plane promise, admit it, and carry it across a boundary
/// where the attestation is bottom --- putting a held dot above the
/// coordinate the next generation's record names, which is `BeyondSeal` one
/// generation later.
///
/// So the successor fence is bottom from the moment the round opens, and the
/// phase decides only what a refusal means: a hold here, a verdict after the
/// seal. What the exhibit measures is that nothing of the departing station's
/// crosses, and that no survivor is wedged by it.
#[test]
fn successor_traffic_minted_before_the_round_seals_is_still_refused() {
    let mut fleet = fleet_of(&ROSTER, NonZeroUsize::new(2).expect("positive"));
    for replica in fleet.values_mut() {
        replica.tolerate_refusals();
    }
    let mut fabric = Fabric::new(0xB17E_000B, &ROSTER, 0);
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
    // Everything except the target's own adoption report: every replica
    // adopts and opens its transition, and no survivor can seal until the
    // departure supplies the coordinate that report would have.
    let mut without_the_targets_adoption =
        |_: u32, note: &Note| !matches!(note, Note::Adoption { station: LIAR, .. });
    fabric.drain_selected(&mut fleet, &mut without_the_targets_adoption);
    for &station in &SURVIVING {
        assert!(
            fleet[&station].adopted(),
            "station {station} must be holding the window open"
        );
    }
    assert_eq!(
        fleet[&LIAR].generation(),
        2,
        "and the target, which folds its own report, has already crossed: \
         everything it mints now belongs to the successor plane"
    );

    // One survivor opens the round; the target mints natively *before* it
    // can seal; only then does the second survivor propose.
    let _ = act(&mut fabric, &mut fleet, 1, |replica, out| {
        replica.open_departure(LIAR, out)
    })
    .expect("a gap-free holding");
    fabric.drain_selected(&mut fleet, &mut without_the_targets_adoption);
    let native = act(&mut fabric, &mut fleet, LIAR, |replica, out| {
        replica.insert_visible(0, out)
    });
    fabric.drain_selected(&mut fleet, &mut without_the_targets_adoption);
    assert!(
        fleet[&1].attested(LIAR).is_none(),
        "the round is still open when that dot arrives, which is the point"
    );
    assert!(
        !fleet[&1].effective_order().contains(&native),
        "and it is held out anyway: the successor fence does not wait for the \
         seal"
    );

    let _ = act(&mut fabric, &mut fleet, 2, |replica, out| {
        replica.open_departure(LIAR, out)
    })
    .expect("a gap-free holding");
    fabric.drain_selected(&mut fleet, &mut without_the_targets_adoption);
    for &station in &SURVIVING {
        let replica = &fleet[&station];
        assert!(
            !replica.effective_order().contains(&native),
            "station {station} carried the departing member's successor-plane \
             dot {native:?} across the boundary"
        );
        assert!(
            replica.halted().is_none(),
            "station {station} wedged at the consignment door, which is exactly \
             what the fence exists to prevent"
        );
        assert_eq!(
            replica.attested(LIAR),
            Some(1),
            "and the departure crossed the boundary at the base's compacted \
             prefix for the evictee"
        );
        assert_eq!(
            replica.generation(),
            2,
            "the attestation supplied the report the target never sent"
        );
    }
}

/// Successor-plane traffic folded **before** anyone moves to evict blocks the
/// eviction rather than wedging the boundary (S339).
///
/// The fence stops what arrives after a round opens. This is the ordering it
/// cannot reach: the member adopts, mints in the plane the epoch founds, and
/// a survivor folds that dot while nobody is evicting anything. Refounding to
/// bottom underneath a held dot is exactly the `BeyondSeal` wedge, so the
/// round refuses to start (`SuccessorHeld`).
///
/// The refusal is recoverable and the exhibit shows the recovery: seal the
/// window, and that plane becomes the next generation's old plane, where a
/// round proposes a prefix that covers the dot.
#[test]
fn successor_traffic_folded_before_the_eviction_blocks_it_rather_than_wedging() {
    let mut fleet = fleet_of(&ROSTER, NonZeroUsize::new(2).expect("positive"));
    for replica in fleet.values_mut() {
        replica.tolerate_refusals();
    }
    let mut fabric = Fabric::new(0xB17E_000C, &ROSTER, 0);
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
    let mut without_the_targets_adoption =
        |_: u32, note: &Note| !matches!(note, Note::Adoption { station: LIAR, .. });
    fabric.drain_selected(&mut fleet, &mut without_the_targets_adoption);

    // Nobody is evicting anything yet, so the survivors fold it.
    let native = act(&mut fabric, &mut fleet, LIAR, |replica, out| {
        replica.insert_visible(0, out)
    });
    fabric.drain_selected(&mut fleet, &mut without_the_targets_adoption);
    assert!(
        fleet[&1].effective_order().contains(&native),
        "the survivor folded it, lawfully: there was no departure to fence it"
    );

    // Only now does the operator move, and the round refuses to start.
    let refusal = act(&mut fabric, &mut fleet, 1, |replica, out| {
        replica.open_departure(LIAR, out)
    })
    .expect_err("a survivor already holding successor traffic cannot propose");
    assert!(
        matches!(
            refusal,
            crate::metis::EpochDepartureError::Departure(
                crate::metis::DepartureRefusal::SuccessorHeld { station: LIAR, .. }
            )
        ),
        "and it says why: {refusal:?}"
    );
    assert!(
        fleet[&1].departure_fence(LIAR).is_none(),
        "nothing was fenced, so nothing has to be unfenced"
    );

    // The cure: seal the window, and evict in the plane that dot now lives
    // in. The withheld adoption report is what the seal was waiting on.
    fabric.drain(&mut fleet);
    for &station in &SURVIVING {
        assert_eq!(fleet[&station].generation(), 2);
        let prefix = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.open_departure(LIAR, out)
        })
        .expect("the plane that held the dot is now the old one");
        assert!(
            prefix >= 1,
            "station {station} proposes a prefix that covers what it holds"
        );
    }
    fabric.drain(&mut fleet);
    for &station in &SURVIVING {
        let replica = &fleet[&station];
        assert!(
            replica.attested(LIAR).is_some(),
            "station {station} completed the eviction one boundary later"
        );
        assert!(
            replica.halted().is_none(),
            "and no replica was wedged getting there"
        );
    }
}
