use super::*;

/// The bound is the survivors' *join*, and it is the only number the round
/// ever hands out.
///
/// A meet would write off traffic a survivor holds; a local read would be a
/// different number at every survivor. The join is the one value that both
/// bounds every survivor's holding and is reachable by every survivor
/// through the repair lane.
#[test]
fn the_round_seals_at_the_join_of_the_survivors_proposals() {
    let mut round = Departure::opened(GONE, 1, SURVIVORS).expect("a surviving family");
    assert_eq!(round.propose(&prefix(GONE, 4), &DotSet::new()), Ok(4));
    assert!(
        round.try_seal().is_none(),
        "one survivor's word is not the family's"
    );
    round
        .fold(&Vouched::trust(2, 7))
        .expect("a survivor's proposal");
    let departed = round.try_seal().expect("every survivor proposed").clone();
    assert_eq!(departed.station(), GONE);
    assert_eq!(departed.bound(), 7, "the join, not this replica's own 4");
    assert_eq!(round.bound(), Some(7));
}

/// The proposal is a promise, and the fence is what makes it true.
///
/// Between the doors the fence sits at this replica's own proposal, so it
/// refuses dots that are perfectly lawful and will be admitted once the
/// round seals higher. That is a hold. Above the *sealed* bound the refusal
/// is terminal, and only then is it evidence.
#[test]
fn the_fence_holds_at_the_proposal_and_becomes_a_verdict_at_the_bound() {
    let mut round = Departure::opened(GONE, 1, SURVIVORS).expect("a surviving family");
    assert_eq!(round.admits(d(GONE, 9)), Ok(()), "nothing promised yet");

    let _ = round
        .propose(&prefix(GONE, 4), &DotSet::new())
        .expect("gap-free");
    let held = round
        .admits(d(GONE, 5))
        .expect_err("above this replica's own promise");
    assert_eq!(held.fence, 4);
    assert!(
        !held.is_resurgence(),
        "a provisional refusal is a hold: the round may still seal above it"
    );

    round.fold(&Vouched::trust(2, 7)).expect("a proposal");
    let _ = round.try_seal().expect("complete");
    assert_eq!(
        round.admits(d(GONE, 5)),
        Ok(()),
        "the fence rises to the agreed bound, so the held dot is admitted"
    );
    let refused = round
        .admits(d(GONE, 8))
        .expect_err("above the agreed bound");
    assert_eq!(refused.fence, 7);
    assert!(
        refused.is_resurgence(),
        "above the sealed bound the refusal is the resurgence verdict"
    );
}

/// A survivor that has already folded successor-plane traffic from the
/// departing station cannot propose at all.
///
/// The successor-plane twin of `Ragged`, and it closes the ordering the fence
/// alone cannot: a member adopts, mints in the plane the epoch founds, and a
/// survivor folds that dot *before* anyone moves to evict it. No bound this
/// round agrees covers it --- the round is about the old plane --- and
/// refounding to bottom underneath it would leave the dot above the
/// coordinate the next generation's record names.
///
/// Recoverable, and the cure is to wait one boundary: after the seal that
/// plane is the next generation's old plane, and a round opened there
/// proposes a prefix covering the dot.
#[test]
fn a_survivor_holding_successor_traffic_cannot_propose() {
    let mut round = Departure::opened(GONE, 1, SURVIVORS).expect("a surviving family");
    assert_eq!(
        round.propose(&prefix(GONE, 4), &holding(GONE, &[1])),
        Err(DepartureRefusal::SuccessorHeld {
            station: GONE,
            held: 1,
        })
    );
    assert_eq!(round.bound(), None, "and the round is untouched");
    assert_eq!(round.admits(d(GONE, 9)), Ok(()), "having fenced nothing");
    assert_eq!(
        round.propose(&prefix(GONE, 4), &holding(1, &[1, 2])),
        Ok(4),
        "another station's successor traffic is not this station's"
    );
}

/// The successor plane's fence is bottom from the moment the round **opens**,
/// not from the moment it seals.
///
/// A bound is a counter in one plane's dot space, and the departing station's
/// coordinate in the plane the epoch founds is bottom whatever the round
/// agrees about the old one. Wait for the seal to say so and the window
/// between is a hole: a survivor admits a low successor-plane dot against the
/// old-plane fence, the round seals, the attestation crosses the boundary at
/// bottom, and that already-held dot now sits above the coordinate the next
/// generation's record names --- `BeyondSeal`, one generation later, which is
/// the wedge this whole object exists to prevent.
///
/// The phase decides only what the refusal *means*.
#[test]
fn the_successor_planes_fence_is_bottom_from_the_open() {
    let mut round = Departure::opened(GONE, 1, SURVIVORS).expect("a surviving family");
    let _ = round
        .propose(&prefix(GONE, 4), &DotSet::new())
        .expect("gap-free");
    assert_eq!(
        round.admits(d(GONE, 3)),
        Ok(()),
        "the old plane admits below the promise"
    );
    let held = round
        .admits_successor(d(GONE, 3))
        .expect_err("and the successor plane admits nothing at all");
    assert_eq!(held.fence, 0);
    assert!(
        !held.is_resurgence(),
        "a hold while the round is open: abandoning the eviction admits it"
    );
    assert_eq!(
        round.admits_successor(d(1, u64::MAX)),
        Ok(()),
        "and it speaks for one station, like its old-plane twin"
    );

    round.fold(&Vouched::trust(2, 7)).expect("a proposal");
    let _ = round.try_seal().expect("complete");
    assert!(
        round.admits(d(GONE, 7)).is_ok(),
        "the old plane still admits up to the agreed bound"
    );
    let refused = round
        .admits_successor(d(GONE, 1))
        .expect_err("the successor plane never does");
    assert!(
        refused.is_resurgence(),
        "and once sealed the refusal is a verdict"
    );
}

/// The fence judges one coordinate and refuses to be read as an admission
/// policy.
#[test]
fn the_fence_speaks_only_for_the_departing_station() {
    let mut round = Departure::opened(GONE, 1, SURVIVORS).expect("a surviving family");
    let _ = round
        .propose(&prefix(GONE, 1), &DotSet::new())
        .expect("gap-free");
    for station in SURVIVORS {
        assert_eq!(round.admits(d(station, u64::MAX)), Ok(()));
    }
    assert!(round.admits(d(GONE, 2)).is_err());
}

/// **The causality-gap evictee** (R-35's third pre-registered falsifier). A
/// survivor holding a dot above its own gap-free floor cannot propose at
/// all.
///
/// The hole is what makes the eviction unsafe in *both* directions: a bound
/// below it cannot be enforced, because this survivor already holds a dot
/// above it and no fence can un-hold one; a bound at or above it cannot be
/// completed, because the missing dot may exist nowhere the survivors can
/// reach. So the round refuses before it starts, and says which dot. The
/// cure is redelivery, and the refusal is recoverable by construction: the
/// tracker, the rounds, and the lineage are all untouched.
#[test]
fn a_ragged_holding_cannot_be_proposed_and_redelivery_cures_it() {
    let mut round = Departure::opened(GONE, 1, SURVIVORS).expect("a surviving family");
    let ragged = holding(GONE, &[1, 2, 4]);
    assert_eq!(
        round.propose(&ragged, &DotSet::new()),
        Err(DepartureRefusal::Ragged {
            station: GONE,
            floor: 2,
            held: 4,
        })
    );
    assert_eq!(
        round.proposals().collect::<alloc::vec::Vec<_>>(),
        [(1, None), (2, None)],
        "a refused proposal leaves the round untouched"
    );
    assert_eq!(round.admits(d(GONE, 4)), Ok(()), "and fences nothing");

    let mut cured = ragged;
    let _ = cured.insert(d(GONE, 3));
    assert_eq!(round.propose(&cured, &DotSet::new()), Ok(4));
}

/// A survivor that admits traffic above its own promise is refused, loudly.
///
/// The one duty the caller carries that the round can still check: it cannot
/// see the intake, but it can see a second proposal that contradicts the
/// first. No later agreement repairs it, because the bound the other
/// survivors are computing was already premised on the promise.
#[test]
fn raising_a_promised_fence_is_refused() {
    let mut round = Departure::opened(GONE, 1, SURVIVORS).expect("a surviving family");
    assert_eq!(round.propose(&prefix(GONE, 4), &DotSet::new()), Ok(4));
    assert_eq!(
        round.propose(&prefix(GONE, 4), &DotSet::new()),
        Ok(4),
        "a repeat of the same proposal absorbs"
    );
    assert_eq!(
        round.propose(&prefix(GONE, 6), &DotSet::new()),
        Err(DepartureRefusal::FenceBroken {
            station: GONE,
            promised: 4,
            held: 6,
        })
    );
    assert_eq!(round.bound(), None);
}

/// The round reads the survivors and never the departing member's own
/// claim, at every door.
#[test]
fn the_departing_station_has_no_voice_in_its_own_departure() {
    assert_eq!(
        Departure::opened(GONE, 1, ROSTER),
        Err(DepartureRefusal::SelfDeparture { station: GONE })
    );
    assert_eq!(
        Departure::opened(GONE, 1, []),
        Err(DepartureRefusal::EmptyFamily { station: GONE })
    );
    assert_eq!(
        Departure::opened(GONE, GONE, SURVIVORS),
        Err(DepartureRefusal::UnknownStation { station: GONE }),
        "and it cannot run the round either"
    );
    assert_eq!(
        Departure::opened(GONE, 4, SURVIVORS),
        Err(DepartureRefusal::UnknownStation { station: 4 }),
        "nor can anyone outside the family"
    );
    let mut round = Departure::opened(GONE, 1, SURVIVORS).expect("a surviving family");
    assert_eq!(
        round.fold(&Vouched::trust(GONE, u64::MAX)),
        Err(DepartureRefusal::UnknownStation { station: GONE })
    );
    assert_eq!(
        round.fold(&Vouched::trust(4, 1)),
        Err(DepartureRefusal::UnknownStation { station: 4 })
    );
}

/// Proposals fold by max, so the round is order-robust: duplicated,
/// reordered, and stale proposals absorb and the bound never regresses.
#[test]
fn proposals_absorb_and_the_bound_never_regresses() {
    let mut round = Departure::opened(GONE, 1, SURVIVORS).expect("a surviving family");
    let _ = round
        .propose(&prefix(GONE, 4), &DotSet::new())
        .expect("gap-free");
    for claim in [7, 2, 7] {
        round.fold(&Vouched::trust(2, claim)).expect("a proposal");
    }
    assert_eq!(
        round.try_seal().map(Departed::bound),
        Some(7),
        "the stale restatement of 2 cannot lower the slot"
    );
    round
        .fold(&Vouched::trust(2, 9))
        .expect("a proposal after the seal absorbs");
    assert_eq!(
        round.bound(),
        Some(7),
        "and the sealed attestation is latched"
    );
}

/// **A sealed round proves this replica fenced.** Its own slot is filled by
/// its own door and never from the wire, and the seal waits for it.
///
/// The promise and the number are one act, so a round driven to a `Departed`
/// entirely by reports would hand this replica an attestation it made no
/// promise behind --- and its peers would be sealing over a bound nothing here
/// is holding to. One guard carries it: the local slot refuses reports, so
/// the completeness check cannot pass until the door that fills that slot has
/// run, and both doors that fill it set the fence in the same act.
///
/// It is not equivocation detection, which needs cross-member evidence this
/// crate structurally cannot hold. It is the local guard that a promise is
/// made where it can be kept.
#[test]
fn a_sealed_round_proves_this_replica_fenced() {
    let mut round = Departure::opened(GONE, 1, SURVIVORS).expect("a surviving family");
    assert_eq!(
        round.fold(&Vouched::trust(1, 4)),
        Err(DepartureRefusal::Impersonated { station: 1 }),
        "the local slot is the one no report may fill"
    );
    round
        .fold(&Vouched::trust(2, 3))
        .expect("a peer's proposal");
    assert!(
        round.try_seal().is_none(),
        "and every other slot being full is still not a promise"
    );
    assert_eq!(
        round.admits(d(GONE, u64::MAX)),
        Ok(()),
        "nothing is fenced yet"
    );

    let _ = round
        .propose(&prefix(GONE, 2), &DotSet::new())
        .expect("gap-free");
    assert_eq!(
        round.try_seal().map(Departed::bound),
        Some(3),
        "the bound is the family's, with this replica's own promise in it"
    );
}

/// The recorded promise, not the rebuilt one: `reinstate` re-installs a
/// proposal this station durably made.
///
/// A replica must fence durably *before* emitting a proposal, because peers
/// price their bound on it the moment they hear it. Re-deriving the number
/// from rebuilt state at restart is the one way a crash could lower a fence
/// somebody else is already relying on, so the replay door takes the recorded
/// value and refuses one below a promise in force.
#[test]
fn a_restart_reinstates_the_promise_it_recorded() {
    let mut restarted = Departure::opened(GONE, 1, SURVIVORS).expect("a surviving family");
    restarted.reinstate(4).expect("a recorded proposal");
    assert!(
        restarted.admits(d(GONE, 5)).is_err(),
        "the fence is back where it was promised, not where the rebuilt \
         holding happens to sit"
    );
    restarted
        .reinstate(4)
        .expect("idempotent at the same value");
    assert_eq!(
        restarted.reinstate(2),
        Err(DepartureRefusal::FenceBroken {
            station: GONE,
            promised: 4,
            held: 2,
        }),
        "and a record below the live fence is refused, never absorbed"
    );
    assert_eq!(
        restarted.reinstate(6),
        Err(DepartureRefusal::FenceBroken {
            station: GONE,
            promised: 4,
            held: 6,
        }),
        "and so is one above it: the local proposal is latched, and a replay \
         that could raise a fence is a replay that could unfence traffic"
    );
    restarted
        .fold(&Vouched::trust(2, 6))
        .expect("a peer's proposal");
    assert_eq!(
        restarted.try_seal().map(Departed::bound),
        Some(6),
        "a reinstated promise completes the round exactly as a fresh one does"
    );
    restarted
        .reinstate(4)
        .expect("the recorded proposal still sits inside the agreed bound");
    assert!(
        restarted.admits(d(GONE, 5)).is_ok() && restarted.admits(d(GONE, 7)).is_err(),
        "and replaying it does not move the sealed fence in either direction"
    );
    assert_eq!(
        restarted.reinstate(7),
        Err(DepartureRefusal::FenceBroken {
            station: GONE,
            promised: 6,
            held: 7,
        }),
        "a record above the agreed bound loses to the family's agreement"
    );
}

/// An attestation must **cover** the family it narrows, and coverage is the
/// condition rather than equality.
///
/// What a consumer needs is that every member whose shadow will have to
/// consign the record actually fenced. A round missing one of them agrees a
/// bound that member never promised anything about, and is refused. A round
/// that also ranged over a member since departed has one promise to spare,
/// and is not --- which is what lets an attestation outlive a later
/// departure instead of being invalidated by it, in either order.
#[test]
fn an_attestation_must_cover_the_family_it_narrows() {
    let narrow = attested(&[(1, 4)]);
    assert_eq!(
        narrow.family().collect::<alloc::vec::Vec<_>>(),
        [1],
        "the attestation says whose agreement it is"
    );
    let mut short = settled(&ROSTER, &base());
    assert_eq!(
        short.abandon_attested(&narrow),
        Err(AbandonRefusal::FamilyMismatch { station: GONE }),
        "station 2 never proposed, and this tracker still meets over it"
    );
    assert!(!short.is_abandoned(GONE) && short.attested(GONE).is_none());

    // Two departures: 3 agreed by {1,2}, then 2 agreed by {1} alone.
    let wide = attested(&[(1, 1), (2, 1)]);
    let mut second = Departure::opened(2, 1, [1]).expect("a surviving family");
    let _ = second
        .propose(&prefix(2, 1), &DotSet::new())
        .expect("gap-free");
    let second = second.try_seal().expect("complete").clone();

    let mut tracker = settled(&ROSTER, &base());
    for departed in [&wide, &second] {
        let _ = tracker
            .abandon_attested(departed)
            .expect("each covers the family it narrows when it is agreed");
    }
    assert_eq!(tracker.attested(GONE), Some(1));
    assert_eq!(tracker.attested(2), Some(1));
    assert!(
        tracker.abandon_attested(&wide).is_ok(),
        "and re-declaring the earlier one absorbs, though this tracker has \
         since narrowed past the family that agreed it: coverage survives a \
         later departure, where equality would not"
    );

    let mut backwards = settled(&ROSTER, &base());
    assert_eq!(
        backwards.abandon_attested(&second),
        Err(AbandonRefusal::FamilyMismatch { station: 2 }),
        "the later departure applied first is refused, and rightly: station 3 \
         is still in this tracker's family and promised nothing about it"
    );
}
