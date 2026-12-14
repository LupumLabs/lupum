use super::*;

/// Both doors narrow identically; only the attested one hands a coordinate
/// onward.
#[test]
fn only_the_attested_door_supplies_a_coordinate() {
    let mut bare = settled(&ROSTER, &base());
    let mut attesting = bare.clone();
    let departed = attested(&[(1, 1), (2, 1)]);

    let by_hand = bare.abandon(GONE).expect("a family remains");
    let by_round = attesting
        .abandon_attested(&departed)
        .expect("a family remains");
    assert_eq!(
        by_hand, by_round,
        "the operator's local write-off read is the same either way"
    );
    assert_eq!(bare.watermark(), attesting.watermark());
    assert!(bare.is_abandoned(GONE) && attesting.is_abandoned(GONE));

    assert_eq!(
        bare.attested(GONE),
        None,
        "a bare abandonment supplies none"
    );
    assert_eq!(attesting.attested(GONE), Some(1));
    assert_eq!(attesting.attested(1), None, "and speaks for nobody else");
    assert_eq!(attesting.attested(404), None);
}

/// The agreed coordinate is latched: a second attestation at another bound
/// is refused rather than absorbed.
///
/// Peers may already have sealed over it, and a seal does not roll back.
#[test]
fn re_attesting_at_another_bound_is_refused() {
    let mut stability = settled(&ROSTER, &base());
    let _ = stability
        .abandon_attested(&attested(&[(1, 4), (2, 4)]))
        .expect("a family remains");
    assert!(
        stability
            .abandon_attested(&attested(&[(1, 4), (2, 4)]))
            .is_ok(),
        "the same bound absorbs"
    );
    assert_eq!(
        stability.abandon_attested(&attested(&[(1, 4), (2, 9)])),
        Err(AbandonRefusal::Reattested {
            station: GONE,
            held: 4,
            offered: 9,
        })
    );
    assert_eq!(stability.attested(GONE), Some(4));
}

/// One voice, two vouched proposals: the fork is real, and every shipped
/// check passes on each branch (ruling R-113; the consumer exhibit is alma's
/// MODEL-10 rung, 2026-08-07).
///
/// `Vouched` closes misattribution, never equivocation, so each recipient's
/// vouch is locally genuine. Each round runs every door to a lawful seal,
/// each attestation is join-consistent over the very same family --- coverage
/// and arithmetic cannot tell the branches apart --- and each tracker door
/// accepts the branch it was told. The diverged coordinate is exactly the
/// substitution input the epoch rounds consume. The latch is the one shipped
/// tracker defence, and it needs both branches at one replica; conviction is
/// inherently cross-member evidence. This is why R-86's forcing argument is
/// scoped to crash-only peers (one voice, one value). What the divergence
/// buys at the seal is the next pin's half.
#[test]
fn equivocated_vouches_fork_the_agreed_bound_across_honest_replicas() {
    let sealed_at_one = forked_branch(1, 2, 3, (4, 1));
    let sealed_at_four = forked_branch(4, 1, 5, (1, 2));
    assert_eq!(sealed_at_one.bound(), 3);
    assert_eq!(sealed_at_four.bound(), 5);
    assert_ne!(
        sealed_at_one, sealed_at_four,
        "the fork is real and locally invisible"
    );

    // Coverage and arithmetic accept both branches over the same family.
    let mut tracker_one = settled(&WIDE, &wide_base());
    let mut tracker_four = settled(&WIDE, &wide_base());
    let _ = tracker_one
        .abandon_attested(&sealed_at_one)
        .expect("the first branch passes every shipped check");
    let _ = tracker_four
        .abandon_attested(&sealed_at_four)
        .expect("so does the second");
    assert_eq!(tracker_one.attested(GONE), Some(3));
    assert_eq!(
        tracker_four.attested(GONE),
        Some(5),
        "two honest replicas now hold different substitution inputs"
    );

    // The latch fires only where both branches meet.
    assert_eq!(
        tracker_one.abandon_attested(&sealed_at_four),
        Err(AbandonRefusal::Reattested {
            station: GONE,
            held: 3,
            offered: 5,
        })
    );
}

/// The wide fixture of the S394 fork: family `{1, 2, 4}` survives station
/// `GONE`, and station 2 is the equivocator.
const WIDE: [u32; 4] = [1, 2, 3, 4];
const FAMILY: [u32; 3] = [1, 2, 4];

fn wide_base() -> Cut {
    Cut::from_witnessed(vector(&[(1, 1), (2, 1), (3, 1), (4, 1)]))
}

/// One branch of the fork: `own`'s round driven to a lawful seal on the
/// story station 2 told it, with the honest `peer`'s true proposal beside.
fn forked_branch(own: u32, own_prefix: u64, liar_claim: u64, peer: (u32, u64)) -> Departed {
    let mut round = Departure::opened(GONE, own, FAMILY).expect("a surviving family");
    assert_eq!(
        round.propose(&prefix(GONE, own_prefix), &DotSet::new()),
        Ok(own_prefix)
    );
    round
        .fold(&Vouched::trust(2, liar_claim))
        .expect("the audience folds the story it was told");
    round
        .fold(&Vouched::trust(peer.0, peer.1))
        .expect("the honest peer folds");
    round.try_seal().expect("complete").clone()
}

/// A settled wide tracker holding one branch of the fork.
fn forked_tracker(branch: &Departed) -> Stability {
    let mut tracker = settled(&WIDE, &wide_base());
    let _ = tracker
        .abandon_attested(branch)
        .expect("each branch passes every shipped check");
    tracker
}

/// Drives one fork branch's window to wherever the watermark lets it get:
/// every family member reports and confirms `delivered`, `own` adopts, and
/// the seal fires only where the substituted coordinate is covered. The
/// machine and its window survive the return, so a wedged branch can
/// continue through later tracker state instead of being reset away.
fn drive_branch(
    tracker: &mut Stability,
    delivered: &Cut,
    own: (u32, u64),
) -> (Epochs, crate::metis::EpochAddress, SealOutcome) {
    let mut epochs = Epochs::new(WIDE, horizon());
    let declaration = epochs
        .declare(DECLARATION, rank(), tracker, &Cut::bottom())
        .expect("the settled watermark licenses the declaration");
    let epoch = declaration.address();
    for station in FAMILY {
        tracker
            .report_cut(crate::metis::Vouched::trust(station, delivered))
            .expect("on roster");
        epochs
            .confirm(epoch, &Vouched::trust(station, delivered.clone()))
            .expect("a confirmation for the delivered declaration");
    }
    let sealed = seal_attempt(&mut epochs, epoch, tracker, delivered, own);
    (epochs, epoch, sealed)
}

/// Where one seal attempt stopped: the observable the fork pin compares.
#[derive(Debug)]
enum SealOutcome {
    /// The window sealed this record.
    Sealed(SealedEpoch),
    /// The winner latched and adoption ran, but the watermark still holds
    /// the seal.
    AdoptedUnsealed,
    /// No winner ever latched: the bare, unnamed stall.
    Unconfirmed,
}

/// One attempt at the adoption round and the seal, on whatever the window
/// currently holds. Attested stations are substituted, never reported.
fn seal_attempt(
    epochs: &mut Epochs,
    epoch: crate::metis::EpochAddress,
    tracker: &Stability,
    delivered: &Cut,
    own: (u32, u64),
) -> SealOutcome {
    match epochs.adopt(own.0, own.1, tracker) {
        Ok(_) => {
            for station in FAMILY {
                if station == own.0 || tracker.attested(station).is_some() {
                    continue;
                }
                epochs
                    .adopt_report(
                        epoch,
                        &Vouched::trust(station, delivered.as_vector().get(station)),
                    )
                    .expect("an adoption report for a delivered candidate");
            }
            epochs
                .try_seal(tracker)
                .cloned()
                .map_or(SealOutcome::AdoptedUnsealed, SealOutcome::Sealed)
        }
        Err(EpochRefusal::Unconfirmed) => SealOutcome::Unconfirmed,
        Err(other) => panic!("only the missing winner may stall: {other:?}"),
    }
}

/// The fork at the seal: the watermark invariant contains it in the
/// stationary family, and a chained departure escapes the containment
/// (ruling R-113, the gate review's own finding driven whole).
///
/// Repair carries every survivor to the true join, so every report covers 3
/// and, while the disagreeing survivor stands in the family, no report can
/// ever cover 5: the lower branch seals, the higher never latches a winner,
/// and no refusal names the liar --- an unattributed stall. Then the escape:
/// the liar's own proposal of 5 is the servability evidence
/// `StrandsAttestation` accepts, so replica 4 lawfully evicts replica 1;
/// where the liar's true holding was 5 (the lie to replica 1 was the
/// understatement), repair honestly completes the narrowed family through
/// it; and the high branch seals a generation the low branch already sealed
/// differently. A genuine record fork with no report forgery, bought by two
/// self-report channels composing --- the possession proposal (classified
/// by R-113) and the cut report (whose lying form R-88 already prices). The
/// recorded-eviction charter closes the schedule at its first step: under
/// exact-match assent no branch seals before conviction, so the cascade
/// never mints divergent records among honest members.
#[test]
fn the_watermark_contains_the_fork_and_a_chained_departure_escapes_it() {
    let mut tracker_one = forked_tracker(&forked_branch(1, 2, 3, (4, 1)));
    let mut tracker_four = forked_tracker(&forked_branch(4, 1, 5, (1, 2)));
    let repaired = Cut::from_witnessed(vector(&[(1, 2), (2, 1), (4, 1), (GONE, 3)]));
    let (_, low_epoch, low_outcome) = drive_branch(&mut tracker_one, &repaired, (1, 2));
    let SealOutcome::Sealed(sealed_low) = low_outcome else {
        panic!("the lower branch seals: the watermark covers its substituted bound");
    };
    assert_eq!(
        sealed_low.sealed_join().get(GONE),
        3,
        "at the agreed bound the family can actually hold"
    );
    let (mut high_epochs, high_epoch, wedged) = drive_branch(&mut tracker_four, &repaired, (4, 1));
    assert!(
        matches!(wedged, SealOutcome::Unconfirmed),
        "the higher branch never latches a winner while the family that \
         priced the bound stands: its confirmation join substitutes 5, \
         above any watermark the disagreeing survivor's honest report \
         admits, and the stall is the bare pre-latch Unconfirmed, naming \
         nobody: {wedged:?}"
    );

    // The escape: evict the disagreeing survivor on the liar's evidence.
    let mut second = Departure::opened(1, 4, [2, 4]).expect("the narrowed family opens");
    assert_eq!(second.propose(&prefix(1, 2), &DotSet::new()), Ok(2));
    second
        .fold(&Vouched::trust(2, 2))
        .expect("the liar cooperates with the eviction it enabled");
    let first_evicted = second.try_seal().expect("complete").clone();
    let _ = tracker_four
        .abandon_attested(&first_evicted)
        .expect("the liar's proposal of 5 is the servability evidence");

    // The SAME window continues: repair honestly completes the narrowed
    // family through the liar's true holding, the re-confirmations absorb
    // and raise, and the very address that wedged now seals.
    let delivered_high = Cut::from_witnessed(vector(&[(1, 2), (2, 1), (4, 1), (GONE, 5)]));
    for station in [2, 4] {
        tracker_four
            .report_cut(crate::metis::Vouched::trust(station, &delivered_high))
            .expect("on roster");
        high_epochs
            .confirm(high_epoch, &Vouched::trust(station, delivered_high.clone()))
            .expect("a re-confirmation absorbs and raises");
    }
    let outcome = seal_attempt(
        &mut high_epochs,
        high_epoch,
        &tracker_four,
        &delivered_high,
        (4, 1),
    );
    let SealOutcome::Sealed(sealed_high) = outcome else {
        panic!("the chained departure un-caps the meet and the wedged window itself seals");
    };
    assert_eq!(
        low_epoch, high_epoch,
        "one declaration, one epoch address: the fork is within a single \
         generation, not across two"
    );
    assert_eq!(sealed_high.sealed_join().get(GONE), 5);
    assert_ne!(
        sealed_high.sealed_join().get(GONE),
        sealed_low.sealed_join().get(GONE),
        "two honest replicas hold sealed records at the same address that \
         disagree at the departed coordinate: the fork the charter's \
         assent door refuses at its first step"
    );
}

/// The attested door inherits `abandon`'s guards unchanged, and orders its
/// own refusals so each answers the question the caller asked.
///
/// Off the roster first, because nothing else is meaningful about a
/// non-member --- an attestation naming any family at all still cannot
/// install the belief that a stranger was a member. Then the latch. Then the
/// family, which is a fact about the attestation rather than about the
/// station. And `LastSurvivor` still fires underneath all three.
#[test]
fn the_attested_door_still_guards_the_family() {
    let mut stability = Stability::new(SURVIVORS);
    assert_eq!(
        stability.abandon_attested(&attested(&[(1, 1)])),
        Err(AbandonRefusal::UnknownStation { station: GONE }),
        "off the roster, and the narrow family it names does not change that"
    );
    let mut pair = settled(&SURVIVORS, &base());
    let _ = pair.abandon(2).expect("a family remains");
    let mut round = Departure::opened(1, 2, [2]).expect("a surviving family");
    let _ = round
        .propose(&prefix(1, 3), &DotSet::new())
        .expect("gap-free");
    let last = round.try_seal().expect("complete").clone();
    assert_eq!(
        pair.abandon_attested(&last),
        Err(AbandonRefusal::LastSurvivor { station: 1 }),
        "an attestation does not license emptying the family"
    );
    assert_eq!(pair.attested(1), None, "and records nothing when refused");
    assert!(!pair.is_abandoned(1), "nor narrows anything");
}

/// A later departure that would strand an earlier attested bound is refused.
///
/// An attestation promises that some survivor still holds everything below
/// its bound --- that is what lets the survivors complete each other, and
/// what a sealed record naming that coordinate depends on. Narrow past the
/// only member that can serve it and the promise is broken with no way back:
/// the meet at the departed coordinate can never reach the bound.
///
/// Servability has two arms because they answer at different times. A
/// *proposal* is evidence of holding at round time, which no later report can
/// supply; a *report* is evidence of holding now, which is how the condition
/// clears once the repair lane has carried the traffic to somebody else.
#[test]
fn a_departure_that_would_strand_an_attested_bound_is_refused() {
    // Only station 2 proposed through the bound, so only station 2 is known
    // to hold what the attestation writes the fleet's coverage down to.
    let mut stability = settled(&ROSTER, &base());
    let _ = stability
        .abandon_attested(&attested(&[(1, 1), (2, 5)]))
        .expect("a family remains");
    assert_eq!(stability.attested(GONE), Some(5));

    assert_eq!(
        stability.abandon(2),
        Err(AbandonRefusal::StrandsAttestation {
            station: 2,
            stranded: GONE,
        }),
        "station 2 is the only member that can still serve the agreed bound"
    );
    assert!(!stability.is_abandoned(2), "and the tracker is unchanged");

    // It clears the moment another survivor reports that far: the report arm
    // is how the repair lane unblocks the proposal arm.
    stability
        .report_cut(crate::metis::Vouched::trust(
            1,
            &Cut::from_witnessed(vector(&[(1, 1), (2, 1), (GONE, 5)])),
        ))
        .expect("on roster");
    let _ = stability
        .abandon(2)
        .expect("station 1 can serve what station 2 was holding alone");

    // And installing is guarded from the other end, by the join rather than
    // by servability: a bound that rested on a member since departed is not
    // one the remaining family agreed, so it is refused as it arrives.
    let mut late = settled(&ROSTER, &base());
    let _ = late.abandon(2).expect("a family remains");
    assert_eq!(
        late.abandon_attested(&attested(&[(1, 1), (2, 9)])),
        Err(AbandonRefusal::FamilyMismatch { station: GONE }),
        "station 2 proposed the 9 and station 2 has already left, so the \
         family that remains would have agreed 1"
    );
    assert!(late.attested(GONE).is_none() && !late.is_abandoned(GONE));

    // And re-declaring an existing departure absorbs, ahead of every
    // condition about what a removal would cost: this one is not a removal.
    let mut again = settled(&ROSTER, &base());
    let _ = again
        .abandon_attested(&attested(&[(1, 1), (2, 5)]))
        .expect("a family remains");
    let _ = again
        .abandon_attested(&attested(&[(1, 1), (2, 5)]))
        .expect("idempotent");
    let _ = again.abandon(GONE).expect("and so is the bare door");
}

/// Two departures agreed concurrently can each be the only server of the
/// other's bound, and the second is **refused, not fatal**.
///
/// The schedule is honest: each round seals over its own family, and whichever
/// attestation the tracker takes first removes the sole server of the other's.
/// The refusal is the design working --- taking both would leave a coordinate
/// no survivor can ever reach --- and it clears the moment a remaining member
/// reports through the stranded bound.
#[test]
fn concurrent_departures_that_strand_each_other_refuse_rather_than_wedge() {
    let mut round_for_two = Departure::opened(2, 1, [1, GONE]).expect("a surviving family");
    let _ = round_for_two
        .propose(&DotSet::new(), &DotSet::new())
        .expect("holding nothing of 2");
    round_for_two
        .fold(&Vouched::trust(GONE, 5))
        .expect("the other survivor holds it to 5");
    let two = round_for_two.try_seal().expect("complete").clone();

    let three = attested(&[(1, 0), (2, 5)]);

    let mut stability = settled(&ROSTER, &base());
    let _ = stability
        .abandon_attested(&three)
        .expect("the first one applies");
    assert_eq!(
        stability.abandon_attested(&two),
        Err(AbandonRefusal::FamilyMismatch { station: 2 }),
        "and the second rested on a member that has now left, so the family \
         that remains never agreed its bound"
    );
    assert!(!stability.is_abandoned(2), "recoverably: nothing moved");

    // The cure is the repair lane and then a fresh round. Station 1 must
    // first come to hold what the pair were holding alone --- otherwise
    // letting station 2 go would strand station 3's bound as well --- and
    // then it can propose on its own authority over the family that is
    // actually there.
    stability
        .report_cut(crate::metis::Vouched::trust(
            1,
            &Cut::from_witnessed(vector(&[(1, 1), (2, 1), (GONE, 5)])),
        ))
        .expect("on roster");
    let mut again = Departure::opened(2, 1, [1]).expect("a surviving family");
    let _ = again
        .propose(&prefix(2, 5), &DotSet::new())
        .expect("gap-free after repair");
    let two_again = again.try_seal().expect("complete").clone();
    let _ = stability
        .abandon_attested(&two_again)
        .expect("a round over the family that remains binds");
    assert_eq!(stability.attested(2), Some(5));
}

/// **The agreement law.** Two rounds for the same station over different
/// families must not leave two replicas holding different bounds.
///
/// Coverage alone admits a round that ranged *wider*, and a wider round can
/// agree a higher bound because a member since departed proposed it. Two
/// honest replicas holding different such rounds would then substitute
/// different coordinates into their seal records over the same surviving
/// family: one seals, the other waits forever for a watermark its own fence
/// permanently refuses. So the bound must be the join over the family that
/// *remains*, which every replica computes the same way.
#[test]
fn a_wider_rounds_higher_bound_is_not_the_remaining_familys_agreement() {
    const WIDE: [u32; 4] = [1, 2, 3, 4];
    let narrow = attested(&[(1, 1), (2, 1)]);

    let mut wider = Departure::opened(GONE, 1, [1, 2, 4]).expect("a surviving family");
    let _ = wider
        .propose(&prefix(GONE, 1), &DotSet::new())
        .expect("gap-free");
    wider.fold(&Vouched::trust(2, 1)).expect("a proposal");
    wider
        .fold(&Vouched::trust(4, 5))
        .expect("station 4 holds more of it");
    let wider = wider.try_seal().expect("complete").clone();
    assert_eq!(wider.bound(), 5, "the wider round agrees the higher bound");
    assert_eq!(narrow.bound(), 1);

    // Station 4 leaves first at both replicas, so both now meet over {1,2}.
    let mut holding_narrow = Stability::new(WIDE);
    let mut holding_wider = Stability::new(WIDE);
    for tracker in [&mut holding_narrow, &mut holding_wider] {
        for station in WIDE {
            tracker
                .report_cut(crate::metis::Vouched::trust(station, &base()))
                .expect("on roster");
        }
        let mut leaving = Departure::opened(4, 1, [1, 2, GONE]).expect("a surviving family");
        let _ = leaving
            .propose(&DotSet::new(), &DotSet::new())
            .expect("holding nothing of station 4");
        for station in [2, GONE] {
            leaving
                .fold(&Vouched::trust(station, 0))
                .expect("a proposal");
        }
        let leaving = leaving.try_seal().expect("complete").clone();
        let _ = tracker
            .abandon_attested(&leaving)
            .expect("nothing of station 4's is written off");
    }

    let _ = holding_narrow
        .abandon_attested(&narrow)
        .expect("the round over exactly this family binds");
    assert_eq!(
        holding_wider.abandon_attested(&wider),
        Err(AbandonRefusal::FamilyMismatch { station: GONE }),
        "and the wider round does not, because its bound rested on station 4"
    );
    let _ = holding_wider
        .abandon_attested(&narrow)
        .expect("its only route to this departure is the round both families agree");
    assert_eq!(
        holding_narrow.attested(GONE),
        holding_wider.attested(GONE),
        "so both replicas retain the same bound over the same family"
    );
}
