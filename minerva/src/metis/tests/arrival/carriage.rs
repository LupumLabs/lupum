use super::*;

/// A declaration tags exactly a complete round: an incomplete one
/// declares plain, and the tag is never a separate caller act.
#[test]
fn a_declaration_tags_only_a_complete_round() {
    let (mut fleet, base, stability) = founded();
    let endorsement = fleet[0]
        .open_arrival(boundary(base), COMMIT, 1, &stability)
        .expect("the round opens");
    let _ = fleet[1]
        .open_arrival(boundary(base), COMMIT, 2, &stability)
        .expect("the peer opens");
    let reported = cut(&[(1, 5), (2, 5)]);
    let risen = tracker(&ROSTER, &reported);
    let plain = fleet[1]
        .declare(d(2, 6), Kairos::new(6, 0, 2, 0u16), &risen, &reported)
        .expect("an incomplete round licenses nothing");
    assert!(plain.admission().is_none());
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, endorsement), &stability)
        .expect("the peer endorsement folds");
    let tagged = fleet[0]
        .declare(d(1, 6), Kairos::new(6, 0, 1, 0u16), &risen, &reported)
        .expect("a complete round tags");
    assert_eq!(tagged.admission(), Some(&boundary(base)));
}

/// The whole of the design in one exhibit: the round completes at both
/// members, the winner carries the boundary, both seal the identical
/// admission-bearing record, the roster widens at the boundary, the round
/// is consumed, and the next window waits for the joiner --- arrival
/// spends liveness, which is what admitting means.
#[test]
fn the_winner_carries_the_admission_and_the_roster_widens_at_the_seal() {
    let (mut fleet, base, _) = founded();
    let reported = cut(&[(1, 5), (2, 5)]);
    let stability = tracker(&ROSTER, &reported);
    let a = fleet[0]
        .open_arrival(boundary(base), COMMIT, 1, &stability)
        .expect("the round opens at 1");
    let b = fleet[1]
        .open_arrival(boundary(base), COMMIT, 2, &stability)
        .expect("the round opens at 2");
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, b), &stability)
        .expect("2's endorsement folds at 1");
    fleet[1]
        .fold_endorsement(&Vouched::trust(1, a), &stability)
        .expect("1's endorsement folds at 2");
    let declaration = fleet[0]
        .declare(d(1, 6), Kairos::new(6, 0, 1, 0u16), &stability, &reported)
        .expect("the complete round tags the declaration");
    assert_eq!(declaration.admission(), Some(&boundary(base)));
    fleet[1]
        .deliver(declaration.clone(), &stability, &reported)
        .expect("the tagged candidate validates on agreed inputs");
    let winner = declaration.address();
    let delivered = cut(&[(1, 6), (2, 5)]);
    let risen = tracker(&ROSTER, &delivered);
    let mut records = Vec::new();
    for (index, machine) in fleet.iter_mut().enumerate() {
        for &station in &ROSTER {
            machine
                .confirm(winner, &Vouched::trust(station, delivered.clone()))
                .expect("a confirmation folds");
        }
        let own = ROSTER[index];
        let _ = machine
            .adopt(own, if own == 1 { 6 } else { 5 }, &risen)
            .expect("the assent is this machine's own endorsement");
        for &station in &ROSTER {
            if station != own {
                machine
                    .adopt_report(
                        winner,
                        &Vouched::trust(station, if station == 1 { 6 } else { 5 }),
                    )
                    .expect("a peer adoption folds");
            }
        }
        let sealed = machine
            .try_seal(&risen)
            .expect("the adoption round is complete")
            .clone();
        assert_eq!(sealed.admission(), Some(&boundary(base)));
        records.push(SealRecord::from_sealed(&sealed).to_bytes());
    }
    assert_eq!(records[0], records[1], "one window, one record, both wide");
    for machine in &fleet {
        assert!(
            machine.roster().any(|station| station == JOINER),
            "the joiner is a member from the successor generation"
        );
        assert!(machine.arrival().is_none(), "the seal consumed the round");
    }
    // The widened rounds wait for the joiner: a window over the wider
    // roster cannot even latch until station 3 confirms.
    let reported = cut(&[(1, 6), (2, 5), (3, 5)]);
    let wide = tracker(&[1, 2, 3], &reported);
    let next = fleet[0]
        .declare(d(1, 7), Kairos::new(7, 0, 1, 0u16), &wide, &reported)
        .expect("the next window opens over the widened roster");
    let address = next.address();
    let delivered = cut(&[(1, 7), (2, 5), (3, 5)]);
    let risen = tracker(&[1, 2, 3], &delivered);
    for &station in &ROSTER {
        fleet[0]
            .confirm(address, &Vouched::trust(station, delivered.clone()))
            .expect("an incumbent confirmation folds");
    }
    assert_eq!(
        fleet[0].adopt(1, 7, &risen),
        Err(EpochRefusal::Unconfirmed),
        "the round ranges over the joiner now"
    );
    fleet[0]
        .confirm(address, &Vouched::trust(JOINER, delivered))
        .expect("the joiner's confirmation folds");
    let _ = fleet[0]
        .adopt(1, 7, &risen)
        .expect("the joiner's testimony completes the round");
}

/// The late-completing round and the incomplete round, in one schedule
/// (falsifiers 2 and 5): a plain winner seals, the round --- complete or
/// not --- dies with its base, absence from the record is total, and the
/// stale endorsement is structurally unspendable (`Elapsed`).
#[test]
fn a_plain_seal_supersedes_the_round_and_the_admission_costs_itself() {
    let (mut fleet, base, _) = founded();
    let reported = cut(&[(1, 5), (2, 5)]);
    let stability = tracker(&ROSTER, &reported);
    // The window opens plain first: the winner declared before the round
    // completed.
    let plain = fleet[0]
        .declare(d(1, 6), Kairos::new(6, 0, 1, 0u16), &stability, &reported)
        .expect("the plain window opens");
    let a = fleet[0]
        .open_arrival(boundary(base), COMMIT, 1, &stability)
        .expect("a round may open mid-window");
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, a), &stability)
        .expect("the round completes mid-window");
    assert!(fleet[0].arrival().expect("held").complete());
    let winner = plain.address();
    let delivered = cut(&[(1, 6), (2, 5)]);
    let risen = tracker(&ROSTER, &delivered);
    for &station in &ROSTER {
        fleet[0]
            .confirm(winner, &Vouched::trust(station, delivered.clone()))
            .expect("a confirmation folds");
    }
    let _ = fleet[0].adopt(1, 6, &risen).expect("adoption");
    fleet[0]
        .adopt_report(winner, &Vouched::trust(2, 5))
        .expect("the peer adoption folds");
    let sealed = fleet[0]
        .try_seal(&risen)
        .expect("the plain window seals")
        .clone();
    assert!(
        sealed.admission().is_none(),
        "the late-completing round cannot catch the sealed window"
    );
    assert!(
        !fleet[0].roster().any(|station| station == JOINER),
        "absence is total: no partial admission"
    );
    assert!(
        fleet[0].arrival().is_none(),
        "the plain seal superseded the round"
    );
    // The old base is spent: re-agreeing over it refuses terminally, and
    // the cure is the new base.
    assert_eq!(
        fleet[0].open_arrival(boundary(base), COMMIT, 1, &stability),
        Err(ArrivalRefusal::Elapsed {
            base: base.generation(),
            newest: base.generation() + 1,
        })
    );
    let renewed = sealed.declaration();
    assert!(
        fleet[0]
            .open_arrival(boundary(renewed), COMMIT, 1, &stability)
            .is_ok(),
        "the arrival re-agrees over the base the fleet is at"
    );
}

/// The unassenting member (falsifier 1): a tagged winner is refused at
/// the adopt door of a machine that never endorsed --- loudly, before any
/// seal exists --- and endorsing is the cure.
#[test]
fn a_tagged_winner_is_refused_without_this_machines_own_endorsement() {
    let (mut fleet, base, _) = founded();
    let reported = cut(&[(1, 5), (2, 5)]);
    let stability = tracker(&ROSTER, &reported);
    let a = fleet[0]
        .open_arrival(boundary(base), COMMIT, 1, &stability)
        .expect("the round opens at 1");
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, a), &stability)
        .expect("2's endorsement folds at 1");
    let declaration = fleet[0]
        .declare(d(1, 6), Kairos::new(6, 0, 1, 0u16), &stability, &reported)
        .expect("the complete round tags");
    // Machine 2 has not opened its round: honest schedules cannot reach
    // this (its endorsement is in the complete round), so this is the
    // liar's price rehearsed with honest hands.
    fleet[1]
        .deliver(declaration.clone(), &stability, &reported)
        .expect("agreed inputs validate");
    let winner = declaration.address();
    let delivered = cut(&[(1, 6), (2, 5)]);
    let risen = tracker(&ROSTER, &delivered);
    for &station in &ROSTER {
        fleet[1]
            .confirm(winner, &Vouched::trust(station, delivered.clone()))
            .expect("a confirmation folds");
    }
    assert_eq!(
        fleet[1].adopt(2, 5, &risen),
        Err(EpochRefusal::UnassentedAdmission { winner }),
        "no assent without this machine's own endorsement"
    );
    let _ = fleet[1]
        .open_arrival(boundary(base), COMMIT, 2, &stability)
        .expect("endorsing is the cure");
    let _ = fleet[1]
        .adopt(2, 5, &risen)
        .expect("the endorsement is the assent");
}

/// The stated-limitation exhibit: a fabricated boundary --- a tag whose
/// round no honest member joined --- wedges the window before any seal
/// exists. The liar buys a loud stall the N-of-N posture already grants
/// any member, never an agreed wrong record.
#[test]
fn a_fabricated_boundary_wedges_the_window_before_any_seal() {
    let (mut fleet, base, _) = founded();
    let reported = cut(&[(1, 5), (2, 5)]);
    let stability = tracker(&ROSTER, &reported);
    // The liar (station 2) forges station 1's endorsement to itself: the
    // caller-side `Vouched::trust` assertion is exactly the trust seam
    // the crate documents, and lying to it is the crate's model of a
    // Byzantine caller.
    let forged = fleet[1]
        .open_arrival(boundary(base), COMMIT, 2, &stability)
        .expect("the liar's round opens");
    fleet[1]
        .fold_endorsement(&Vouched::trust(1, forged), &stability)
        .expect("the forged endorsement folds at the liar");
    let declaration = fleet[1]
        .declare(d(2, 6), Kairos::new(6, 0, 2, 0u16), &stability, &reported)
        .expect("the liar's machine believes its round");
    assert!(declaration.admission().is_some());
    fleet[0]
        .deliver(declaration.clone(), &stability, &reported)
        .expect("agreed inputs cannot expose the forgery");
    let winner = declaration.address();
    let delivered = cut(&[(1, 5), (2, 6)]);
    let risen = tracker(&ROSTER, &delivered);
    for &station in &ROSTER {
        fleet[0]
            .confirm(winner, &Vouched::trust(station, delivered.clone()))
            .expect("a confirmation folds");
    }
    assert_eq!(
        fleet[0].adopt(1, 5, &risen),
        Err(EpochRefusal::UnassentedAdmission { winner }),
        "the honest member never endorsed and refuses"
    );
    // The honest member never adopts, so the winner's adoption round can
    // never complete: no seal exists on either side, and nothing is
    // retained. The wedge is the exhibit.
    assert!(fleet[0].try_seal(&risen).is_none());
    assert!(fleet[0].roster().all(|station| station != JOINER));
}

/// Deliver validates a tagged candidate on agreed inputs, identically
/// everywhere: a foreign base refuses as discord, and a joiner already on
/// the receiving roster refuses as presence.
#[test]
fn deliver_refuses_a_tagged_candidate_on_agreed_inputs() {
    let (mut fleet, base, _) = founded();
    let reported = cut(&[(1, 5), (2, 5)]);
    let stability = tracker(&ROSTER, &reported);
    // A machine with a different first record: its own declaration won.
    let mut foreign = alloc::vec![Epochs::new(ROSTER, horizon())];
    let other = {
        let reported = cut(&[(1, 4), (2, 4)]);
        let stability = tracker(&ROSTER, &reported);
        let declaration = foreign[0]
            .declare(
                d(2, 5),
                Kairos::new(5, 0, 2, 0u16),
                &stability,
                &Cut::bottom(),
            )
            .expect("the foreign fleet declares");
        let winner = declaration.address();
        let delivered = cut(&[(1, 5), (2, 5)]);
        let risen = tracker(&ROSTER, &delivered);
        for &station in &ROSTER {
            foreign[0]
                .confirm(winner, &Vouched::trust(station, delivered.clone()))
                .expect("confirmation");
        }
        let _ = foreign[0].adopt(2, 5, &risen).expect("adoption");
        foreign[0]
            .adopt_report(winner, &Vouched::trust(1, 5))
            .expect("peer adoption");
        foreign[0].try_seal(&risen).expect("seals").declaration()
    };
    let e = foreign[0]
        .open_arrival(boundary(other), COMMIT, 2, &stability)
        .expect("the foreign round opens");
    foreign[0]
        .fold_endorsement(&Vouched::trust(1, e), &stability)
        .expect("completes");
    let tagged = foreign[0]
        .declare(d(2, 6), Kairos::new(6, 0, 2, 0u16), &stability, &reported)
        .expect("tags over the foreign base");
    assert_eq!(
        fleet[0].deliver(tagged, &stability, &reported),
        Err(EpochRefusal::AdmissionBaseDiscord {
            offered: other,
            sealed: Some(base),
        }),
        "a boundary founded on a record this machine did not seal refuses"
    );
    // A machine whose construction roster already holds the joiner ---
    // reachable through the bootstrap door, whose containment is a subset
    // check --- refuses the same candidate as presence.
    let mut wide = {
        let record = SealRecord::from_sealed(fleet[0].newest_sealed().expect("retained"));
        let proof = LineageProofRecord::try_new(alloc::vec![LineageProofEntry::new(
            record,
            LineageNode::new([0u8; 32]),
        )])
        .expect("one entry");
        let ground = verified_ground([1, 2, JOINER], [1, 2, JOINER], proof);
        Epochs::bootstrap(&ground, horizon()).expect("containment is monotone")
    };
    let e = fleet[0]
        .open_arrival(boundary(base), COMMIT, 1, &stability)
        .expect("the round opens");
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, e), &stability)
        .expect("completes");
    let tagged = fleet[0]
        .declare(d(1, 6), Kairos::new(6, 0, 1, 0u16), &stability, &reported)
        .expect("tags");
    assert_eq!(
        wide.deliver(tagged, &stability, &reported),
        Err(EpochRefusal::AdmissionAlreadyPresent { station: JOINER })
    );
}

/// The split tag (falsifier 3): an equivocating declarer ships two
/// contents under one dot, and buys exactly the seal-record fork an
/// equivocated declaration already buys --- byte-distinct under the
/// record spelling, same address, caught at the same certificate layer.
#[test]
fn an_equivocated_tag_buys_the_fork_an_equivocated_declaration_already_buys() {
    let (mut fleet, base, _) = founded();
    let reported = cut(&[(1, 5), (2, 5)]);
    let stability = tracker(&ROSTER, &reported);
    // Two spellings of "the same" declaration: the liar's machine twin
    // with a complete round tags; a twin without one declares plain.
    let mut liar_tagged = fleet[0].clone();
    let e = liar_tagged
        .open_arrival(boundary(base), COMMIT, 2, &stability)
        .expect("opens");
    liar_tagged
        .fold_endorsement(&Vouched::trust(1, e), &stability)
        .expect("completes");
    let tagged = liar_tagged
        .declare(d(2, 6), Kairos::new(6, 0, 2, 0u16), &stability, &reported)
        .expect("tags");
    let plain = fleet[1]
        .clone()
        .declare(d(2, 6), Kairos::new(6, 0, 2, 0u16), &stability, &reported)
        .expect("declares plain");
    assert_eq!(tagged.address(), plain.address(), "one dot, two contents");
    let winner = tagged.address();
    // Machine 1 receives the tagged spelling and assents; machine 2
    // receives the plain one.
    let a = fleet[0]
        .open_arrival(boundary(base), COMMIT, 1, &stability)
        .expect("opens");
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, a), &stability)
        .expect("completes");
    fleet[0]
        .deliver(tagged, &stability, &reported)
        .expect("the tagged spelling validates");
    fleet[1]
        .deliver(plain, &stability, &reported)
        .expect("the plain spelling validates");
    let delivered = cut(&[(1, 5), (2, 6)]);
    let risen = tracker(&ROSTER, &delivered);
    let mut spellings = Vec::new();
    for (index, machine) in fleet.iter_mut().enumerate() {
        for &station in &ROSTER {
            machine
                .confirm(winner, &Vouched::trust(station, delivered.clone()))
                .expect("confirmation");
        }
        let own = ROSTER[index];
        let _ = machine
            .adopt(own, if own == 2 { 6 } else { 5 }, &risen)
            .expect("adoption");
        for &station in &ROSTER {
            if station != own {
                machine
                    .adopt_report(
                        winner,
                        &Vouched::trust(station, if station == 2 { 6 } else { 5 }),
                    )
                    .expect("peer adoption");
            }
        }
        let sealed = machine.try_seal(&risen).expect("seals").clone();
        spellings.push(SealRecord::from_sealed(&sealed).to_bytes());
    }
    assert_eq!(
        fleet[0].newest_sealed().expect("sealed").declaration(),
        fleet[1].newest_sealed().expect("sealed").declaration(),
        "one address"
    );
    assert_ne!(
        spellings[0], spellings[1],
        "two records, byte-distinct under the record spelling"
    );
}

/// The gate's acceptance test (falsifier 7, the schedule R-88's fourth
/// review round named): a departure attestation applied at one honest
/// replica mid-window and not yet at the other cannot split the record.
/// The admission reads only the winner; the substituted and spoken values
/// coincide by R-86's forcing argument; the records are byte-identical.
#[test]
fn a_racing_departure_attestation_cannot_split_the_record() {
    let roster = [1u32, 2, 3];
    let mut fleet = alloc::vec![
        Epochs::new(roster, horizon()),
        Epochs::new(roster, horizon()),
    ];
    let base = seal_first(&mut fleet, &roster);
    let reported = cut(&[(1, 5), (2, 5), (3, 5)]);
    let mut stability_a = tracker(&roster, &reported);
    let stability_b = tracker(&roster, &reported);
    let admission = Admission::new(base, [4]).expect("one joiner");
    // The round completes at both machines --- station 3 endorsed before
    // departing.
    let a = fleet[0]
        .open_arrival(admission.clone(), COMMIT, 1, &stability_a)
        .expect("opens at 1");
    let b = fleet[1]
        .open_arrival(admission.clone(), COMMIT, 2, &stability_b)
        .expect("opens at 2");
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, b.clone()), &stability_a)
        .expect("folds");
    fleet[0]
        .fold_endorsement(&Vouched::trust(3, a.clone()), &stability_a)
        .expect("3's endorsement folds at 1");
    fleet[1]
        .fold_endorsement(&Vouched::trust(1, a), &stability_b)
        .expect("folds");
    fleet[1]
        .fold_endorsement(&Vouched::trust(3, b), &stability_b)
        .expect("3's endorsement folds at 2");
    let declaration = fleet[0]
        .declare(d(1, 6), Kairos::new(6, 0, 1, 0u16), &stability_a, &reported)
        .expect("the complete round tags");
    fleet[1]
        .deliver(declaration.clone(), &stability_b, &reported)
        .expect("validates");
    let winner = declaration.address();
    // Station 3 departs. The survivors' round agrees the bound 5, and the
    // attestation lands at machine 1 *mid-window*; machine 2 keeps
    // folding 3's real reports at the same values --- the only values a
    // schedule where both seal can hold (R-86's forcing argument).
    let departed = {
        let mut round = Departure::opened(3, 1, [1, 2]).expect("survivors");
        let mut held = DotSet::new();
        for counter in 1..=5 {
            let _ = held.insert(d(3, counter));
        }
        let _ = round.propose(&held, &DotSet::new()).expect("gap-free");
        round
            .fold(&Vouched::trust(2, 5))
            .expect("survivor proposal");
        round.try_seal().expect("every survivor proposed").clone()
    };
    let _ = stability_a
        .abandon_attested(&departed)
        .expect("the attestation lands at 1");
    let delivered = cut(&[(1, 6), (2, 5), (3, 5)]);
    let risen_b = tracker(&roster, &delivered);
    let mut risen_a = tracker(&roster, &delivered);
    let _ = risen_a
        .abandon_attested(&departed)
        .expect("the attestation stands at 1");
    // Machine 1: 3's slots are substituted --- its spoken words, present
    // or absent, are discarded. Machine 2: 3's real words fold.
    for &station in &[1u32, 2] {
        fleet[0]
            .confirm(winner, &Vouched::trust(station, delivered.clone()))
            .expect("confirmation at 1");
    }
    for &station in &roster {
        fleet[1]
            .confirm(winner, &Vouched::trust(station, delivered.clone()))
            .expect("confirmation at 2");
    }
    let _ = fleet[0]
        .adopt(1, 6, &risen_a)
        .expect("assented adoption at 1");
    fleet[0]
        .adopt_report(winner, &Vouched::trust(2, 5))
        .expect("peer adoption at 1");
    let _ = fleet[1]
        .adopt(2, 5, &risen_b)
        .expect("assented adoption at 2");
    fleet[1]
        .adopt_report(winner, &Vouched::trust(1, 6))
        .expect("peer adoption at 2");
    fleet[1]
        .adopt_report(winner, &Vouched::trust(3, 5))
        .expect("3's real adoption folds at 2");
    let sealed_a = fleet[0]
        .try_seal(&risen_a)
        .expect("substitution completes the rounds at 1")
        .clone();
    let sealed_b = fleet[1]
        .try_seal(&risen_b)
        .expect("3's spoken words complete the rounds at 2")
        .clone();
    assert_eq!(sealed_a.admission(), Some(&admission));
    assert_eq!(
        SealRecord::from_sealed(&sealed_a).to_bytes(),
        SealRecord::from_sealed(&sealed_b).to_bytes(),
        "the racing attestation cannot split the record"
    );
}

/// The round freeze, pinned as a cost (falsifier 7's third half): a
/// departure attested while a round is open freezes that round --- no
/// substitution, deliberately --- and the arrival re-agrees over the
/// surviving family at the next base.
#[test]
fn a_departure_racing_an_open_round_freezes_it_and_the_arrival_re_agrees() {
    let roster = [1u32, 2, 3];
    let mut fleet = alloc::vec![Epochs::new(roster, horizon())];
    let base = seal_first(&mut fleet, &roster);
    let reported = cut(&[(1, 5), (2, 5), (3, 5)]);
    let mut stability = tracker(&roster, &reported);
    let admission = Admission::new(base, [4]).expect("one joiner");
    let _ = fleet[0]
        .open_arrival(admission, COMMIT, 1, &stability)
        .expect("opens over {1, 2, 3}");
    let departed = {
        let mut round = Departure::opened(3, 1, [1, 2]).expect("survivors");
        let mut held = DotSet::new();
        for counter in 1..=5 {
            let _ = held.insert(d(3, counter));
        }
        let _ = round.propose(&held, &DotSet::new()).expect("gap-free");
        round
            .fold(&Vouched::trust(2, 5))
            .expect("survivor proposal");
        round.try_seal().expect("sealed").clone()
    };
    let _ = stability
        .abandon_attested(&departed)
        .expect("the attestation lands mid-round");
    let round = fleet[0].arrival().expect("held");
    assert!(
        round.pending().any(|station| station == 3),
        "the departed slot never fills"
    );
    assert!(!round.complete(), "the round is frozen, not substituted");
    // The freeze is enforced, not documented: a delayed word attributed
    // to the attested identity is refused at the folding door (the
    // `Departure::admits` posture), so the slot can never fill late.
    let delayed = fleet[0]
        .open_arrival(
            Admission::new(base, [4]).expect("one joiner"),
            COMMIT,
            1,
            &stability,
        )
        .expect("the identical re-open absorbs and re-mints");
    assert_eq!(
        fleet[0].fold_endorsement(&Vouched::trust(3, delayed), &stability),
        Err(ArrivalRefusal::AttestedDeparture { station: 3 })
    );
    let still = fleet[0].arrival().expect("held");
    assert!(!still.complete(), "the delayed word did not thaw the round");
    let tagless = fleet[0]
        .declare(d(1, 6), Kairos::new(6, 0, 1, 0u16), &stability, &reported)
        .expect("declares");
    assert!(tagless.admission().is_none(), "a frozen round never rides");
    // Drive the plain window to its seal; the frozen round dies with its
    // base, and the re-agreed round ranges over the survivors.
    let winner = tagless.address();
    let delivered = cut(&[(1, 6), (2, 5), (3, 5)]);
    let mut risen = tracker(&roster, &delivered);
    let _ = risen.abandon_attested(&departed).expect("stands");
    for &station in &[1u32, 2] {
        fleet[0]
            .confirm(winner, &Vouched::trust(station, delivered.clone()))
            .expect("confirmation");
    }
    let _ = fleet[0].adopt(1, 6, &risen).expect("adoption");
    fleet[0]
        .adopt_report(winner, &Vouched::trust(2, 5))
        .expect("peer adoption");
    let renewed = fleet[0]
        .try_seal(&risen)
        .expect("substitution completes the window rounds")
        .declaration();
    assert!(fleet[0].arrival().is_none(), "the frozen round died");
    let _ = fleet[0]
        .open_arrival(
            Admission::new(renewed, [4]).expect("one joiner"),
            COMMIT,
            1,
            &risen,
        )
        .expect("the re-agreed round opens");
    assert_eq!(
        fleet[0]
            .arrival()
            .expect("held")
            .family()
            .collect::<Vec<_>>(),
        alloc::vec![1, 2],
        "the re-agreed family is the surviving one"
    );
}

/// The review gate's fifth round (S342): the freeze holds at the tagging
/// door too. A round *completed* before the attestation landed still
/// never tags --- a departed identity's word cannot be spent --- and the
/// arrival re-agrees over the next base with the surviving family, where
/// it tags freely.
#[test]
fn an_attestation_freezes_even_a_complete_round_at_the_tag_door() {
    let roster = [1u32, 2, 3];
    let mut fleet = alloc::vec![Epochs::new(roster, horizon())];
    let base = seal_first(&mut fleet, &roster);
    let reported = cut(&[(1, 5), (2, 5), (3, 5)]);
    let mut stability = tracker(&roster, &reported);
    let admission = Admission::new(base, [4]).expect("one joiner");
    let e = fleet[0]
        .open_arrival(admission, COMMIT, 1, &stability)
        .expect("opens over {1, 2, 3}");
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, e.clone()), &stability)
        .expect("folds");
    fleet[0]
        .fold_endorsement(&Vouched::trust(3, e), &stability)
        .expect("3 endorsed before departing");
    assert!(fleet[0].arrival().expect("held").complete());
    let departed = {
        let mut round = Departure::opened(3, 1, [1, 2]).expect("survivors");
        let mut held = DotSet::new();
        for counter in 1..=5 {
            let _ = held.insert(d(3, counter));
        }
        let _ = round.propose(&held, &DotSet::new()).expect("gap-free");
        round
            .fold(&Vouched::trust(2, 5))
            .expect("survivor proposal");
        round.try_seal().expect("sealed").clone()
    };
    let _ = stability
        .abandon_attested(&departed)
        .expect("the attestation lands after completion");
    let plain = fleet[0]
        .declare(d(1, 6), Kairos::new(6, 0, 1, 0u16), &stability, &reported)
        .expect("declares");
    assert!(
        plain.admission().is_none(),
        "a departed identity's word cannot be spent, even latched"
    );
    // Drive the plain window through its seal, then re-agree over the
    // new base with the surviving family: there the tag fires.
    let winner = plain.address();
    let delivered = cut(&[(1, 6), (2, 5), (3, 5)]);
    let mut risen = tracker(&roster, &delivered);
    let _ = risen.abandon_attested(&departed).expect("stands");
    for &station in &[1u32, 2] {
        fleet[0]
            .confirm(winner, &Vouched::trust(station, delivered.clone()))
            .expect("confirmation");
    }
    let _ = fleet[0].adopt(1, 6, &risen).expect("adoption");
    fleet[0]
        .adopt_report(winner, &Vouched::trust(2, 5))
        .expect("peer adoption");
    let renewed = fleet[0]
        .try_seal(&risen)
        .expect("substitution completes the window rounds")
        .declaration();
    let e = fleet[0]
        .open_arrival(
            Admission::new(renewed, [4]).expect("one joiner"),
            COMMIT,
            1,
            &risen,
        )
        .expect("re-agrees over the surviving family");
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, e), &risen)
        .expect("the survivor completes the round");
    let reported = cut(&[(1, 6), (2, 5), (3, 5)]);
    let risen2 = {
        let mut tracker = tracker(&roster, &reported);
        let _ = tracker.abandon_attested(&departed).expect("stands");
        tracker
    };
    let tagged = fleet[0]
        .declare(d(1, 7), Kairos::new(7, 0, 1, 0u16), &risen2, &reported)
        .expect("declares over the new base");
    assert!(
        tagged.admission().is_some(),
        "the re-agreed round tags over the surviving family"
    );
}
