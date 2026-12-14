use super::*;

/// An admission that admits nobody is refused before anything opens.
#[test]
fn an_admission_needs_at_least_one_joiner() {
    let (_, base, _) = &founded();
    assert_eq!(
        Admission::new(*base, []).unwrap_err(),
        ArrivalRefusal::EmptyAdmission
    );
}

/// A joiner already on the roster is refused first: presence is the
/// question a re-admission asks, and --- because departure never removes a
/// roster seat --- this is the door that forces incarnation.
#[test]
fn a_departed_station_cannot_return_under_its_own_identity() {
    let (mut fleet, base, mut stability) = founded();
    let _ = stability.abandon(2).expect("a survivor remains");
    assert_eq!(
        fleet[0].open_arrival(
            Admission::new(base, [2]).expect("one joiner"),
            COMMIT,
            1,
            &stability
        ),
        Err(ArrivalRefusal::AlreadyPresent { station: 2 })
    );
}

/// Opening endorses in the same act, repeats absorb, and the round names
/// who is holding the admission up.
#[test]
fn opening_endorses_and_shows_the_pending_incumbent() {
    let (mut fleet, base, stability) = founded();
    let endorsement = fleet[0]
        .open_arrival(boundary(base), COMMIT, 1, &stability)
        .expect("the round opens");
    assert_eq!(*endorsement.admission(), boundary(base));
    let again = fleet[0]
        .open_arrival(boundary(base), COMMIT, 1, &stability)
        .expect("an identical re-open absorbs");
    assert_eq!(endorsement, again);
    let round = fleet[0].arrival().expect("the round is held");
    assert!(!round.complete(), "station 2 has not endorsed");
    assert_eq!(round.pending().collect::<Vec<_>>(), alloc::vec![2]);
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, endorsement), &stability)
        .expect("the peer endorsement folds");
    assert!(fleet[0].arrival().expect("held").complete());
}

/// One round per base: a second boundary is refused loudly, whichever
/// half differs --- the joiner set (`ForeignBoundary`) or the base
/// (`DiscordantRound`) --- and folding is refused the same way.
#[test]
fn a_second_boundary_is_refused_as_discord() {
    let (mut fleet, base, stability) = founded();
    let endorsement = fleet[0]
        .open_arrival(boundary(base), COMMIT, 1, &stability)
        .expect("the round opens");
    assert_eq!(
        fleet[0].open_arrival(
            Admission::new(base, [4]).expect("one joiner"),
            COMMIT,
            1,
            &stability
        ),
        Err(ArrivalRefusal::ForeignBoundary { base })
    );
    let foreign = Admission::new(base, [4]).expect("one joiner");
    let rival = fleet[1]
        .open_arrival(foreign, COMMIT, 2, &stability)
        .expect("the rival round opens at its own machine");
    assert_eq!(
        fleet[0].fold_endorsement(&Vouched::trust(2, rival), &stability),
        Err(ArrivalRefusal::ForeignBoundary { base })
    );
    // Neither competing round can complete anywhere, so neither can ever
    // ride: the two-rounds-per-base schedule is a visible livelock, not a
    // fork (PRD 0028 R2).
    assert!(!fleet[0].arrival().expect("held").complete());
    let _ = endorsement;
}

/// A report may not fill this replica's own slot, and a speaker outside
/// the family --- the joiner included --- is refused: nobody endorses
/// itself in.
#[test]
fn own_slots_and_foreign_speakers_are_refused() {
    let (mut fleet, base, stability) = founded();
    let endorsement = fleet[0]
        .open_arrival(boundary(base), COMMIT, 1, &stability)
        .expect("the round opens");
    assert_eq!(
        fleet[0].fold_endorsement(&Vouched::trust(1, endorsement.clone()), &stability),
        Err(ArrivalRefusal::Impersonated { station: 1 })
    );
    assert_eq!(
        fleet[0].fold_endorsement(&Vouched::trust(JOINER, endorsement.clone()), &stability),
        Err(ArrivalRefusal::UnknownStation { station: JOINER })
    );
    assert_eq!(
        fleet[0].fold_endorsement(&Vouched::trust(9, endorsement), &stability),
        Err(ArrivalRefusal::UnknownStation { station: 9 })
    );
}

/// The base ladder, PRD 0027 R3's refusal order at the new door: no seal
/// to found on, a base ahead (recoverable), a base behind (terminal), and
/// this machine's own generation at another winner (fork evidence).
#[test]
fn the_base_is_located_against_this_machines_own_lineage() {
    let stability = tracker(&ROSTER, &cut(&[(1, 5), (2, 5)]));
    let mut fresh = Epochs::new(ROSTER, horizon());
    let somewhere = EpochAddress::try_from_parts(1, (1, 5)).expect("a valid address");
    assert_eq!(
        fresh.open_arrival(boundary(somewhere), COMMIT, 1, &stability),
        Err(ArrivalRefusal::Unfounded)
    );
    let (mut fleet, base, _) = founded();
    let ahead =
        EpochAddress::try_from_parts(base.generation() + 1, (1, 9)).expect("a valid address");
    assert_eq!(
        fleet[0].open_arrival(boundary(ahead), COMMIT, 1, &stability),
        Err(ArrivalRefusal::Premature {
            base: base.generation() + 1,
            newest: base.generation(),
        })
    );
    let discordant =
        EpochAddress::try_from_parts(base.generation(), (2, 9)).expect("a valid address");
    assert_eq!(
        fleet[0].open_arrival(boundary(discordant), COMMIT, 1, &stability),
        Err(ArrivalRefusal::DiscordantBase {
            held: base,
            offered: discordant,
        })
    );
    // Elapsed needs a second seal; the supersession pin below drives one
    // and asserts it there.
}

/// An abandoned member is not asked to endorse: the family is the meet's,
/// else no fleet that ever evicted could ever admit (PRD 0027 R3).
#[test]
fn an_abandoned_member_need_not_endorse() {
    let roster = [1u32, 2, 3];
    let mut fleet = alloc::vec![Epochs::new(roster, horizon())];
    let base = seal_first(&mut fleet, &roster);
    let mut stability = tracker(&roster, &cut(&[(1, 5), (2, 5), (3, 5)]));
    let _ = stability.abandon(3).expect("survivors remain");
    let admission = Admission::new(base, [4]).expect("one joiner");
    let endorsement = fleet[0]
        .open_arrival(admission, COMMIT, 1, &stability)
        .expect("the round opens over the surviving family");
    let round = fleet[0].arrival().expect("held");
    assert_eq!(round.family().collect::<Vec<_>>(), alloc::vec![1, 2]);
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, endorsement), &stability)
        .expect("the surviving peer completes the round");
    assert!(fleet[0].arrival().expect("held").complete());
}

/// The concord's stronger reading (PRD 0028 R7, forced in review): the
/// round agrees the record commitment beside the boundary, so an
/// endorsement over the same base and joiners but another commitment ---
/// a forked record under one winner, which the address concord cannot
/// see --- refuses as discord at both doors.
#[test]
fn a_commitment_discord_is_fork_evidence_the_address_cannot_see() {
    let (mut fleet, base, stability) = founded();
    let endorsement = fleet[0]
        .open_arrival(boundary(base), COMMIT, 1, &stability)
        .expect("the round opens");
    assert_eq!(
        fleet[0].open_arrival(
            boundary(base),
            PredecessorRecordCommitment::new([9u8; 32]),
            1,
            &stability,
        ),
        Err(ArrivalRefusal::CommitmentDiscord { base })
    );
    let forked = fleet[1]
        .open_arrival(
            boundary(base),
            PredecessorRecordCommitment::new([9u8; 32]),
            2,
            &stability,
        )
        .expect("the forked peer's round opens at its own machine");
    assert_eq!(
        fleet[0].fold_endorsement(&Vouched::trust(2, forked), &stability),
        Err(ArrivalRefusal::CommitmentDiscord { base })
    );
    assert!(
        !fleet[0].arrival().expect("held").complete(),
        "discord latches nothing"
    );
    let _ = endorsement;
    // And the concord travels with the winner: a tag minted under the
    // forked commitment is refused at the honest adopt door, so a forked
    // predecessor under one address cannot feed a recorded admission.
    let mut liar = fleet[1].clone();
    let e = liar
        .open_arrival(
            boundary(base),
            PredecessorRecordCommitment::new([9u8; 32]),
            2,
            &stability,
        )
        .expect("the liar's round opens");
    liar.fold_endorsement(&Vouched::trust(1, e), &stability)
        .expect("the forged endorsement folds");
    let reported = cut(&[(1, 5), (2, 5)]);
    let forked_tag = liar
        .declare(d(2, 6), Kairos::new(6, 0, 2, 0u16), &stability, &reported)
        .expect("tags under the forked commitment");
    fleet[0]
        .deliver(forked_tag, &stability, &reported)
        .expect("agreed inputs validate");
    let winner = EpochAddress::try_from_parts(base.generation() + 1, (2, 6)).expect("valid");
    let delivered = cut(&[(1, 5), (2, 6)]);
    let risen = tracker(&ROSTER, &delivered);
    for &station in &ROSTER {
        fleet[0]
            .confirm(winner, &Vouched::trust(station, delivered.clone()))
            .expect("confirms");
    }
    assert_eq!(
        fleet[0].adopt(1, 5, &risen),
        Err(EpochRefusal::UnassentedAdmission { winner }),
        "the assent compares the commitment too"
    );
}
