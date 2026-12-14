use super::*;

/// An admission-bearing record spells version 2, round-trips, its
/// lineage rides the checkpoint --- and the joiner has a door: it
/// bootstraps from the heterogeneous proof (PRD 0028 R4, per-generation
/// containment) and participates in the very next seal. The program's
/// first end-to-end admission.
#[test]
fn an_admission_bearing_record_round_trips_and_the_joiner_bootstraps() {
    let (mut fleet, base, _) = founded();
    let founding_record = SealRecord::from_sealed(fleet[0].newest_sealed().expect("sealed"));
    let reported = cut(&[(1, 5), (2, 5)]);
    let stability = tracker(&ROSTER, &reported);
    let a = fleet[0]
        .open_arrival(boundary(base), COMMIT, 1, &stability)
        .expect("opens");
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, a), &stability)
        .expect("completes");
    let declaration = fleet[0]
        .declare(d(1, 6), Kairos::new(6, 0, 1, 0u16), &stability, &reported)
        .expect("tags");
    let winner = declaration.address();
    let delivered = cut(&[(1, 6), (2, 5)]);
    let risen = tracker(&ROSTER, &delivered);
    for &station in &ROSTER {
        fleet[0]
            .confirm(winner, &Vouched::trust(station, delivered.clone()))
            .expect("confirmation");
    }
    let _ = fleet[0].adopt(1, 6, &risen).expect("adoption");
    fleet[0]
        .adopt_report(winner, &Vouched::trust(2, 5))
        .expect("peer adoption");
    let sealed = fleet[0].try_seal(&risen).expect("seals").clone();
    let record = SealRecord::from_sealed(&sealed);
    let bytes = record
        .to_bytes()
        .expect("the bounded fixture is v1-encodable");
    assert_eq!(bytes[0], 0x02);
    assert_eq!(bytes.len(), record.encoded_len().unwrap());
    let decoded = SealRecord::from_bytes(&bytes).expect("the sibling decodes");
    assert_eq!(decoded, record);
    assert_eq!(decoded.admission(), Some(&boundary(base)));
    // The widened machine's checkpoint carries the admission-bearing
    // lineage and restores against the widened roster.
    let frame = fleet[0].snapshot().to_bytes().expect("snapshot encodes");
    assert_eq!(frame[0], 0x02);
    let budget = EpochLedgerDecodeBudget::new(8, 8, 8, 64, 8);
    let decoded = EpochLedgerSnapshot::from_bytes(&frame, budget).expect("decodes");
    assert_eq!(decoded.to_bytes().expect("decoded snapshot encodes"), frame);
    let restored = Epochs::rehydrate_crash_only(&decoded, [1, 2, JOINER], horizon())
        .expect("restores widened");
    assert_eq!(restored, fleet[0]);
    // The joiner's door: bootstrap re-proves containment per generation
    // --- the founding entry against {1, 2}, the admission-bearing entry
    // against the same family, the widening applied after it --- and
    // installs the heterogeneous lineage whole.
    let proof = LineageProofRecord::try_new(alloc::vec![
        LineageProofEntry::new(founding_record, LineageNode::new([0u8; 32])),
        LineageProofEntry::new(record, LineageNode::new([0u8; 32])),
    ])
    .expect("two entries");
    let ground = verified_ground(ROSTER, ROSTER, proof);
    let mut joiner = Epochs::bootstrap(&ground, horizon())
        .expect("the oldest roster grounds the proof, and the admissions widen it");
    assert_eq!(joiner.generation(), fleet[0].generation());
    assert!(joiner.roster().eq(fleet[0].roster()));
    // And the admitted station participates in the very next seal.
    let wide = [1u32, 2, JOINER];
    let reported = cut(&[(1, 6), (2, 5), (3, 5)]);
    let stability = tracker(&wide, &reported);
    let declaration = fleet[0]
        .declare(d(1, 7), Kairos::new(7, 0, 1, 0u16), &stability, &reported)
        .expect("the next window opens over the widened roster");
    joiner
        .deliver(declaration.clone(), &stability, &reported)
        .expect("the joiner's machine folds the declaration");
    let winner = declaration.address();
    let delivered = cut(&[(1, 7), (2, 5), (3, 5)]);
    let risen = tracker(&wide, &delivered);
    for machine in [&mut fleet[0], &mut joiner] {
        for &station in &wide {
            machine
                .confirm(winner, &Vouched::trust(station, delivered.clone()))
                .expect("a confirmation folds");
        }
    }
    let _ = fleet[0].adopt(1, 7, &risen).expect("the incumbent adopts");
    let _ = joiner.adopt(JOINER, 5, &risen).expect("the joiner adopts");
    fleet[0]
        .adopt_report(winner, &Vouched::trust(2, 5))
        .expect("peer adoption");
    fleet[0]
        .adopt_report(winner, &Vouched::trust(JOINER, 5))
        .expect("the joiner's adoption folds at the incumbent");
    joiner
        .adopt_report(winner, &Vouched::trust(1, 7))
        .expect("peer adoption");
    joiner
        .adopt_report(winner, &Vouched::trust(2, 5))
        .expect("peer adoption");
    let a = fleet[0]
        .try_seal(&risen)
        .expect("the incumbent seals")
        .clone();
    let b = joiner.try_seal(&risen).expect("the joiner seals").clone();
    assert_eq!(
        SealRecord::from_sealed(&a).to_bytes().unwrap(),
        SealRecord::from_sealed(&b).to_bytes().unwrap(),
        "the admitted station and the incumbent seal one record"
    );
}

/// The review gate's schedule (S342): a frame claiming an *adopted*
/// tagged winner must carry the endorsed round that assented to it.
/// Absent or discordant, the frame refuses whole --- rehydration must
/// not hand `try_seal` an admission this machine never assented to,
/// which is the one bypass of `UnassentedAdmission` a crafted
/// checkpoint could buy.
#[test]
fn a_frame_cannot_claim_an_adopted_tagged_winner_without_its_round() {
    let (mut fleet, base, _) = founded();
    let joiner: u32 = 0xAB12_CD34;
    let admission = Admission::new(base, [joiner]).expect("one joiner");
    let reported = cut(&[(1, 5), (2, 5)]);
    let stability = tracker(&ROSTER, &reported);
    let a = fleet[0]
        .open_arrival(admission, COMMIT, 1, &stability)
        .expect("opens");
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, a), &stability)
        .expect("completes");
    let declaration = fleet[0]
        .declare(d(1, 6), Kairos::new(6, 0, 1, 0u16), &stability, &reported)
        .expect("tags");
    let winner = declaration.address();
    let delivered = cut(&[(1, 6), (2, 5)]);
    let risen = tracker(&ROSTER, &delivered);
    for &station in &ROSTER {
        fleet[0]
            .confirm(winner, &Vouched::trust(station, delivered.clone()))
            .expect("confirms");
    }
    let _ = fleet[0].adopt(1, 6, &risen).expect("adopts with assent");
    let frame = fleet[0].snapshot().to_bytes().expect("snapshot encodes");
    let budget = EpochLedgerDecodeBudget::new(8, 8, 8, 64, 8);
    assert!(
        EpochLedgerSnapshot::from_bytes(&frame, budget).is_ok(),
        "the honest frame decodes"
    );
    let refused = Err(crate::metis::EpochLedgerDecodeError::InvalidState(
        "an adopted tagged winner without its endorsed arrival round",
    ));
    // Discordant: flip one byte of the *candidate* admission's joiner
    // (its first spelling in the frame; the arrival section's copy is
    // untouched, so the two boundaries no longer agree).
    let pattern = joiner.to_be_bytes();
    let at = frame
        .windows(4)
        .position(|window| window == pattern)
        .expect("the joiner is spelled in the candidate admission");
    let mut discordant = frame.clone();
    discordant[at + 3] ^= 0x01;
    assert_eq!(
        EpochLedgerSnapshot::from_bytes(&discordant, budget),
        refused
    );
    // Absent: strip the arrival section (the frame's tail) down to its
    // empty tag, leaving the adopted tagged winner unbacked.
    let arrival_section = 1 + (8 + 12 + 8 + 4) + 32 + 4 + 8 + 2 * 5;
    let mut absent = frame[..frame.len() - arrival_section].to_vec();
    absent.push(0x00);
    assert_eq!(EpochLedgerSnapshot::from_bytes(&absent, budget), refused);
}

/// The review gate's second schedule (S342): a crafted checkpoint that
/// places a joiner's coordinate in a generation before the record that
/// admits it must refuse --- each retained generation is contained in
/// the roster *of its own generation*, reconstructed from the retained
/// admissions (PRD 0028 R4, falsifier 6's decode half).
#[test]
fn a_checkpoint_cannot_place_a_joiners_coordinate_before_its_admission() {
    let (mut fleet, base, _) = founded();
    let reported = cut(&[(1, 5), (2, 5)]);
    let stability = tracker(&ROSTER, &reported);
    let a = fleet[0]
        .open_arrival(boundary(base), COMMIT, 1, &stability)
        .expect("opens");
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, a), &stability)
        .expect("completes");
    let declaration = fleet[0]
        .declare(d(1, 6), Kairos::new(6, 0, 1, 0u16), &stability, &reported)
        .expect("tags");
    let winner = declaration.address();
    let delivered = cut(&[(1, 6), (2, 5)]);
    let risen = tracker(&ROSTER, &delivered);
    for &station in &ROSTER {
        fleet[0]
            .confirm(winner, &Vouched::trust(station, delivered.clone()))
            .expect("confirms");
    }
    let _ = fleet[0].adopt(1, 6, &risen).expect("adopts");
    fleet[0]
        .adopt_report(winner, &Vouched::trust(2, 5))
        .expect("peer adoption");
    let _ = fleet[0].try_seal(&risen).expect("seals the admission");
    let frame = fleet[0].snapshot().to_bytes().expect("snapshot encodes");
    let budget = EpochLedgerDecodeBudget::new(8, 8, 8, 64, 8);
    assert!(
        EpochLedgerSnapshot::from_bytes(&frame, budget).is_ok(),
        "the honest heterogeneous lineage decodes"
    );
    // Rewrite record 1's join entry for station 2 into one for the
    // joiner: the join stays ascending and inside the *final* roster, so
    // only the per-generation reconstruction can see that the joiner had
    // no coordinate before its admission.
    let entry: Vec<u8> = 2u32
        .to_be_bytes()
        .iter()
        .chain(5u64.to_be_bytes().iter())
        .copied()
        .collect();
    let at = frame
        .windows(entry.len())
        .position(|window| window == entry)
        .expect("record 1's join carries station 2 at counter 5");
    let mut crafted = frame;
    crafted[at..at + 4].copy_from_slice(&JOINER.to_be_bytes());
    assert_eq!(
        EpochLedgerSnapshot::from_bytes(&crafted, budget),
        Err(crate::metis::EpochLedgerDecodeError::InvalidState(
            "sealed join covers a station outside the active family",
        ))
    );
}

/// The review gate's fourth round (S342): the assent binds to the round's
/// own voice. A round opened as one station cannot authorize another
/// station's adoption of a tagged winner, and a re-open under a different
/// voice is refused rather than absorbed.
#[test]
fn the_assent_binds_to_the_rounds_own_voice() {
    let (mut fleet, base, _) = founded();
    let reported = cut(&[(1, 5), (2, 5)]);
    let stability = tracker(&ROSTER, &reported);
    // A liar's twin with a forged complete round mints the tagged winner.
    let mut liar = fleet[0].clone();
    let forged = liar
        .open_arrival(boundary(base), COMMIT, 1, &stability)
        .expect("opens");
    liar.fold_endorsement(&Vouched::trust(2, forged), &stability)
        .expect("the forged endorsement folds");
    let declaration = liar
        .declare(d(1, 6), Kairos::new(6, 0, 1, 0u16), &stability, &reported)
        .expect("tags");
    // Machine 2 holds an *incomplete* round opened as station 1 --- a
    // caller confused about its own identity --- and must not spend that
    // round as station 2's assent.
    let _ = fleet[1]
        .open_arrival(boundary(base), COMMIT, 1, &stability)
        .expect("opens as station 1");
    assert_eq!(
        fleet[1].open_arrival(boundary(base), COMMIT, 2, &stability),
        Err(ArrivalRefusal::DiscordantVoice {
            held: 1,
            offered: 2
        })
    );
    fleet[1]
        .deliver(declaration, &stability, &reported)
        .expect("agreed inputs validate");
    let winner = EpochAddress::try_from_parts(base.generation() + 1, (1, 6)).expect("valid");
    let delivered = cut(&[(1, 6), (2, 5)]);
    let risen = tracker(&ROSTER, &delivered);
    for &station in &ROSTER {
        fleet[1]
            .confirm(winner, &Vouched::trust(station, delivered.clone()))
            .expect("confirms");
    }
    assert_eq!(
        fleet[1].adopt(2, 5, &risen),
        Err(EpochRefusal::UnassentedAdmission { winner }),
        "another voice's round is not this station's assent"
    );
}

/// The review gate's fourth round, second half (S342): a crafted lineage
/// admitting one station twice must refuse --- the live doors refuse a
/// joiner already on the roster, so a twice-admitting checkpoint is state
/// no machine run can produce.
#[test]
fn a_checkpoint_cannot_admit_one_station_twice() {
    let first: u32 = 0xAA01;
    let second: u32 = 0xAA02;
    let (mut fleet, base, _) = founded();
    // Two widening cycles: admit `first` at generation 2, `second` at 3.
    let widen =
        |machine: &mut Epochs, base: EpochAddress, joiner: u32, roster: &[u32], dot: Dot| {
            let reported = cut(&roster
                .iter()
                .map(|&s| (s, dot.counter() - 1))
                .collect::<Vec<_>>());
            let stability = tracker(roster, &reported);
            let admission = Admission::new(base, [joiner]).expect("one joiner");
            let e = machine
                .open_arrival(admission, COMMIT, 1, &stability)
                .expect("opens");
            for &station in roster {
                if station != 1 {
                    machine
                        .fold_endorsement(&Vouched::trust(station, e.clone()), &stability)
                        .expect("folds");
                }
            }
            let declaration = machine
                .declare(
                    dot,
                    Kairos::new(dot.counter(), 0, 1, 0u16),
                    &stability,
                    &reported,
                )
                .expect("tags");
            let winner = declaration.address();
            let delivered = cut(&roster
                .iter()
                .map(|&s| {
                    (
                        s,
                        if s == 1 {
                            dot.counter()
                        } else {
                            dot.counter() - 1
                        },
                    )
                })
                .collect::<Vec<_>>());
            let risen = tracker(roster, &delivered);
            for &station in roster {
                machine
                    .confirm(winner, &Vouched::trust(station, delivered.clone()))
                    .expect("confirms");
            }
            let _ = machine
                .adopt(1, dot.counter(), &risen)
                .expect("adopts with assent");
            for &station in roster {
                if station != 1 {
                    machine
                        .adopt_report(winner, &Vouched::trust(station, dot.counter() - 1))
                        .expect("peer adoption");
                }
            }
            machine.try_seal(&risen).expect("seals").declaration()
        };
    let second_base = widen(&mut fleet[0], base, first, &[1, 2], d(1, 6));
    let _ = widen(&mut fleet[0], second_base, second, &[1, 2, first], d(1, 7));
    let frame = fleet[0].snapshot().to_bytes().expect("snapshot encodes");
    let budget = EpochLedgerDecodeBudget::new(8, 8, 8, 64, 8);
    assert!(
        EpochLedgerSnapshot::from_bytes(&frame, budget).is_ok(),
        "the honest twice-widened lineage decodes"
    );
    // Rewrite the third record's admission joiner to the second record's:
    // the last spelling of `second` in the frame is that admission's.
    let pattern = second.to_be_bytes();
    let at = frame
        .windows(4)
        .rposition(|window| window == pattern)
        .expect("the second joiner is spelled in the third record's admission");
    let mut crafted = frame;
    crafted[at..at + 4].copy_from_slice(&first.to_be_bytes());
    assert_eq!(
        EpochLedgerSnapshot::from_bytes(&crafted, budget),
        Err(crate::metis::EpochLedgerDecodeError::InvalidState(
            "sealed admission joiner is already a member",
        ))
    );
}

/// The checkpoint-identity residue, exhibited (the R-57 pattern): the
/// frame carries no "this machine is station N", so another station's
/// honest checkpoint decodes and restores --- and the misconfiguration
/// turns loud at the caller's next `open_arrival`, as `DiscordantVoice`.
#[test]
fn restoring_another_stations_checkpoint_turns_loud_at_the_next_open() {
    let (mut fleet, base, stability) = founded();
    let e = fleet[0]
        .open_arrival(boundary(base), COMMIT, 1, &stability)
        .expect("opens as station 1");
    fleet[0]
        .fold_endorsement(&Vouched::trust(2, e), &stability)
        .expect("completes");
    let frame = fleet[0].snapshot().to_bytes().expect("snapshot encodes");
    // The arrival section's tail: own (4), family count (8), two slots
    // (5 each). Rewrite `own` from 1 to 2: station 2's slot is endorsed
    // in the complete round, so this is exactly station 2's honest
    // checkpoint of the same round.
    let own_at = frame.len() - (4 + 8 + 2 * 5);
    let mut foreign = frame;
    foreign[own_at..own_at + 4].copy_from_slice(&2u32.to_be_bytes());
    let budget = EpochLedgerDecodeBudget::new(8, 8, 8, 64, 8);
    let decoded = EpochLedgerSnapshot::from_bytes(&foreign, budget)
        .expect("another station's honest checkpoint decodes");
    let mut restored = Epochs::rehydrate_crash_only(&decoded, ROSTER, horizon()).expect("restores");
    assert_eq!(
        restored.open_arrival(boundary(base), COMMIT, 1, &stability),
        Err(ArrivalRefusal::DiscordantVoice {
            held: 2,
            offered: 1
        }),
        "the wrong-checkpoint misconfiguration is loud, not silent"
    );
}
