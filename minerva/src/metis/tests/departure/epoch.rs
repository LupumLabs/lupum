use super::*;

/// Drives the window to wherever it gets, with `family` confirming and
/// adopting and `stability` supplying the license.
fn drive(stability: &mut Stability, family: &[u32]) -> (Epochs, Option<SealedEpoch>) {
    let (mut epochs, epoch) = confirmed(stability, family);
    adopt_all(&mut epochs, epoch, stability, family);
    let sealed = epochs.try_seal(stability).cloned();
    (epochs, sealed)
}

/// Opens the window and runs the confirmation round over `family`.
fn confirmed(stability: &mut Stability, family: &[u32]) -> (Epochs, crate::metis::EpochAddress) {
    let mut epochs = Epochs::new(ROSTER, horizon());
    let declaration = epochs
        .declare(DECLARATION, rank(), stability, &Cut::bottom())
        .expect("the settled watermark licenses the declaration");
    let epoch = declaration.address();
    for &station in family {
        stability
            .report_cut(crate::metis::Vouched::trust(station, &delivered()))
            .expect("on roster");
        epochs
            .confirm(epoch, &Vouched::trust(station, delivered()))
            .expect("a confirmation for the delivered declaration");
    }
    (epochs, epoch)
}

/// Runs the adoption round over `family`, where the confirmation round
/// licenses it.
fn adopt_all(
    epochs: &mut Epochs,
    epoch: crate::metis::EpochAddress,
    stability: &Stability,
    family: &[u32],
) {
    if epochs.adopt(1, 2, stability).is_err() {
        return;
    }
    for &station in family {
        if station == 1 {
            continue;
        }
        epochs
            .adopt_report(
                epoch,
                &Vouched::trust(station, delivered().as_vector().get(station)),
            )
            .expect("an adoption report for a delivered candidate");
    }
}

/// **The payoff.** An attested departure completes the very rounds the bare
/// one deliberately leaves frozen.
///
/// The control is `membership::abandoning_cures_the_watermark_and_leaves_the_rounds_frozen`,
/// which pins the same fixture stalling at `Unconfirmed` with the watermark
/// already cured. The single difference here is that the departure carries
/// an agreed bound, so the rounds have a coordinate to read instead of a
/// report that is never coming.
#[test]
fn an_attested_departure_completes_the_rounds_a_bare_one_freezes() {
    let mut stability = settled(&ROSTER, &base());
    let _ = stability
        .abandon_attested(&attested(&[(1, 1), (2, 1)]))
        .expect("a family remains");
    let (epochs, sealed) = drive(&mut stability, &SURVIVORS);
    let sealed = sealed.expect("the rounds complete over the surviving family");
    assert_eq!(sealed.declaration().declaration(), DECLARATION);
    assert_eq!(
        epochs.sealed().count(),
        1,
        "and the lineage advanced exactly once"
    );
}

/// The sealed join carries the *agreed bound* at the departed coordinate,
/// which is what makes the record identical at every survivor.
#[test]
fn the_sealed_join_carries_the_agreed_bound_at_the_departed_coordinate() {
    let mut stability = settled(&ROSTER, &base());
    let _ = stability
        .abandon_attested(&attested(&[(1, 1), (2, 1)]))
        .expect("a family remains");
    let (_, sealed) = drive(&mut stability, &SURVIVORS);
    let sealed = sealed.expect("the rounds complete");
    assert_eq!(
        sealed.sealed_join().get(GONE),
        1,
        "the bound the round agreed, not the departed member's own claim"
    );
    for station in SURVIVORS {
        assert_eq!(
            sealed.sealed_join().get(station),
            delivered().as_vector().get(station),
            "and every survivor's own coordinate is still its own report"
        );
    }
}

/// The agreed bound is a bar the watermark must still clear: the survivors
/// have to *hold* what they wrote off up to.
///
/// This is the half that keeps the substitution honest at the consignment
/// door. A seal whose join names the departed coordinate at `b` promises
/// every survivor's shadow covers the departed member's traffic through `b`;
/// the round guarantees some survivor holds it, and the repair lane carries
/// it to the rest. Until it has, the seal does not fire --- a recoverable
/// stall, in the one place where the alternative is a record no peer can
/// consign.
#[test]
fn the_attested_bound_waits_for_the_survivors_to_hold_it() {
    let mut stability = settled(&ROSTER, &base());
    let _ = stability
        .abandon_attested(&attested(&[(1, 5), (2, 3)]))
        .expect("a family remains");
    let (mut epochs, epoch) = confirmed(&mut stability, &SURVIVORS);
    adopt_all(&mut epochs, epoch, &stability, &SURVIVORS);
    assert!(
        epochs.try_seal(&stability).is_none(),
        "the survivors have delivered the departed member only to 1, and the \
         agreed bound is 5"
    );

    // The repair lane completes them, and the same monotone check fires.
    let repaired = Cut::from_witnessed(vector(&[(1, 2), (2, 1), (GONE, 5)]));
    for station in SURVIVORS {
        stability
            .report_cut(crate::metis::Vouched::trust(station, &repaired))
            .expect("on roster");
    }
    adopt_all(&mut epochs, epoch, &stability, &SURVIVORS);
    let sealed = epochs
        .try_seal(&stability)
        .expect("the watermark has covered the agreed bound");
    assert_eq!(
        sealed.sealed_join().get(GONE),
        5,
        "and the record carries the agreed bound, which no survivor's own \
         report could have supplied"
    );
}

/// **Failure of recovery** (R-35's fourth pre-registered falsifier), and the
/// confluence constraint the departure note fixed.
///
/// Whether a replica folded the departing member's last report before or
/// after its operator evicted it is a per-replica race no round arbitrates.
/// So the substitution is unconditional: an attested member's own testimony
/// is discarded even when it is sitting in the slot. Two survivors that saw
/// different halves of that race seal byte-identical records.
#[test]
fn the_substitution_discards_the_departed_members_own_testimony() {
    let heard = {
        let mut stability = settled(&ROSTER, &base());
        let mut epochs = Epochs::new(ROSTER, horizon());
        let declaration = epochs
            .declare(DECLARATION, rank(), &stability, &Cut::bottom())
            .expect("licensed");
        let epoch = declaration.address();
        // The departing member's last words reach this replica first: a full
        // confirmation and an adoption report far above what the survivors
        // will agree.
        let ahead = Cut::from_witnessed(vector(&[(1, 2), (2, 1), (GONE, 9)]));
        epochs
            .confirm(epoch, &Vouched::trust(GONE, ahead))
            .expect("a confirmation for the delivered declaration");
        epochs
            .adopt_report(epoch, &Vouched::trust(GONE, 9))
            .expect("an adoption report");
        let _ = stability
            .abandon_attested(&attested(&[(1, 1), (2, 1)]))
            .expect("a family remains");
        for &station in &SURVIVORS {
            stability
                .report_cut(crate::metis::Vouched::trust(station, &delivered()))
                .expect("on roster");
            epochs
                .confirm(epoch, &Vouched::trust(station, delivered()))
                .expect("a confirmation");
        }
        let _ = epochs.adopt(1, 2, &stability).expect("confirmed");
        epochs
            .adopt_report(epoch, &Vouched::trust(2, 1))
            .expect("an adoption report");
        epochs
            .try_seal(&stability)
            .cloned()
            .expect("the seal fires")
    };
    let unheard = {
        let mut stability = settled(&ROSTER, &base());
        let _ = stability
            .abandon_attested(&attested(&[(1, 1), (2, 1)]))
            .expect("a family remains");
        drive(&mut stability, &SURVIVORS).1.expect("the seal fires")
    };
    assert_eq!(
        heard, unheard,
        "the record is a function of the family and the attestation alone"
    );
}

/// **The recovering-evictee race** (R-35's first pre-registered falsifier,
/// the charter's own): eviction testimony that arrives after a peer has
/// already sealed cannot move the record.
///
/// The fixture is the dangerous half of that schedule. One replica completes
/// the whole honest round and seals; another, short of the departing
/// member's adoption report, evicts it instead. The two must agree, and they
/// do --- not by luck but because the seal *forces* the bound. Sealing
/// requires the watermark to cover the join, so every survivor had already
/// delivered the departing member's traffic up to its adoption counter,
/// which puts every survivor's gap-free floor there; and an adopted member
/// mints nothing further old-addressed, which keeps every floor from going
/// past it. The join of those floors has exactly one value available to it.
#[test]
fn eviction_testimony_after_a_peer_has_sealed_cannot_move_the_record() {
    let honest = {
        let mut stability = settled(&ROSTER, &base());
        drive(&mut stability, &ROSTER).1.expect("the honest seal")
    };
    let evicting = {
        let mut stability = settled(&ROSTER, &base());
        // What the honest seal forced: the departing member's own coordinate
        // in the sealed join is exactly what every survivor had delivered,
        // so it is exactly what every survivor proposes.
        let forced = honest.sealed_join().get(GONE);
        let _ = stability
            .abandon_attested(&attested(&[(1, forced), (2, forced)]))
            .expect("a family remains");
        drive(&mut stability, &SURVIVORS)
            .1
            .expect("the evicting seal")
    };
    assert_eq!(
        honest, evicting,
        "a peer that sealed honestly and one that evicted agree on the record"
    );
}

/// An attestation for a member that is *not* silent changes nothing about
/// the other members: the round's reach is one coordinate.
#[test]
fn attesting_one_departure_leaves_every_other_slot_asking() {
    let mut stability = settled(&ROSTER, &base());
    let _ = stability
        .abandon_attested(&attested(&[(1, 1), (2, 1)]))
        .expect("a family remains");
    let mut epochs = Epochs::new(ROSTER, horizon());
    let declaration = epochs
        .declare(DECLARATION, rank(), &stability, &Cut::bottom())
        .expect("licensed");
    let epoch = declaration.address();
    stability
        .report_cut(crate::metis::Vouched::trust(1, &delivered()))
        .expect("on roster");
    epochs
        .confirm(epoch, &Vouched::trust(1, delivered()))
        .expect("a confirmation");
    assert_eq!(
        epochs.adopt(1, 2, &stability),
        Err(EpochRefusal::Unconfirmed),
        "survivor 2 is still owed, and no attestation speaks for it"
    );
    assert!(epochs.try_seal(&stability).is_none());
}

/// PRD 0028 falsifier 8, pinned as it fell: riding the record *relocates*
/// the S340 re-key rather than retiring it. An admission-bearing seal
/// widens the roster (R-89), so the tracker rebuilt at that boundary
/// ranges over a family the old attestation never named --- an
/// attestation carried across over its *old* family refuses the widened
/// tracker's family check, and the cure is exactly the archive branch's:
/// `Departed::refounded` re-keys over the family the new plane opens
/// with. Coverage and possession part in the re-key: holders carry the
/// base prefix, a joiner's entry is zero until its own report proves
/// possession (the companion pin below). The fleet-grade kill is
/// `fleet::scenarios::arrival::an_attested_fleet_admits_and_the_carry_crosses_the_widening_seal`.
#[test]
fn a_refounded_attestation_binds_the_family_the_new_plane_opens_with() {
    let departed = attested(&[(1, 2), (2, 2)]);

    // The widened tracker: the roster after an admission-bearing seal.
    // An empty base is the nothing-survived case, so the carry is bottom.
    let mut widened = Stability::new([1, 2, GONE, 4]);
    let narrow = departed.refounded([1, 2], &DotSet::new());
    assert_eq!(
        widened.abandon_attested(&narrow),
        Err(AbandonRefusal::FamilyMismatch { station: GONE }),
        "an attestation re-keyed over the old family refuses the widened tracker"
    );

    // The re-key over the new plane's family binds --- the roster passes
    // directly, the departing seat filtered out --- at the compacted
    // prefix the consigned base carries for the departed station. The
    // coordinate is derived inside the door from the base itself: a raw
    // counter is not expressible, so an under- or over-stated prefix
    // requires a forged base, the trusted-local input the caller opens
    // the plane with.
    let wide = departed.refounded([1, 2, GONE, 4], &prefix(GONE, 1));
    assert!(wide.family().eq([1u32, 2, 4]));
    assert_eq!(
        wide.bound(),
        1,
        "the door reads the base's gap-free prefix, nothing else"
    );
    let mut ready = Stability::new([1, 2, GONE, 4]);
    ready
        .report_cut(crate::metis::Vouched::trust(
            1,
            &Cut::from_witnessed(vector(&[(GONE, 1)])),
        ))
        .expect("on roster");
    let _ = ready
        .abandon_attested(&wide)
        .expect("the re-keyed attestation binds the widened family");
    assert_eq!(
        ready.attested(GONE),
        Some(1),
        "the carried coordinate is the base prefix, not bottom"
    );

    // A ragged base cannot overstate: the door reads the gap-free
    // prefix, so a dot above a hole contributes nothing.
    let ragged = departed.refounded([1, 2, GONE, 4], &holding(GONE, &[1, 3]));
    assert_eq!(ragged.bound(), 1, "the prefix stops at the first hole");

    // The stationary case is unchanged: the same re-key over the same
    // family is the S339 carry, at the same base prefix.
    let mut stationary = Stability::new(ROSTER);
    stationary
        .report_cut(crate::metis::Vouched::trust(
            1,
            &Cut::from_witnessed(vector(&[(GONE, 1)])),
        ))
        .expect("on roster");
    let _ = stationary
        .abandon_attested(&departed.refounded(ROSTER, &prefix(GONE, 1)))
        .expect("the stationary carry still binds");
    assert_eq!(stationary.attested(GONE), Some(1));
}

/// The re-key's coverage/possession split, pinned as the review found it
/// (S343, the third round's P1): a widened carry gives an admitted joiner
/// a *family-coverage* entry, never *possession evidence*. A joiner's
/// admission proves nothing about what it holds --- it may not have
/// bootstrapped yet (PRD 0027 R5) --- so a synthetic proposal at the
/// prefix would let the incumbents abandon every actual holder while the
/// offline joiner's fabricated entry satisfies the serving check, and the
/// attested data would be gone for good. The joiner's entry is zero:
/// `binds` still counts the key, the join is unmoved, and holder status
/// is earned through the joiner's own report.
#[test]
fn a_widened_carry_claims_no_possession_for_the_joiner() {
    let departed = attested(&[(1, 2), (2, 2)]);
    let wide = departed.refounded([1, 2, GONE, 4], &prefix(GONE, 2));
    assert_eq!(wide.bound(), 2);
    assert_eq!(
        wide.proposal_of(4),
        Some(0),
        "the joiner's entry is coverage, not a claim of holding"
    );

    let mut tracker = Stability::new([1, 2, GONE, 4]);
    for holder in [1, 2] {
        tracker
            .report_cut(crate::metis::Vouched::trust(
                holder,
                &Cut::from_witnessed(vector(&[(GONE, 2)])),
            ))
            .expect("on roster");
    }
    let _ = tracker
        .abandon_attested(&wide)
        .expect("the re-keyed attestation binds the widened family");

    // The actual holders leave one by one. The second refusal is the pin:
    // the offline joiner's synthetic entry must not serve the bound.
    let _ = tracker
        .abandon(1)
        .expect("station 2 still serves the bound");
    assert_eq!(
        tracker.abandon(2),
        Err(AbandonRefusal::StrandsAttestation {
            station: 2,
            stranded: GONE,
        }),
        "abandoning the last real holder strands the attestation; the joiner's \
         coverage entry is not possession"
    );

    // The joiner earns holder status the honest way: its own report
    // reaches the bound (it bootstrapped and holds the base), and the
    // abandon clears.
    tracker
        .report_cut(crate::metis::Vouched::trust(
            4,
            &Cut::from_witnessed(vector(&[(GONE, 2)])),
        ))
        .expect("on roster");
    let _ = tracker
        .abandon(2)
        .expect("the joiner's report now serves the bound");
}
