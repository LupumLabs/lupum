use super::*;

/// A forked confirmation cut **cannot hide the declaration it names**.
///
/// The narrowest useful lie on the confirmation channel would be to drop a
/// concurrent declaration's dot from the cut, so a victim's confirmation
/// round completes over a *partial* candidate set and latches a winner its
/// peers do not choose. That would split the seal record in its
/// `declaration` field rather than merely its join, which is strictly worse
/// than anything the adoption channel can do.
///
/// It is refused, by a check that shipped long before any Byzantine work
/// here: [`Epochs::confirm`] re-proves the report against the declaration it
/// addresses, so a cut below that declaration's own dot is
/// [`EpochRefusal::ConfirmationDoesNotCover`]. A declaration's minter must
/// therefore always confirm with a cut covering its own dot, and since the
/// minter is the one member guaranteed to hold its own declaration, *every*
/// declaration dot enters the confirmation round's join at every member, at
/// every fault budget. The lie has nowhere to stand.
///
/// This is the Byzantine reading of the latch-completeness finding
/// (`fleet::sweep`): what was discovered as a negative result about the
/// decision space is the reason the winner cannot fork.
#[test]
fn a_forked_confirmation_cannot_hide_its_own_declaration() {
    let mut stability = Stability::new(ROSTER);
    for &station in &ROSTER {
        stability
            .report_cut(crate::metis::Vouched::trust(station, &base()))
            .expect("on roster");
    }
    let mut epochs = Epochs::new(ROSTER, NonZeroUsize::new(2).expect("positive"));
    let declaration = epochs
        .declare(
            declaration_dot(),
            Kairos::new(2, 0, 1, 0u16),
            &stability,
            &Cut::bottom(),
        )
        .expect("the settled watermark licenses the declaration");
    let epoch = declaration.address();

    // The forked cut: everything the honest confirmation carried, minus the
    // declaration's own dot.
    let understated = Cut::from_witnessed(vector(&[(1, DECLARATION.1 - 1), (2, 1), (3, 1)]));
    assert_eq!(
        epochs.confirm(epoch, &Vouched::trust(LIAR, understated)),
        Err(EpochRefusal::ConfirmationDoesNotCover {
            epoch,
            station: LIAR,
            covered: DECLARATION.1 - 1,
        }),
        "a confirmation below the declaration it names must be refused, or the \
         candidate set stops being complete at the latch"
    );
    assert_eq!(
        epochs.confirm(epoch, &Vouched::trust(LIAR, delivered())),
        Ok(()),
        "the honest cut confirms"
    );
}

/// Forking a confirmation cut at an *unchecked* coordinate either **freezes
/// the whole fleet** or **changes nothing**. Neither direction reaches the
/// record.
///
/// The coordinates [`Epochs::confirm`] does not re-prove are the ones no
/// declaration names, and the grid below sweeps both directions at every one
/// of them under two concurrent declarations, which is the configuration a
/// winner split would need.
///
/// * *Overstating* inflates the confirmation round's join *at the victim*,
///   and the latch needs the roster-wide meet to cover that join. The meet
///   is built from honest stability reports the liar cannot raise, so the
///   victim never latches, so it never adopts, so no member's adoption round
///   completes and nothing seals anywhere: fail-closed and fleet-wide, by
///   the same unanimity that stops the forked report.
/// * *Understating* only lowers a bar the watermark had already cleared.
///   Candidacy comes from *delivery*, never from the join, so a smaller join
///   cannot remove a candidate; the fleet seals the same winner over the
///   same join it would have sealed honestly.
///
/// The negative half is the load-bearing one: it says the harmless direction
/// really is harmless rather than merely unexercised.
#[test]
fn a_forked_confirmation_either_freezes_the_fleet_or_changes_nothing() {
    fn is_confirmation(note: &Note) -> bool {
        matches!(note, Note::Confirm { .. })
    }

    for (at, delta, freezes) in [
        (2u32, -1i64, false),
        (2, 1, true),
        (1, 1, true),
        (3, 1, true),
    ] {
        let mut fleet = fleet_of(&ROSTER, NonZeroUsize::new(2).expect("positive"));
        for replica in fleet.values_mut() {
            replica.tolerate_refusals();
        }
        let mut fabric = Fabric::new(0x5EED_0C17, &ROSTER, 0);
        fabric.corrupt(Equivocator::within(1).speaking(
            LIAR,
            Box::new(ForkedCut {
                to: 2,
                kind: is_confirmation,
                at,
                delta,
            }),
        ));

        for (offset, &station) in ROSTER.iter().enumerate() {
            let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
                replica.insert_visible(offset, out)
            });
        }
        fabric.drain(&mut fleet);
        // Two concurrent declarations: a real winner contest to split.
        for &station in &[1u32, LIAR] {
            let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
                replica.try_declare(out)
            })
            .expect("the settled watermark licenses the declaration");
        }
        fabric.drain(&mut fleet);

        for &station in &ROSTER {
            let replica = &fleet[&station];
            assert!(
                replica.halted().is_none(),
                "at {at} delta {delta}: station {station} halted; \
                 a confirmation fork must freeze or pass, never diverge"
            );
            if freezes {
                assert!(
                    station != 2 || replica.epochs().fixed().is_none(),
                    "at {at} delta {delta}: the deceived member latched over an inflated join"
                );
                assert_eq!(
                    replica.generation(),
                    1,
                    "at {at} delta {delta}: station {station} latched over an inflated join"
                );
                assert!(
                    replica.epochs().sealed().next().is_none(),
                    "at {at} delta {delta}: station {station} retired a seal \
                     the frozen round cannot license"
                );
            } else {
                assert_eq!(
                    replica.generation(),
                    2,
                    "at {at} delta {delta}: station {station} did not cross"
                );
            }
        }
        if !freezes {
            let witness = fleet[&1]
                .epochs()
                .sealed()
                .next()
                .expect("the seal")
                .clone();
            for &station in &ROSTER {
                let sealed = fleet[&station]
                    .epochs()
                    .sealed()
                    .next()
                    .expect("every member sealed");
                assert_eq!(
                    sealed, &witness,
                    "at {at} delta {delta}: station {station} sealed a record its peers do not hold"
                );
            }
        }
    }
}
