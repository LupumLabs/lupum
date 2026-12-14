//! The fleet carriage of recorded membership (PRD 0028, sequencing step
//! four): a joiner carried through the whole shipped recipe, end to end.
//!
//! The unit pins in `crate::metis::tests::arrival` prove the machine's
//! doors; these exhibits prove the *recipe* --- the roster read from the
//! record just sealed, both trackers widening in one act, the joiner's
//! allocator opening at bottom, and a checkpoint re-stamped for a station
//! that never held one. R-35's two charter-waiting falsifiers are
//! discharged here: falsifier 6 (join-during-window) by the headline
//! exhibit's sealed join, and falsifier 5 (partition-heal wrong-family,
//! with the delayed cross-epoch replay as its strengthened form) by the
//! late-tail and replay exhibits. PRD 0028 falsifier 7 lands whole: the
//! attested fleet admits, the racing attestation moves no record byte,
//! and the round frozen by an attestation prices the arrival one
//! boundary. Falsifier 8's verdict is in `carry_departures` and pinned
//! at `crate::metis::tests::departure`: riding the record *relocates*
//! the S340 cure (the attestation re-keys over the family the new plane
//! opens with) rather than retiring it. The R-89 counterweight --- a
//! locally abandoned member stalls a tagged window at its own adopt door
//! --- is exhibited live, with its caller-side cure.

extern crate alloc;

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use core::num::NonZeroUsize;

use crate::metis::tests::support::dot as d;
use crate::metis::{ArrivalRound, SealRecord, VersionVector};

use super::super::fabric::Fabric;
use super::super::replica::Replica;
use super::super::{
    Note, act, assert_converged, crash, fleet_of, lineage_of, resync, retained_ground,
};
use super::{ROSTER, condense_at, horizon};

/// One write from every present member, drained, then a seal declared
/// from station 1 and drained: the generic boundary crossing the arrival
/// exhibits compose over.
fn seal_once(fabric: &mut Fabric, fleet: &mut BTreeMap<u32, Replica>) {
    let stations: Vec<u32> = fleet.keys().copied().collect();
    for &station in &stations {
        let _ = act(fabric, fleet, station, |replica, out| {
            replica.insert_visible(0, out)
        });
    }
    fabric.drain(fleet);
    let _ = act(fabric, fleet, 1, Replica::try_declare)
        .expect("the settled plane declares its boundary");
    fabric.drain(fleet);
}

/// Every named member's operator admits `joiners`, and the fabric carries
/// the endorsements until each admitting member's round is complete.
fn admit_at(
    fabric: &mut Fabric,
    fleet: &mut BTreeMap<u32, Replica>,
    members: &[u32],
    joiners: &[u32],
) {
    for &station in members {
        act(fabric, fleet, station, |replica, out| {
            replica.open_arrival(joiners, out)
        })
        .expect("an incumbent's admission opens over the newest seal");
    }
    fabric.drain(fleet);
    for &station in members {
        let round = fleet[&station]
            .epochs()
            .arrival()
            .expect("the admitting member holds its round");
        assert!(
            round.complete(),
            "station {station}: the round completes once every family word folds"
        );
    }
}

/// Installs the admitted joiner from an incumbent's re-stamped checkpoint
/// and the lineage proof that admits it, then repairs it into the live
/// fleet: the carriage recipe under test.
fn install_admitted_joiner(
    fabric: &mut Fabric,
    fleet: &mut BTreeMap<u32, Replica>,
    station: u32,
    depth: NonZeroUsize,
) {
    fabric.admit(station);
    let checkpoint = fleet[&1]
        .joiner_checkpoint_for(station)
        .expect("an incumbent at its seal re-stamps for the admitted station");
    let lineage = lineage_of(&fleet[&1]);
    let ground = retained_ground(&ROSTER, &ROSTER, lineage);
    let joiner = Replica::bootstrap(checkpoint, &ground, depth)
        .expect("the joiner bootstraps from the very proof that admits it");
    assert_eq!(
        joiner.epochs(),
        fleet[&1].epochs(),
        "the joiner's recognizer agrees with the incumbents'"
    );
    assert_eq!(joiner.effective_order(), fleet[&1].effective_order());
    let _ = fleet.insert(station, joiner);
    resync(fabric, fleet, station);
    fabric.drain(fleet);
}

mod assent;
mod attestation;
mod bootstrap;
mod recovery;
