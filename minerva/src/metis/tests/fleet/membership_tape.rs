//! The membership schedule tape: the recorded-membership machinery under
//! a byte-driven adversary (R-90's named future work, taken at S346).
//!
//! The epoch schedule tape drives the lifecycle over a fixed roster; this
//! sibling drives the roster itself. Two ops join the alphabet: an
//! operator's admission (`open_arrival` at one member --- deliberately not
//! at all members, so partial rounds, parked endorsements, and racing
//! declarations are the common case, not the exception) and an operator's
//! eviction (sever, then every survivor abandons and opens the departure
//! round). A joiner installs through the shipped carriage the moment any
//! member's retained record admits it: re-stamped checkpoint, lineage
//! proof, `bootstrap`, repair lane --- under whatever severance and
//! traffic the tape has in flight.
//!
//! S814 adds a second membership interpreter over the same alphabet. The
//! original remains crash-only; the sibling fixes `Epochs::recorded`, derives
//! declaration identities locally, carries exact content-bound reports, and
//! keeps the departure round in machine custody through crashes. At a seal,
//! the record narrows the active family while the fence re-grounds at the
//! consigned base's compacted prefix. The base and crash-only tape bytes keep
//! their meaning.
//!
//! Eviction is permanent in this tape model: an attested member is
//! gone (the exhibits' posture --- an attested-but-alive member that
//! seals past its eviction is outside the crash-only model), so a heal
//! op restores every link *except* the evicted members', and the closing
//! laws range over the survivors and installed joiners.
//!
//! After the tape: heal (minus the evicted), drain, install any joiner
//! whose admission sealed during the drain, drain again, and assert the
//! fleet-wide laws --- convergence, quiescence, and the membership laws
//! (every survivor's roster carries every installed joiner; every
//! survivor holds the attestation of every completed eviction).

extern crate alloc;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use core::num::NonZeroUsize;

#[cfg(test)]
use super::Note;
#[cfg(test)]
use proptest::prelude::*;

use super::fabric::Fabric;
use super::replica::Replica;
use super::tape::{Cursor, Delivery, assert_quiescent};
use super::{
    act, assert_converged, crash, fleet_of, lineage_of, recorded_fleet_of, resync, retained_ground,
};
use crate::metis::{EpochProfile, SealedEpoch};

/// The founding roster, the base tape's own.
const ROSTER: [u32; 3] = [1, 2, 3];

/// The op cap: admissions and evictions are heavier than lifecycle ops,
/// so the membership tape runs shorter programs than the base tape's 48.
const MAX_OPS: usize = 40;

/// The admittable pool. Two candidates bound the fleet at five members
/// and give the mutator a second admission to race against the first.
const CANDIDATES: [u32; 2] = [4, 5];

/// The retained-lineage depth every member runs.
fn horizon() -> NonZeroUsize {
    NonZeroUsize::new(2).expect("positive")
}

/// The live members: every replica in the fleet that has not been
/// evicted. Ops select their station from this set, so a tape byte
/// always names a member that can lawfully act.
fn live(fleet: &BTreeMap<u32, Replica>, evicted: &BTreeSet<u32>) -> Vec<u32> {
    fleet
        .keys()
        .copied()
        .filter(|station| !evicted.contains(station))
        .collect()
}

/// The current roster of `replica`, as the caller's configured slice.
fn roster_of(replica: &Replica) -> Vec<u32> {
    replica.epochs().roster().collect()
}

fn epoch_window_blocks_eviction(profile: EpochProfile, window_open: bool) -> bool {
    matches!(profile, EpochProfile::Recorded) && window_open
}

/// The oldest retained generation's membership pair.
///
/// Admissions widen both sets and are disjoint, so subtracting the retained
/// suffix recovers the exact pre-suffix ground.
fn oldest_ground(replica: &Replica) -> (Vec<u32>, Vec<u32>) {
    let epochs = replica.epochs();
    let admitted: BTreeSet<u32> = epochs
        .sealed()
        .filter_map(|sealed| sealed.admission())
        .flat_map(crate::metis::Admission::joiners)
        .collect();
    let evicted: BTreeSet<u32> = epochs
        .sealed()
        .filter_map(SealedEpoch::eviction)
        .map(crate::metis::RecordedEviction::station)
        .collect();
    let roster = epochs
        .roster()
        .filter(|station| !admitted.contains(station))
        .collect();
    let mut family: BTreeSet<u32> = epochs
        .family()
        .filter(|station| !admitted.contains(station))
        .collect();
    family.extend(evicted.difference(&admitted).copied());
    (roster, family.into_iter().collect())
}

/// Installs every candidate some live member's retained record admits
/// and the fleet does not yet run, through the shipped carriage: the
/// fabric learns the station, an incumbent at its seal re-stamps a
/// checkpoint, the joiner bootstraps from the very proof that admits it,
/// and the repair lane serves it into the live traffic. Returns whether
/// anything installed (the closing drain loops until this goes quiet).
///
/// `joiner_checkpoint_for` returning `None` is lawful (the incumbent has
/// state the re-stamp cannot yet speak for); the install retries on a
/// later sweep. A `bootstrap` refusal from an honest incumbent's own
/// checkpoint and proof is *not* lawful --- that is the finding this
/// tape exists to catch, so it panics with the tape as reproducer.
fn install_admitted(
    fabric: &mut Fabric,
    fleet: &mut BTreeMap<u32, Replica>,
    evicted: &BTreeSet<u32>,
) -> bool {
    let mut installed = false;
    for candidate in CANDIDATES {
        if fleet.contains_key(&candidate) {
            continue;
        }
        let sponsor = live(fleet, evicted).into_iter().find(|station| {
            fleet[station]
                .epochs()
                .sealed()
                .filter_map(|sealed| sealed.admission())
                .any(|admission| admission.admits(candidate))
        });
        let Some(sponsor) = sponsor else {
            continue;
        };
        let Some(checkpoint) = fleet[&sponsor].joiner_checkpoint_for(candidate) else {
            continue;
        };
        let (roster, family) = oldest_ground(&fleet[&sponsor]);
        let lineage = lineage_of(&fleet[&sponsor]);
        let ground = retained_ground(&roster, &family, lineage);
        let joiner = Replica::bootstrap(checkpoint, &ground, horizon())
            .expect("an admitted joiner bootstraps from the proof that admits it");
        fabric.admit(candidate);
        let _ = fleet.insert(candidate, joiner);
        resync(fabric, fleet, candidate);
        installed = true;
    }
    installed
}

/// Interprets a byte tape over a fleet whose membership moves.
///
/// The first eight bytes seed the fabric; the rest are `(opcode,
/// argument)` pairs capped at [`MAX_OPS`], addresses reading from the
/// tape's second end exactly as the base tape's addressed arm. `opcode %
/// 10` selects the op; the argument selects operands over the *live*
/// member set:
///
/// * `0`--`7`: the base tape's alphabet --- insert, delete, move,
///   declare, step, sever, heal, crash --- over the live members, with
///   two membership-aware differences: heal restores every link except
///   an evicted member's, and a crash rehydrates against the crashing
///   replica's own current roster (after a widening seal the configured
///   roster is the record's, the recipe's own rebuild rule).
/// * `8` Admit: the selected member's operator opens the arrival for the
///   next uninstalled candidate and endorses it. One member, not all:
///   further opens come from further `8`s, so incomplete rounds, parked
///   peer endorsements, and `NoRound` schedules are the default. Every
///   refusal is a lawful outcome and absorbed.
/// * `9` Evict: every survivor opens the departure round, then the selected
///   victim is cut off for good. Before the cut, the fabric heals and
///   drains: the departure door's `Ragged` refusal makes that repair a
///   caller duty, not an adversarial schedule. The proposals themselves
///   remain in flight, so their attestation still races later tape
///   operations. Guarded to keep at least two survivors, so departure
///   rounds stay multi-party and convergence stays a claim about a fleet.
///
/// After every op, any admission a retained record carries installs its
/// joiner through the shipped carriage ([`install_admitted`]).
#[allow(clippy::cognitive_complexity, clippy::too_many_lines)]
fn interpret_with(tape: &[u8], delivery: Delivery, profile: EpochProfile) {
    let mut seed = [0u8; 8];
    for (slot, byte) in seed.iter_mut().zip(tape.iter()) {
        *slot = *byte;
    }
    let mut cursor = Cursor::new(tape);

    let mut fleet = match profile {
        EpochProfile::CrashOnly => fleet_of(&ROSTER, horizon()),
        EpochProfile::Recorded => recorded_fleet_of(&ROSTER, horizon()),
    };
    let mut fabric = Fabric::new(u64::from_le_bytes(seed), &ROSTER, 7);
    let mut evicted: BTreeSet<u32> = BTreeSet::new();

    for _ in 0..MAX_OPS {
        let Some((opcode, argument)) = cursor.op() else {
            break;
        };
        let members = live(&fleet, &evicted);
        let station = members[usize::from(argument) % members.len()];
        let at = (usize::from(argument) / 3) % 8;
        let to = (usize::from(argument) / 24) % 8;
        match opcode % 10 {
            0 => {
                let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
                    replica.insert_visible(at, out)
                });
            }
            1 => {
                let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
                    replica.delete_visible(at, out)
                });
            }
            2 => {
                // The recipe's deferral duty, as the base tape honors it:
                // an adopted replica edits natively instead of minting a
                // movement testimony.
                if fleet[&station].adopted() {
                    let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
                        replica.delete_visible(at, out)
                    });
                } else {
                    let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
                        replica.move_visible(at, Some(to), out)
                    });
                }
            }
            3 => {
                let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
                    replica.try_declare(out)
                });
            }
            4 => {
                let steps = usize::from(argument) % 32 + 1;
                for _ in 0..steps {
                    let address = match delivery {
                        Delivery::Seeded => None,
                        Delivery::Addressed => cursor.address(),
                    };
                    let _ = fabric.step_addressed(&mut fleet, address);
                }
            }
            5 => fabric.sever(&[station]),
            6 => {
                fabric.heal();
                let gone: Vec<u32> = evicted.iter().copied().collect();
                fabric.sever(&gone);
            }
            7 => {
                crash(&mut fleet, horizon(), station);
                resync(&mut fabric, &fleet, station);
            }
            8 => {
                if let Some(candidate) = CANDIDATES
                    .iter()
                    .copied()
                    .find(|candidate| !fleet.contains_key(candidate))
                {
                    // Acceptance and refusal are both lawful: Unfounded,
                    // Premature, AlreadyPresent, a competing round --- the
                    // machine's vocabulary is the shield, exactly as the
                    // base tape treats a mid-traffic declaration.
                    let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
                        replica.open_arrival(&[candidate], out)
                    });
                }
            }
            _ => {
                if members.len() > 2 {
                    // `Ragged` is a refusal before mutation and explicitly
                    // assigns repair to the caller. Satisfy that duty before
                    // silencing the victim; the Depart notes emitted below
                    // are left scheduled, preserving the attestation race.
                    fabric.heal();
                    let gone: Vec<u32> = evicted.iter().copied().collect();
                    fabric.sever(&gone);
                    fabric.drain(&mut fleet);
                    while install_admitted(&mut fabric, &mut fleet, &evicted) {
                        fabric.drain(&mut fleet);
                    }

                    let current = live(&fleet, &evicted);
                    // Do not overlap two incomplete evictions: a departure
                    // round's family is the survivors known when it opens.
                    // Also wait until every recorded joiner is installed;
                    // otherwise the round would name a roster member with no
                    // replica to speak its proposal.
                    let prior_complete = evicted.iter().all(|&prior| {
                        current
                            .iter()
                            .all(|member| fleet[member].attested(prior).is_some())
                    });
                    let expected: BTreeSet<u32> = current.iter().copied().collect();
                    let roster_ready = current.iter().all(|member| {
                        roster_of(&fleet[member])
                            .into_iter()
                            .filter(|station| !evicted.contains(station))
                            .collect::<BTreeSet<_>>()
                            == expected
                    });
                    let transition_open = current.iter().any(|member| fleet[member].adopted());
                    let epoch_window_open = current
                        .iter()
                        .any(|member| fleet[member].epochs().candidates().next().is_some());
                    let blocked_by_epoch_window =
                        epoch_window_blocks_eviction(profile, epoch_window_open);
                    let survivors: Vec<u32> = current
                        .into_iter()
                        .filter(|&member| member != station)
                        .collect();
                    if survivors.len() >= 2
                        && prior_complete
                        && roster_ready
                        && !transition_open
                        && !blocked_by_epoch_window
                    {
                        for &survivor in &survivors {
                            let _ = act(&mut fabric, &mut fleet, survivor, |replica, out| {
                                replica.open_departure(station, out)
                            })
                            .expect("the repaired survivor proposes a gap-free departure prefix");
                        }
                        let _ = evicted.insert(station);
                        fabric.sever(&[station]);
                    }
                }
            }
        }
        let _ = install_admitted(&mut fabric, &mut fleet, &evicted);
    }

    // Settle: reconnect the survivors (never the evicted) and drive the
    // tape's pending membership decisions to their records, as a real
    // fleet's operators would. The arrival round is operator-local state
    // (each member's round carries its own voice), so convergence is a
    // claim about a fleet whose rounds have been consumed by a seal or
    // superseded --- the exhibits' own posture. Each settle pass:
    //
    // 1. drain;
    // 2. retry every survivor's departure round for every eviction not
    //    yet attested everywhere (a ragged holding heals as traffic
    //    drains, and the retry needs no separate lane);
    // 3. for the first candidate that is admitted-but-uninstalled or
    //    named by any member's open round: every operator opens (the
    //    decision reaches every operator eventually --- a completed round
    //    IS every operator's word), every member writes once, and each
    //    member offers a declaration --- a complete round tags, a frozen
    //    round rides plain and dies by supersession, and the re-open on
    //    the next pass completes over the surviving family;
    // 4. install whatever the record now admits.
    //
    // The pass count is bounded: two candidates, each worth at most a
    // freeze-supersede-readmit cycle, plus eviction retries. A fleet
    // still holding an open round, an uninstalled admission, or a
    // half-attested eviction after the bound is wedged, and the tape is
    // the reproducer.
    fabric.heal();
    let gone: Vec<u32> = evicted.iter().copied().collect();
    fabric.sever(&gone);
    for _ in 0..8 {
        fabric.drain(&mut fleet);
        // The consumer's anti-entropy duty, run among the survivors: an
        // evicted member's unflushed sends are lost with it, so a
        // survivor that held its traffic re-serves the others up to the
        // agreed bound. Without this lane two survivors lawfully diverge
        // on the departed station's data forever --- the tape's first
        // catch, and the recipe's own reason the duty exists.
        let wedged = live(&fleet, &evicted)
            .iter()
            .any(|member| fleet[member].epochs().candidates().count() > 0);
        if !evicted.is_empty() || wedged {
            for member in live(&fleet, &evicted) {
                resync(&mut fabric, &fleet, member);
            }
            fabric.drain(&mut fleet);
        }
        let members = live(&fleet, &evicted);
        for &station in &evicted {
            let unattested = members
                .iter()
                .any(|member| fleet[member].attested(station).is_none());
            if unattested {
                for &survivor in &members {
                    let _ = act(&mut fabric, &mut fleet, survivor, |replica, out| {
                        replica.open_departure(station, out)
                    });
                }
                fabric.drain(&mut fleet);
            }
        }
        let pending = CANDIDATES.iter().copied().find(|&candidate| {
            !fleet.contains_key(&candidate)
                && live(&fleet, &evicted).iter().any(|member| {
                    let held = fleet[member]
                        .epochs()
                        .arrival()
                        .is_some_and(|round| round.admission().admits(candidate));
                    let admitted = fleet[member]
                        .epochs()
                        .sealed()
                        .filter_map(|sealed| sealed.admission())
                        .any(|admission| admission.admits(candidate));
                    held || admitted
                })
        });
        let _ = install_admitted(&mut fabric, &mut fleet, &evicted);
        let Some(candidate) = pending else {
            let members = live(&fleet, &evicted);
            let open_rounds = members
                .iter()
                .any(|member| fleet[member].epochs().arrival().is_some());
            let open_windows = members
                .iter()
                .any(|member| fleet[member].epochs().candidates().count() > 0);
            let unattested = evicted.iter().any(|&gone| {
                members
                    .iter()
                    .any(|member| fleet[member].attested(gone).is_none())
            });
            let unrecorded_eviction = matches!(profile, EpochProfile::Recorded)
                && members
                    .iter()
                    .any(|member| fleet[member].epochs().departure().is_some());
            if open_rounds || unrecorded_eviction {
                // A round over a boundary whose joiner is already
                // installed (or a stale base): a plain boundary crossing
                // supersedes it.
                settle_boundary(&mut fabric, &mut fleet, &evicted);
            }
            if !open_rounds && !open_windows && !unattested && !unrecorded_eviction {
                break;
            }
            // An open window or a pending attestation needs cadence, not
            // new work: the next pass's repair lane re-states risen
            // floors and round positions, and the drain polls the
            // machines forward. A state that survives every pass reaches
            // the closing asserts as the wedge it is.
            continue;
        };
        for &member in &live(&fleet, &evicted) {
            let _ = act(&mut fabric, &mut fleet, member, |replica, out| {
                replica.open_arrival(&[candidate], out)
            });
        }
        settle_boundary(&mut fabric, &mut fleet, &evicted);
        let _ = install_admitted(&mut fabric, &mut fleet, &evicted);
    }
    fabric.drain(&mut fleet);
    while install_admitted(&mut fabric, &mut fleet, &evicted) {
        fabric.drain(&mut fleet);
    }

    // The evicted are gone by the recorded model; the laws range over
    // the members that remain.
    for station in &evicted {
        let _ = fleet.remove(station);
    }
    let survivors: Vec<u32> = fleet.keys().copied().collect();
    for &station in &survivors {
        assert!(
            fleet[&station].epochs().arrival().is_none(),
            "station {station}: an arrival round survived the settle --- a wedge",
        );
    }
    assert_converged(&fleet);
    assert_quiescent(&fleet);

    // The membership laws. Every installed joiner is on every survivor's
    // roster (the seal that admitted it widened every member
    // identically), and every eviction is attested at every survivor
    // (the departure round sealed fleet-wide; the settle retried it) ---
    // half-applied membership is the divergence this tape exists to
    // catch.
    for &station in &survivors {
        let roster: BTreeSet<u32> = fleet[&station].epochs().roster().collect();
        for candidate in CANDIDATES {
            if fleet.contains_key(&candidate) {
                assert!(
                    roster.contains(&candidate),
                    "station {station}: installed joiner {candidate} is missing from the roster"
                );
            }
        }
        for &gone in &evicted {
            assert!(
                fleet[&station].attested(gone).is_some(),
                "station {station}: eviction of {gone} never attested --- a wedge",
            );
            if matches!(profile, EpochProfile::Recorded) {
                assert!(
                    fleet[&station]
                        .epochs()
                        .family()
                        .all(|member| member != gone),
                    "station {station}: recorded eviction {gone} never narrowed the active family"
                );
                assert_eq!(
                    fleet[&station].attested(gone),
                    Some(fleet[&station].refounded_prefix(gone)),
                    "station {station}: recorded eviction {gone} carried an old-plane coordinate"
                );
            }
        }
    }
}

/// One boundary crossing during the settle: every live member writes
/// once, the traffic drains, each member offers a declaration (a Decline
/// is lawful; a member holding a complete round tags), and the traffic
/// drains again --- `seal_once`'s shape, tolerant of refusals.
fn settle_boundary(
    fabric: &mut Fabric,
    fleet: &mut BTreeMap<u32, Replica>,
    evicted: &BTreeSet<u32>,
) {
    let members = live(fleet, evicted);
    for &member in &members {
        let _ = act(fabric, fleet, member, |replica, out| {
            replica.insert_visible(0, out)
        });
    }
    fabric.drain(fleet);
    for &member in &members {
        let _ = act(fabric, fleet, member, Replica::try_declare);
    }
    fabric.drain(fleet);
}

/// The libFuzzer leg's entry point: the addressed arm, for the same
/// reason the base tape's leg runs it --- the mutator's edge is steering
/// which envelope moves, and membership schedules (a parked endorsement
/// racing its round's completion, an attestation racing a tag) are
/// envelope-order schedules.
pub(in crate::metis) fn run_membership_tape(tape: &[u8]) {
    interpret_with(tape, Delivery::Addressed, EpochProfile::CrashOnly);
}

/// The recorded-eviction sibling. Its opcode modulus is unchanged, so the
/// existing membership interpreter's bytes retain their exact meaning.
pub(in crate::metis) fn run_recorded_membership_tape(tape: &[u8]) {
    interpret_with(tape, Delivery::Addressed, EpochProfile::Recorded);
}

#[cfg(test)]
#[test]
fn a_directed_admission_and_eviction_survive_the_tape() {
    // A hand-laid program: settle, admit 4 (all three operators), step,
    // evict 3, step, then let the closing drain finish whatever the ops
    // left open. Smoke, not schedule: the adversarial schedules are the
    // property's and the fuzzer's job.
    let mut tape = alloc::vec![7u8, 3, 9, 1, 4, 200];
    tape.extend_from_slice(&[0, 0, 0, 1, 0, 2, 4, 255, 3, 0, 4, 255, 4, 255]);
    tape.extend_from_slice(&[8, 0, 8, 1, 8, 2, 4, 255, 3, 0, 4, 255, 4, 255]);
    tape.extend_from_slice(&[9, 2, 4, 255, 3, 0, 4, 255, 4, 255]);
    interpret_with(&tape, Delivery::Seeded, EpochProfile::CrashOnly);
    interpret_with(&tape, Delivery::Seeded, EpochProfile::Recorded);
}

#[cfg(test)]
#[test]
fn crash_only_eviction_opcode_is_not_blocked_by_a_candidate_window() {
    assert!(!epoch_window_blocks_eviction(EpochProfile::CrashOnly, true));
    assert!(epoch_window_blocks_eviction(EpochProfile::Recorded, true));

    // Declare without stepping traffic, then issue the existing eviction
    // opcode. This byte spelling predates the recorded sibling.
    let mut tape = alloc::vec![0u8; 8];
    tape.extend_from_slice(&[3, 0, 9, 2, 4, 255, 4, 255, 4, 255]);
    interpret_with(&tape, Delivery::Addressed, EpochProfile::CrashOnly);
}

#[cfg(test)]
#[test]
fn a_recorded_departure_replays_across_a_crash_before_its_seal() {
    let mut tape = alloc::vec![0u8; 8];
    tape.extend_from_slice(&[
        9, 2, // evict station 3, leaving the proposal traffic in flight
        7, 0, // crash station 1 with its own proposal durably journaled
        4, 255, 3, 0, 4, 255, 4, 255,
    ]);
    interpret_with(&tape, Delivery::Addressed, EpochProfile::Recorded);
}

#[cfg(test)]
#[test]
fn a_recorded_eviction_carries_historical_context_across_the_next_seal() {
    let tape = [
        0, 0, 0, 0, 9, 10, 110, 192, 182, 158, 132, 208, 170, 101, 139, 125, 96, 136, 138, 1, 84,
        169, 95, 39, 180, 244, 107, 44, 135, 236, 136, 225, 173, 207, 144, 60, 73, 147, 241, 147,
        195, 102, 74, 100, 74, 134, 178, 223, 143, 131, 88, 19, 192, 203, 225, 90, 210, 52, 37, 99,
        251, 245, 18, 102, 233, 32, 21, 41, 77, 234, 233, 102, 14, 110, 117, 252, 114,
    ];
    run_recorded_membership_tape(&tape);
}

#[cfg(test)]
#[test]
fn a_recorded_departure_retry_reuses_its_fenced_journal_entry() {
    let mut one = Replica::new_recorded(1, &ROSTER, horizon());
    let mut two = Replica::new_recorded(2, &ROSTER, horizon());
    let mut three = Replica::new_recorded(3, &ROSTER, horizon());

    let mut traffic = Vec::new();
    let _ = three.insert_visible(0, &mut traffic);
    let mut ignored = Vec::new();
    for note in &traffic {
        one.handle(note, &mut ignored);
    }

    let mut one_out = Vec::new();
    let one_proposal = one
        .open_departure(3, &mut one_out)
        .expect("station 1 holds the departing dot contiguously");
    let one_note = one_out
        .iter()
        .find(|note| matches!(note, Note::Depart { by: 1, .. }))
        .cloned()
        .expect("station 1 emits its proposal");

    let mut two_out = Vec::new();
    let two_proposal = two
        .open_departure(3, &mut two_out)
        .expect("station 2 proposes bottom");
    let two_note = two_out
        .iter()
        .find(|note| matches!(note, Note::Depart { by: 2, .. }))
        .cloned()
        .expect("station 2 emits its proposal");
    assert!(one_proposal > two_proposal);

    one.handle(&two_note, &mut ignored);
    two.handle(&one_note, &mut ignored);
    assert_eq!(two.attested(3), Some(one_proposal));
    let own_entries = |replica: &Replica| {
        replica
            .journal()
            .notes
            .iter()
            .filter(|note| matches!(note, Note::Depart { by: 2, .. }))
            .count()
    };
    assert_eq!(own_entries(&two), 1);

    two_out.clear();
    let repeated = two
        .open_departure(3, &mut two_out)
        .expect("the sealed round retains station 2's proposal");
    assert_eq!(repeated, two_proposal);
    assert_eq!(own_entries(&two), 1);
    assert!(
        two_out.iter().any(
            |note| matches!(note, Note::Depart { by: 2, prefix, .. } if *prefix == two_proposal)
        )
    );

    let journal = two.journal().clone();
    let mut restarted = Replica::rehydrate(2, &ROSTER, horizon(), &journal);
    assert_eq!(restarted.attested(3), Some(one_proposal));
    two_out.clear();
    assert_eq!(
        restarted
            .open_departure(3, &mut two_out)
            .expect("crash replay restores the original local proposal"),
        two_proposal
    );
    assert_eq!(own_entries(&restarted), 1);
}

#[cfg(test)]
#[test]
fn a_recorded_eviction_rehydrates_at_its_refounded_fence() {
    let mut fleet = recorded_fleet_of(&ROSTER, horizon());
    let mut fabric = Fabric::new(0xE81C_7100, &ROSTER, 0);
    for station in [1, 2] {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.open_departure(3, out)
        })
        .expect("each survivor proposes a gap-free prefix");
    }
    fabric.drain(&mut fleet);

    let evicted = BTreeSet::from([3]);
    fabric.sever(&[3]);
    settle_boundary(&mut fabric, &mut fleet, &evicted);
    let fence = fleet[&1]
        .departure_fence(3)
        .expect("the eviction seal carries its re-founded fence");
    assert_eq!(fence, fleet[&1].refounded_prefix(3));

    crash(&mut fleet, horizon(), 1);
    assert_eq!(fleet[&1].departure_fence(3), Some(fence));
    assert_eq!(fleet[&1].attested(3), Some(fence));
}

#[cfg(test)]
#[test]
fn retained_declaration_from_an_evicted_minter_remains_an_exact_duplicate() {
    let mut fleet = recorded_fleet_of(&ROSTER, horizon());
    let mut fabric = Fabric::new(0xE81C_7101, &ROSTER, 0);
    for station in ROSTER {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.insert_visible(0, out)
        });
    }
    fabric.drain(&mut fleet);
    let declaration = act(&mut fabric, &mut fleet, 3, |replica, out| {
        let _ = replica
            .try_declare(out)
            .expect("the settled minter opens the first window");
        out.iter()
            .find(|note| matches!(note, Note::DeclareRecorded { .. }))
            .cloned()
            .expect("the minter emits its recorded declaration")
    });
    fabric.drain(&mut fleet);

    for station in [1, 2] {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.open_departure(3, out)
        })
        .expect("each survivor proposes a gap-free prefix");
    }
    fabric.drain(&mut fleet);
    let evicted = BTreeSet::from([3]);
    fabric.sever(&[3]);
    settle_boundary(&mut fabric, &mut fleet, &evicted);

    let receiver = fleet.get_mut(&1).expect("station 1 survives");
    let epochs_before = receiver.epochs().clone();
    let authority_before = receiver.candidate_authority().clone();
    let journal_len = receiver.journal_notes_len();
    let resurgence_count = receiver.resurgences().count();
    let mut out = Vec::new();
    receiver.handle(&declaration, &mut out);

    assert_eq!(receiver.epochs(), &epochs_before);
    assert_eq!(receiver.candidate_authority(), &authority_before);
    assert_eq!(receiver.journal_notes_len(), journal_len);
    assert_eq!(receiver.resurgences().count(), resurgence_count);
    assert_eq!(out, Vec::new());
}

#[cfg(test)]
proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    /// The membership law under arbitrary bytes: any tape of edits,
    /// declarations, partial admissions, evictions, severance, and
    /// crashes heals, drains, installs what the record admits, and
    /// converges over the surviving membership.
    #[test]
    fn any_membership_tape_heals_drains_and_converges(
        tape in prop::collection::vec(any::<u8>(), 0..96),
    ) {
        interpret_with(&tape, Delivery::Seeded, EpochProfile::CrashOnly);
    }

    /// The same law under the addressed arm: the in-tree gate for the
    /// door the libFuzzer leg drives, so the fuzz target is never the
    /// only thing exercising it.
    #[test]
    fn any_addressed_membership_tape_heals_drains_and_converges(
        tape in prop::collection::vec(any::<u8>(), 0..96),
    ) {
        run_membership_tape(&tape);
    }

    /// The same alphabet under immutable recorded authority. Crashes replay
    /// content-bound reports, and eviction seals re-ground their fences at
    /// every re-foundation reached by the tape.
    #[test]
    fn any_recorded_membership_tape_heals_drains_and_converges(
        tape in prop::collection::vec(any::<u8>(), 0..96),
    ) {
        run_recorded_membership_tape(&tape);
    }
}

#[cfg(test)]
fn refound_recorded_departure(written: u8, deleted: u8) {
    let mut fleet = recorded_fleet_of(&ROSTER, horizon());
    let mut fabric = Fabric::new(0, &ROSTER, 0);
    for _ in 0..written {
        let _ = act(&mut fabric, &mut fleet, 1, |replica, out| {
            replica.insert_visible(0, out)
        });
    }
    fabric.drain(&mut fleet);
    for _ in 0..deleted {
        let _ = act(&mut fabric, &mut fleet, 2, |replica, out| {
            replica.delete_visible(0, out)
        })
        .expect("the selected departing element exists");
    }
    fabric.drain(&mut fleet);

    for station in [2, 3] {
        let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.open_departure(1, out)
        })
        .expect("each survivor holds the departing station's complete prefix");
    }
    fabric.drain(&mut fleet);
    let evicted = BTreeSet::from([1]);
    fabric.sever(&[1]);
    settle_boundary(&mut fabric, &mut fleet, &evicted);

    for station in [2, 3] {
        let replica = &fleet[&station];
        let sealed = replica
            .epochs()
            .newest_sealed()
            .expect("the eviction seals");
        assert_eq!(
            sealed.eviction().map(crate::metis::RecordedEviction::bound),
            Some(u64::from(written))
        );
        assert_eq!(replica.refounded_prefix(1), u64::from(written - deleted));
        assert_eq!(replica.attested(1), Some(u64::from(written - deleted)));
    }
    for station in [2, 3] {
        crash(&mut fleet, horizon(), station);
        resync(&mut fabric, &fleet, station);
    }
    fabric.drain(&mut fleet);
    for station in [2, 3] {
        act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.open_arrival(&[4], out)
        })
        .expect("the survivors can open an arrival over the consigned base");
    }
    fabric.drain(&mut fleet);
    for station in [2, 3] {
        assert!(fleet[&station].epochs().arrival().unwrap().complete());
    }
    let _ = act(&mut fabric, &mut fleet, 2, Replica::try_declare)
        .expect("the successor uses the current consigned coordinate, not the retired bound");
    fabric.drain(&mut fleet);
    for station in [2, 3] {
        let epochs = fleet[&station].epochs();
        assert!(epochs.arrival().is_none());
        assert!(epochs.family().any(|member| member == 4));
    }
    assert!(install_admitted(&mut fabric, &mut fleet, &evicted));
    fabric.drain(&mut fleet);
    settle_boundary(&mut fabric, &mut fleet, &evicted);
    for station in [2, 3, 4] {
        assert_eq!(
            fleet[&station].effective_order(),
            fleet[&2].effective_order()
        );
        assert_eq!(fleet[&station].epochs(), fleet[&2].epochs());
        assert_eq!(
            fleet[&station].attested(1),
            Some(u64::from(written - deleted))
        );
    }
}

#[test]
fn recorded_arrival_uses_the_consigned_departure_coordinate() {
    refound_recorded_departure(1, 1);
}

#[test]
fn recorded_refoundation_retains_a_nonzero_departure_prefix() {
    refound_recorded_departure(4, 2);
}

#[cfg(test)]
proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]

    #[test]
    fn compacted_departure_bounds_survive_restore_and_bootstrap(
        written in 1u8..6,
        selected in 0u8..6,
    ) {
        refound_recorded_departure(written, selected % (written + 1));
    }
}
