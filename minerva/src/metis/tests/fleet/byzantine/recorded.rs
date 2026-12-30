extern crate alloc;

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::vec;
use alloc::vec::Vec;
use core::num::{NonZeroU64, NonZeroUsize};

use crate::metis::{
    CandidateContentCommitment, CandidateReference, Departed, Dot, DotSet, EpochProfile,
    EpochRefusal, Epochs, RecordedEviction, Stability, Vouched,
};

use super::super::fabric::{Equivocator, Utterance, Voice};
use super::super::replica::{
    EpochIngressRefusal, RecoveryAuthorization, RecoveryAuthorizationError, RecoveryConfiguration,
    RecoveryOrder, RecoveryScope, candidate_commitment,
};
use super::super::{
    Fabric, Note, Replica, act, crash, lineage_of, recorded_fleet_of, resync, retained_ground,
};

const ROSTER: [u32; 4] = [1, 2, 3, 4];
const SURVIVORS: [u32; 3] = [1, 2, 3];
const DECLARER: u32 = 1;
const VICTIM: u32 = 2;
const WITNESS: u32 = 3;
const EVICTEE: u32 = 4;

fn horizon() -> NonZeroUsize {
    NonZeroUsize::new(2).expect("positive")
}

fn changed(candidate: CandidateReference) -> CandidateReference {
    let mut bytes = candidate.content().into_bytes();
    bytes[0] ^= 0x80;
    CandidateReference::new(candidate.address(), CandidateContentCommitment::new(bytes))
}

fn insert_one_each(fabric: &mut Fabric, fleet: &mut BTreeMap<u32, Replica>, roster: &[u32]) {
    for (position, &station) in roster.iter().enumerate() {
        let _ = act(fabric, fleet, station, |replica, out| {
            replica.insert_visible(position, out)
        });
    }
    fabric.drain(fleet);
}

fn declare(fabric: &mut Fabric, fleet: &mut BTreeMap<u32, Replica>, station: u32) {
    let _ = act(fabric, fleet, station, |replica, out| {
        replica
            .try_declare(out)
            .expect("a settled recorded fleet licenses the declaration")
    });
}

struct ForkedCandidate {
    to: u32,
    declaration: crate::metis::Declaration,
    candidate: CandidateReference,
}

struct ForkedDeparture {
    to: u32,
    prefix: u64,
}

impl Voice for ForkedDeparture {
    fn speak(&mut self, dst: u32, note: &Note) -> Utterance {
        match note {
            Note::Depart {
                generation,
                departing,
                by,
                ..
            } if dst == self.to => Utterance::Instead(Box::new(Note::Depart {
                generation: *generation,
                departing: *departing,
                by: *by,
                prefix: self.prefix,
            })),
            _ => Utterance::Truth,
        }
    }
}

impl Voice for ForkedCandidate {
    fn speak(&mut self, dst: u32, note: &Note) -> Utterance {
        match note {
            Note::DeclareRecorded { .. } if dst == self.to => {
                Utterance::Instead(Box::new(Note::DeclareRecorded {
                    declaration: self.declaration.clone(),
                }))
            }
            Note::ConfirmRecorded { station, cut, .. } if dst == self.to => {
                Utterance::Instead(Box::new(Note::ConfirmRecorded {
                    candidate: self.candidate,
                    station: *station,
                    cut: cut.clone(),
                }))
            }
            Note::AdoptionRecorded {
                station, counter, ..
            } if dst == self.to => Utterance::Instead(Box::new(Note::AdoptionRecorded {
                candidate: self.candidate,
                station: *station,
                counter: *counter,
            })),
            _ => Utterance::Truth,
        }
    }
}

fn prefix(station: u32, bound: u64) -> DotSet {
    let mut dots = DotSet::new();
    for counter in 1..=bound {
        let dot = Dot::from_parts(station, counter).expect("a prefix counter is nonzero");
        let _ = dots.insert(dot);
    }
    dots
}

fn declaration_stability(cut: &crate::metis::Cut, departed: Option<&Departed>) -> Stability {
    let mut stability = Stability::new(ROSTER);
    for station in ROSTER {
        stability
            .report_cut(Vouched::trust(station, cut))
            .expect("each reporter is seated");
    }
    if let Some(departed) = departed {
        let _ = stability
            .abandon_attested(departed)
            .expect("the completed departure activates");
    }
    stability
}

fn equivocated_declarations(
    fleet: &mut BTreeMap<u32, Replica>,
    mut low: Epochs,
    mut untagged: Epochs,
) -> (
    Vec<Note>,
    crate::metis::Declaration,
    crate::metis::Declaration,
    CandidateReference,
    crate::metis::Declaration,
) {
    let mut out = Vec::new();
    let original = {
        let declarer = fleet.get_mut(&DECLARER).expect("declarer is seated");
        let address = declarer
            .try_declare(&mut out)
            .expect("the settled recorded fleet licenses the declaration");
        out.iter()
            .find_map(|note| match note {
                Note::DeclareRecorded { declaration } if declaration.address() == address => {
                    Some(declaration.clone())
                }
                _ => None,
            })
            .expect("the recorded declaration is emitted")
    };
    let low_departed = low
        .departure()
        .and_then(crate::metis::Departure::sealed)
        .cloned()
        .expect("the low departure branch is complete");
    let low_stability = declaration_stability(original.cut(), Some(&low_departed));
    let (forked, forked_reference) = low
        .declare_recorded(
            original.dot(),
            original.rank(),
            &low_stability,
            fleet[&DECLARER].basis(),
            candidate_commitment,
        )
        .expect("the equivocator can mint the low eviction branch");
    let untagged_stability = declaration_stability(original.cut(), None);
    let (untagged, _) = untagged
        .declare_recorded(
            original.dot(),
            original.rank(),
            &untagged_stability,
            fleet[&DECLARER].basis(),
            candidate_commitment,
        )
        .expect("the pre-departure machine mints the omitted-tag probe");
    assert_eq!(forked.address(), original.address());
    assert_eq!(forked.rank(), original.rank());
    assert_eq!(forked.cut(), original.cut());
    assert_eq!(untagged.address(), original.address());
    assert!(original.eviction().is_some());
    assert!(forked.eviction().is_some());
    assert_ne!(forked.eviction(), original.eviction());
    assert_eq!(untagged.eviction(), None);
    assert_ne!(forked_reference.content(), candidate_commitment(&original));
    (out, original, forked, forked_reference, untagged)
}

fn abandoned_messages(
    original: &crate::metis::Declaration,
    forked: &crate::metis::Declaration,
    forked_reference: CandidateReference,
) -> Vec<Note> {
    let original_reference =
        CandidateReference::new(original.address(), candidate_commitment(original));
    vec![
        Note::DeclareRecorded {
            declaration: original.clone(),
        },
        Note::DeclareRecorded {
            declaration: forked.clone(),
        },
        Note::ConfirmRecorded {
            candidate: original_reference,
            station: DECLARER,
            cut: original.cut().clone(),
        },
        Note::ConfirmRecorded {
            candidate: forked_reference,
            station: WITNESS,
            cut: forked.cut().clone(),
        },
        Note::AdoptionRecorded {
            candidate: original_reference,
            station: DECLARER,
            counter: 0,
        },
        Note::AdoptionRecorded {
            candidate: forked_reference,
            station: WITNESS,
            counter: 0,
        },
        Note::Depart {
            generation: original.address().generation(),
            departing: EVICTEE,
            by: DECLARER,
            prefix: original.cut().as_vector().get(EVICTEE),
        },
    ]
}

fn assert_abandoned_messages_refuse(receiver: &mut Replica, messages: &[Note]) {
    let abandoned = match &messages[0] {
        Note::DeclareRecorded { declaration } => declaration.address(),
        _ => panic!("the abandoned set starts with its declaration"),
    };
    let epochs_before = receiver.epochs().clone();
    let journal_before = receiver.journal_notes_len();
    let volatile_before = receiver.volatile_len();
    let parked_before = receiver.parked_len();
    let refusal_count_before = receiver.epoch_refusal_count();
    let mut out = Vec::new();

    for (offset, note) in messages.iter().enumerate() {
        receiver.handle(note, &mut out);
        assert_eq!(
            receiver.last_epoch_refusal(),
            Some(&EpochIngressRefusal::AbandonedWindow { epoch: abandoned })
        );
        assert_eq!(
            receiver.epoch_refusal_count(),
            refusal_count_before + offset + 1
        );
    }

    assert_eq!(receiver.epochs(), &epochs_before);
    assert_eq!(receiver.journal_notes_len(), journal_before);
    assert_eq!(receiver.volatile_len(), volatile_before);
    assert_eq!(receiver.parked_len(), parked_before);
    assert_eq!(out, Vec::new());
}

fn observe_declaration_refusal(
    receiver: &mut Replica,
    declaration: &crate::metis::Declaration,
) -> EpochIngressRefusal {
    let epochs_before = receiver.epochs().clone();
    let journal_before = receiver.journal_notes_len();
    let volatile_before = receiver.volatile_len();
    let parked_before = receiver.parked_len();
    let refusal_count_before = receiver.epoch_refusal_count();
    let mut out = Vec::new();

    receiver.handle(
        &Note::DeclareRecorded {
            declaration: declaration.clone(),
        },
        &mut out,
    );
    let refusal = *receiver
        .last_epoch_refusal()
        .expect("the declaration is refused at live ingress");
    assert_eq!(receiver.epochs(), &epochs_before);
    assert_eq!(receiver.journal_notes_len(), journal_before);
    assert_eq!(receiver.volatile_len(), volatile_before);
    assert_eq!(receiver.parked_len(), parked_before);
    assert_eq!(receiver.epoch_refusal_count(), refusal_count_before + 1);
    assert_eq!(out, Vec::new());
    refusal
}

#[test]
fn content_mismatched_reports_refuse_without_state_or_durable_effect() {
    let mut fleet = recorded_fleet_of(&ROSTER, horizon());
    let mut fabric = Fabric::new(0xA11C_E001, &ROSTER, 0);
    insert_one_each(&mut fabric, &mut fleet, &ROSTER);

    let declaration = act(&mut fabric, &mut fleet, 1, |replica, out| {
        let address = replica
            .try_declare(out)
            .expect("the settled fleet licenses a candidate");
        let declaration = out
            .iter()
            .find(|note| matches!(note, Note::DeclareRecorded { .. }))
            .cloned()
            .expect("recorded declaration is emitted");
        (address, declaration)
    });

    let receiver = fleet.get_mut(&VICTIM).expect("victim is seated");
    let mut out = Vec::new();
    receiver.handle(&declaration.1, &mut out);
    let held = receiver.candidate_reference(declaration.0);
    let offered = changed(held);
    let epochs_before = receiver.epochs().clone();
    let journal_before = receiver.journal_notes_len();
    let volatile_before = receiver.volatile_len();
    let parked_before = receiver.parked_len();
    let refusal_count_before = receiver.epoch_refusal_count();
    let cut = receiver
        .epochs()
        .candidates()
        .find(|candidate| candidate.address() == declaration.0)
        .expect("candidate is installed")
        .cut()
        .clone();

    for (offset, note) in [
        Note::ConfirmRecorded {
            candidate: offered,
            station: WITNESS,
            cut,
        },
        Note::AdoptionRecorded {
            candidate: offered,
            station: WITNESS,
            counter: 0,
        },
    ]
    .into_iter()
    .enumerate()
    {
        receiver.handle(&note, &mut out);
        assert_eq!(
            receiver.last_epoch_refusal(),
            Some(&EpochIngressRefusal::Machine(
                EpochRefusal::CandidateContentMismatch {
                    epoch: declaration.0,
                    held: held.content(),
                    offered: offered.content(),
                }
            ))
        );
        assert_eq!(
            receiver.epoch_refusal_count(),
            refusal_count_before + offset + 1
        );
    }

    assert_eq!(receiver.epochs(), &epochs_before);
    assert_eq!(receiver.journal_notes_len(), journal_before);
    assert_eq!(receiver.volatile_len(), volatile_before);
    assert_eq!(receiver.parked_len(), parked_before);
    assert_eq!(receiver.epoch_refusal_count(), refusal_count_before + 2);
}

#[test]
#[allow(clippy::cognitive_complexity)]
#[expect(
    clippy::too_many_lines,
    reason = "the terminal-window falsifier keeps lifecycle order explicit"
)]
fn a_content_fork_is_terminal_for_the_window_and_rebootstrap_is_the_recovery() {
    let mut fleet = recorded_fleet_of(&ROSTER, horizon());
    let mut fabric = Fabric::new(0xA11C_E002, &ROSTER, 0);

    insert_one_each(&mut fabric, &mut fleet, &ROSTER);
    declare(&mut fabric, &mut fleet, 1);
    fabric.drain(&mut fleet);
    assert!(
        fleet.values().all(|replica| replica.generation() == 2),
        "the recovery checkpoint must predate the poisoned window"
    );

    let checkpoint_one = fleet[&1]
        .joiner_checkpoint()
        .expect("station 1 stands at the newest consigned checkpoint");
    let checkpoint_two = fleet[&2]
        .joiner_checkpoint()
        .expect("station 2 stands at the newest consigned checkpoint");
    let checkpoint_three = fleet[&3]
        .joiner_checkpoint()
        .expect("station 3 stands at the newest consigned checkpoint");
    let checkpoint_four = fleet[&4]
        .joiner_checkpoint()
        .expect("station 4 stands at the newest consigned checkpoint");
    let ground = retained_ground(&ROSTER, &ROSTER, lineage_of(&fleet[&1]));
    let recovery_checkpoint = ground
        .proof()
        .entries()
        .last()
        .expect("verified retained ground is nonempty")
        .seal()
        .declaration();

    insert_one_each(&mut fabric, &mut fleet, &ROSTER);
    let untagged_epochs = fleet[&DECLARER].epochs().clone();
    let mut low_epochs = untagged_epochs.clone();
    let mut extra = Vec::new();
    let extra_dot = fleet
        .get_mut(&EVICTEE)
        .expect("the evictee is seated")
        .insert_visible(0, &mut extra);
    let high_bound = extra_dot.counter();
    let low_bound = high_bound
        .checked_sub(1)
        .expect("the selective extra dot follows a nonempty shared prefix");
    assert_ne!(low_bound, 0);
    let extra_note = extra
        .iter()
        .find(|note| {
            matches!(
                note,
                Note::Old { dots, .. } if dots.contains(&extra_dot)
            )
        })
        .cloned()
        .expect("the evictee emits its second old-plane dot");
    let mut private_out = Vec::new();
    fleet
        .get_mut(&DECLARER)
        .expect("the equivocator is seated")
        .handle(&extra_note, &mut private_out);

    low_epochs
        .open_departure(EVICTEE, DECLARER)
        .expect("the low branch opens the recorded departure");
    assert_eq!(
        low_epochs
            .propose_departure(&prefix(EVICTEE, low_bound), &DotSet::new())
            .expect("the low branch owns a gap-free prefix"),
        low_bound
    );
    for station in [VICTIM, WITNESS] {
        low_epochs
            .fold_departure(&Vouched::trust(station, low_bound))
            .expect("each honest survivor vouches the low prefix");
    }
    assert_eq!(
        low_epochs
            .try_seal_departure()
            .expect("the low departure branch is complete")
            .bound(),
        low_bound
    );

    fabric.corrupt(Equivocator::within(1).speaking(
        DECLARER,
        Box::new(ForkedDeparture {
            to: WITNESS,
            prefix: low_bound,
        }),
    ));
    for station in SURVIVORS {
        let bound = act(&mut fabric, &mut fleet, station, |replica, out| {
            replica.open_departure(EVICTEE, out)
        })
        .expect("each survivor owns a gap-free departure prefix");
        assert_eq!(
            bound,
            if station == DECLARER {
                high_bound
            } else {
                low_bound
            }
        );
    }
    fabric.drain(&mut fleet);
    assert_eq!(fleet[&DECLARER].attested(EVICTEE), Some(high_bound));
    assert_eq!(fleet[&VICTIM].attested(EVICTEE), Some(high_bound));
    assert_eq!(fleet[&WITNESS].attested(EVICTEE), Some(low_bound));

    let (out, original, forked, forked_reference, untagged) =
        equivocated_declarations(&mut fleet, low_epochs, untagged_epochs);
    assert_eq!(
        original.eviction().map(RecordedEviction::bound),
        Some(high_bound)
    );
    assert_eq!(
        forked.eviction().map(RecordedEviction::bound),
        Some(low_bound)
    );
    assert!(matches!(
        observe_declaration_refusal(
            fleet.get_mut(&WITNESS).expect("the low branch is seated"),
            &untagged,
        ),
        EpochIngressRefusal::Machine(EpochRefusal::EvictionRequired { held })
            if held.bound() == low_bound
    ));
    assert!(matches!(
        observe_declaration_refusal(
            fleet.get_mut(&VICTIM).expect("the high branch is seated"),
            &forked,
        ),
        EpochIngressRefusal::Machine(EpochRefusal::EvictionMismatch { offered, held })
            if offered.bound() == low_bound && held.bound() == high_bound
    ));
    let recovery_scope = RecoveryScope::new(
        RecoveryConfiguration::new([0xC3; 32]),
        RecoveryOrder::new(NonZeroU64::MIN),
    );
    let wrong_configuration_scope = RecoveryScope::new(
        RecoveryConfiguration::new([0x5A; 32]),
        RecoveryOrder::new(NonZeroU64::MIN),
    );
    let next_recovery_scope = RecoveryScope::new(
        RecoveryConfiguration::new([0xC3; 32]),
        RecoveryOrder::new(NonZeroU64::new(2).expect("recovery order is nonzero")),
    );
    assert!(matches!(
        RecoveryAuthorization::from_equivocation(
            recovery_checkpoint,
            recovery_scope,
            &original,
            &original,
        ),
        Err(RecoveryAuthorizationError::NoContradiction { .. })
    ));
    let recovery = RecoveryAuthorization::from_equivocation(
        recovery_checkpoint,
        recovery_scope,
        &original,
        &forked,
    )
    .expect("the carrier-authenticated declarations facially contradict");
    let wrong_checkpoint_recovery = RecoveryAuthorization::from_equivocation(
        original.address(),
        recovery_scope,
        &original,
        &forked,
    )
    .expect("the declaration pair is still a facial contradiction");
    assert!(matches!(
        Replica::bootstrap_recovered(
            checkpoint_one.clone(),
            &ground,
            horizon(),
            recovery_scope,
            wrong_checkpoint_recovery,
        ),
        Err(super::super::replica::JoinerBootstrapError::RecoveryCheckpointMismatch { .. })
    ));
    let wrong_configuration_recovery = RecoveryAuthorization::from_equivocation(
        recovery_checkpoint,
        wrong_configuration_scope,
        &original,
        &forked,
    )
    .expect("the declaration pair is still a facial contradiction");
    assert!(matches!(
        Replica::bootstrap_recovered(
            checkpoint_one.clone(),
            &ground,
            horizon(),
            recovery_scope,
            wrong_configuration_recovery,
        ),
        Err(super::super::replica::JoinerBootstrapError::RecoveryScopeMismatch { .. })
    ));
    let abandoned = abandoned_messages(&original, &forked, forked_reference);
    fabric.corrupt(Equivocator::within(1).speaking(
        DECLARER,
        Box::new(ForkedCandidate {
            to: WITNESS,
            declaration: forked.clone(),
            candidate: forked_reference,
        }),
    ));
    fabric.post(DECLARER, out);
    fabric.drain(&mut fleet);

    let original_reference =
        CandidateReference::new(original.address(), candidate_commitment(&original));
    assert_eq!(
        fleet[&WITNESS].candidate_reference(original.address()),
        forked_reference
    );
    for station in [DECLARER, VICTIM] {
        assert_eq!(
            fleet[&station].candidate_reference(original.address()),
            original_reference
        );
    }
    for station in SURVIVORS {
        let replica = &fleet[&station];
        assert_eq!(
            replica.generation(),
            2,
            "station {station} crossed the content-forked window"
        );
        assert_eq!(
            replica.epochs().candidates().count(),
            1,
            "station {station} did not retain the terminal window"
        );
        assert_eq!(
            replica.epochs().sealed().count(),
            1,
            "station {station} sealed the poisoned window"
        );
        assert!(
            !replica.adopted(),
            "station {station} adopted one content of the fork"
        );
    }
    let victim = fleet.get_mut(&VICTIM).expect("victim is seated");
    let refusal_count = victim.epoch_refusal_count();
    let mut out = Vec::new();
    victim.handle(
        &Note::ConfirmRecorded {
            candidate: forked_reference,
            station: WITNESS,
            cut: forked.cut().clone(),
        },
        &mut out,
    );
    assert_eq!(victim.epoch_refusal_count(), refusal_count + 1);
    assert!(matches!(
        victim.last_epoch_refusal(),
        Some(EpochIngressRefusal::Machine(
            EpochRefusal::CandidateContentMismatch { .. }
        ))
    ));
    assert_eq!(out, Vec::new());

    crash(&mut fleet, horizon(), VICTIM);
    assert_eq!(fleet[&VICTIM].epoch_refusal_count(), 0);
    assert_eq!(fleet[&VICTIM].last_epoch_refusal(), None);
    resync(&mut fabric, &fleet, VICTIM);
    fabric.drain(&mut fleet);
    assert_eq!(fleet[&VICTIM].generation(), 2);
    assert_eq!(fleet[&VICTIM].epochs().candidates().count(), 1);
    assert!(SURVIVORS.iter().all(|station| !fleet[station].adopted()));
    assert!(matches!(
        fleet[&VICTIM].last_epoch_refusal(),
        Some(EpochIngressRefusal::Machine(
            EpochRefusal::CandidateContentMismatch { .. }
        ))
    ));

    let mut recovered = BTreeMap::new();
    let _ = recovered.insert(
        1,
        Replica::bootstrap_recovered(checkpoint_one, &ground, horizon(), recovery_scope, recovery)
            .expect("corrected ground restores station 1"),
    );
    let _ = recovered.insert(
        2,
        Replica::bootstrap_recovered(checkpoint_two, &ground, horizon(), recovery_scope, recovery)
            .expect("corrected ground restores station 2"),
    );
    let _ = recovered.insert(
        3,
        Replica::bootstrap_recovered(
            checkpoint_three,
            &ground,
            horizon(),
            recovery_scope,
            recovery,
        )
        .expect("corrected ground restores station 3"),
    );
    let _ = recovered.insert(
        4,
        Replica::bootstrap_recovered(
            checkpoint_four,
            &ground,
            horizon(),
            recovery_scope,
            recovery,
        )
        .expect("corrected ground restores station 4"),
    );
    assert!(recovered.values().all(|replica| {
        replica.epochs().profile() == EpochProfile::Recorded && replica.epochs().family().eq(ROSTER)
    }));
    let carried_recovery = recovered[&DECLARER]
        .joiner_checkpoint()
        .expect("pre-successor recovery authority is durable");
    assert!(matches!(
        Replica::bootstrap_recovered(
            carried_recovery.clone(),
            &ground,
            horizon(),
            wrong_configuration_scope,
            wrong_configuration_recovery,
        ),
        Err(super::super::replica::JoinerBootstrapError::RecoveryConfigurationConflict { .. })
    ));
    let next_recovery = RecoveryAuthorization::from_equivocation(
        recovery_checkpoint,
        next_recovery_scope,
        &original,
        &forked,
    )
    .expect("the later order still binds the same conviction");
    assert!(matches!(
        Replica::bootstrap_recovered(
            carried_recovery,
            &ground,
            horizon(),
            next_recovery_scope,
            next_recovery,
        ),
        Err(super::super::replica::JoinerBootstrapError::RecoveryOrderConflict { .. })
    ));
    assert_abandoned_messages_refuse(
        recovered.get_mut(&VICTIM).expect("victim is restored"),
        &abandoned,
    );
    crash(&mut recovered, horizon(), VICTIM);
    assert_eq!(recovered[&VICTIM].last_epoch_refusal(), None);
    assert_abandoned_messages_refuse(
        recovered.get_mut(&VICTIM).expect("victim is rehydrated"),
        &abandoned,
    );
    let mut corrected = Fabric::new(0xA11C_E003, &ROSTER, 0);
    insert_one_each(&mut corrected, &mut recovered, &ROSTER);
    let _ = act(&mut corrected, &mut recovered, DECLARER, |replica, out| {
        replica.insert_visible(0, out)
    });
    corrected.drain(&mut recovered);
    for note in &abandoned {
        let source = match note {
            Note::DeclareRecorded { .. } => DECLARER,
            Note::ConfirmRecorded { station, .. } | Note::AdoptionRecorded { station, .. } => {
                *station
            }
            Note::Depart { by, .. } => *by,
            _ => unreachable!("the abandoned set contains recorded lifecycle traffic"),
        };
        corrected.post(source, vec![note.clone()]);
    }
    declare(&mut corrected, &mut recovered, 1);
    corrected.drain(&mut recovered);
    assert!(
        recovered.values().all(|replica| replica.generation() == 3),
        "external rebootstrap under the corrected family must cross a fresh window"
    );
    assert!(recovered.values().all(|replica| {
        replica
            .epochs()
            .newest_sealed()
            .is_some_and(|sealed| !sealed.contains(original.address()))
    }));

    crash(&mut recovered, horizon(), VICTIM);
    assert_eq!(recovered[&VICTIM].last_epoch_refusal(), None);
    resync(&mut corrected, &recovered, VICTIM);
    corrected.drain(&mut recovered);
    assert_abandoned_messages_refuse(
        recovered.get_mut(&VICTIM).expect("victim is restored"),
        &abandoned,
    );
}
