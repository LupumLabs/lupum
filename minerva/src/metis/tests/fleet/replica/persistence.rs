//! Construction, durable checkpoints, rehydration, and repair reads.

extern crate alloc;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use core::num::NonZeroUsize;

use crate::kairos::{Clock, TickCounter};
use crate::metis::{
    Cut, DotSet, EpochIdeal, EpochProfile, Epochs, Retirement, Stability, VerifiedRetainedGround,
};

use super::super::Note;
use super::{
    CandidateAuthorityCheckpoint, EpochIngressRefusal, JoinerBootstrapError, JoinerCheckpoint,
    Journal, Moves, RecoveryAuthorization, RecoveryScope, Replica, Text, candidate_commitment,
    departure_proposal, observe_pair_ranks,
};

fn validate_recovery_history(
    checkpoint: &JoinerCheckpoint,
    horizon: NonZeroUsize,
) -> Result<Option<super::RecoveryOrder>, JoinerBootstrapError> {
    if !checkpoint.recovery_history.is_empty() && checkpoint.profile != EpochProfile::Recorded {
        return Err(JoinerBootstrapError::RecoveryHistoryProfileMismatch {
            checkpoint: checkpoint.profile,
        });
    }
    let depth = u64::try_from(horizon.get()).unwrap_or(u64::MAX);
    let oldest = checkpoint.generation.saturating_sub(depth);
    let mut previous = None;
    for (&generation, authorization) in &checkpoint.recovery_history {
        let abandoned = authorization.abandoned().generation();
        if generation != abandoned {
            return Err(JoinerBootstrapError::RecoveryHistoryKeyMismatch {
                key: generation,
                abandoned,
            });
        }
        if generation >= checkpoint.generation {
            return Err(JoinerBootstrapError::RecoveryHistoryGenerationMismatch {
                abandoned: generation,
                checkpoint: checkpoint.generation,
            });
        }
        if generation < oldest {
            return Err(JoinerBootstrapError::RecoveryHistoryBeyondHorizon {
                abandoned: generation,
                oldest,
            });
        }
        let next = authorization.scope.order;
        if let Some(previous) = previous
            && previous >= next
        {
            return Err(JoinerBootstrapError::RecoveryHistoryOrderMismatch { previous, next });
        }
        previous = Some(next);
    }
    Ok(previous)
}

impl Replica {
    pub fn new(id: u32, roster: &[u32], horizon: NonZeroUsize) -> Self {
        Self::with_profile(id, roster, horizon, EpochProfile::CrashOnly)
    }

    /// Builds a fleet member whose epoch lifecycle is permanently recorded.
    pub fn new_recorded(id: u32, roster: &[u32], horizon: NonZeroUsize) -> Self {
        Self::with_profile(id, roster, horizon, EpochProfile::Recorded)
    }

    fn with_profile(id: u32, roster: &[u32], horizon: NonZeroUsize, profile: EpochProfile) -> Self {
        let clock = Clock::with_default_config(TickCounter::new(), id).unwrap();
        let clock_mark = clock.now(0u16);
        let epochs = match profile {
            EpochProfile::CrashOnly => Epochs::new(roster.iter().copied(), horizon),
            EpochProfile::Recorded => Epochs::recorded(roster.iter().copied(), horizon),
        };
        Self {
            id,
            roster: roster.to_vec(),
            clock,
            epochs: epochs.clone(),
            basis: super::EpochBasis::founding(),
            candidate_authority: BTreeMap::new(),
            recovery: None,
            recovery_history: BTreeMap::new(),
            generation: 1,
            stability: Stability::new(roster.iter().copied()),
            counter: 0,
            text: Text::new(),
            moves: Moves::new(),
            base_text: Text::new(),
            base_moves: Moves::new(),
            log: Vec::new(),
            have: DotSet::new(),
            recorded: DotSet::new(),
            reported: None,
            retirement: Retirement::new(roster.iter().copied()),
            acked: DotSet::new(),
            confirmed: BTreeSet::new(),
            declaration_dots: Vec::new(),
            gate: EpochIdeal::default(),
            gated: DotSet::new(),
            transition: None,
            parked: Vec::new(),
            epoch_refusal_count: 0,
            last_epoch_refusal: None,
            seals: Vec::new(),
            journal: Journal {
                generation: 1,
                base_text: Text::new(),
                base_moves: Moves::new(),
                epochs,
                candidate_authority: CandidateAuthorityCheckpoint::empty(),
                recovery: None,
                recovery_history: BTreeMap::new(),
                counter: 0,
                clock: clock_mark,
                seals: Vec::new(),
                departed: BTreeSet::new(),
                attested: Vec::new(),
                notes: Vec::new(),
            },
            volatile: Vec::new(),
            halt_on_refusal: false,
            halted: None,
            certified: Vec::new(),
            departed: BTreeSet::new(),
            departures: BTreeMap::new(),
            attested: Vec::new(),
            resurgences: Vec::new(),
        }
    }

    /// Exports the local data checkpoint when the replica stands exactly
    /// at a seal, before any current-generation data or window state can
    /// make the checkpoint incomplete.
    pub(in crate::metis::tests::fleet) fn joiner_checkpoint(&self) -> Option<JoinerCheckpoint> {
        self.joiner_checkpoint_for(self.id)
    }

    /// [`Replica::joiner_checkpoint`] re-stamped for `station`: the same
    /// sealed data checkpoint, exported for a member other than this one
    /// --- an admitted joiner above all, a station that never held a
    /// checkpoint of its own (PRD 0028's fleet carriage).
    ///
    /// The re-stamp changes exactly two fields. The station names the
    /// intended holder, which [`Replica::bootstrap`] checks against the
    /// lineage-derived roster. The allocator basis becomes *that
    /// station's* high water in the checkpointed plane --- zero for a
    /// fresh joiner, whose pre-admission coordinate is bottom by the
    /// lineage rule --- because handing the joiner the exporter's counter
    /// would open its dot sequence at a gap the floor could never close.
    /// Everything else (the base pair, the clock watermark, the seal
    /// agreement record) is generation state, identical at every honest
    /// member by construction, so the exporter's copy is the joiner's.
    ///
    /// Two membership refusals guard the door beside the at-seal guard.
    /// The target must not be attested or abandoned here: a permanent roster
    /// never removes a seat, so that membership read alone would happily
    /// re-stamp for an evicted identity. And the live attestation state
    /// must still be the journal's seal-time state: an attestation lands
    /// mid-generation without disturbing any at-seal field, so a
    /// checkpoint exported past one would omit the departure and a
    /// bootstrap from it would restore the evicted member as active while
    /// every peer fences it. The refusal is conservative and cheap: the
    /// next seal re-journals the attestations and export resumes.
    pub(in crate::metis::tests::fleet) fn joiner_checkpoint_for(
        &self,
        station: u32,
    ) -> Option<JoinerCheckpoint> {
        let member = self.epochs.family().any(|seat| seat == station)
            && self.attested(station).is_none()
            && !self.departed.contains(&station);
        let attestations_at_seal = self
            .attested
            .iter()
            .map(crate::metis::Departed::station)
            .eq(self.journal.attested.iter().copied());
        let at_seal = !self.journal.seals.is_empty()
            && self.transition.is_none()
            && self.generation == self.journal.generation
            && self.epochs == self.journal.epochs
            && self.text == self.journal.base_text
            && self.moves == self.journal.base_moves
            && self.counter == self.journal.counter
            && self.seals == self.journal.seals;
        (member && attestations_at_seal && at_seal).then(|| JoinerCheckpoint {
            station,
            generation: self.journal.generation,
            base_text: self.journal.base_text.clone(),
            base_moves: self.journal.base_moves.clone(),
            counter: if station == self.id {
                self.journal.counter
            } else {
                self.journal
                    .base_text
                    .context()
                    .merge(self.journal.base_moves.context())
                    .high_water_of(station)
            },
            clock: self.journal.clock,
            seals: self.journal.seals.clone(),
            attested: self.journal.attested.clone(),
            profile: self.epochs.profile(),
            candidate_authority: self.journal.candidate_authority.clone(),
            recovery: self.journal.recovery,
            recovery_history: self.journal.recovery_history.clone(),
        })
    }

    /// Builds a fresh replica from the two bootstrap authorities: sealed
    /// local data and verified retained membership ground.
    ///
    /// `ground` binds the oldest retained generation's roster and active
    /// family to its exact proof. The proof's admissions widen both forward,
    /// and the replica's membership is derived from the walked lineage rather
    /// than configured (PRD 0028 R4's inversion at the harness door). The
    /// checkpoint's station is checked against the active family, which
    /// admits a joiner through its proof while refusing a permanent seat that
    /// left before the retained horizon.
    pub(in crate::metis::tests::fleet) fn bootstrap(
        checkpoint: JoinerCheckpoint,
        ground: &VerifiedRetainedGround,
        horizon: NonZeroUsize,
    ) -> Result<Self, JoinerBootstrapError> {
        let epochs = match checkpoint.profile {
            EpochProfile::CrashOnly => Epochs::bootstrap(ground, horizon)?,
            EpochProfile::Recorded => Epochs::bootstrap_recorded(ground, horizon)?,
        };
        let roster: Vec<u32> = epochs.roster().collect();
        let family: Vec<u32> = epochs.family().collect();
        if !family.contains(&checkpoint.station) {
            return Err(JoinerBootstrapError::StationOutsideFamily {
                station: checkpoint.station,
            });
        }
        let lineage_generation = epochs.snapshot().generation();
        if checkpoint.generation != lineage_generation {
            return Err(JoinerBootstrapError::GenerationMismatch {
                checkpoint: checkpoint.generation,
                lineage: lineage_generation,
            });
        }
        if checkpoint.profile == EpochProfile::Recorded {
            checkpoint.candidate_authority.validate(&epochs)?;
        }
        let latest_recovery_order = validate_recovery_history(&checkpoint, horizon)?;
        if let Some(authorization) = checkpoint.recovery {
            if checkpoint.profile != EpochProfile::Recorded {
                return Err(JoinerBootstrapError::RecoveryProfileMismatch {
                    checkpoint: checkpoint.profile,
                });
            }
            let abandoned_generation = authorization.abandoned().generation();
            if checkpoint.generation != abandoned_generation {
                return Err(JoinerBootstrapError::RecoveryGenerationMismatch {
                    checkpoint: checkpoint.generation,
                    abandoned: abandoned_generation,
                });
            }
            let ground_checkpoint = ground
                .proof()
                .entries()
                .last()
                .expect("verified retained ground is nonempty")
                .seal()
                .declaration();
            if authorization.checkpoint() != ground_checkpoint {
                return Err(JoinerBootstrapError::RecoveryCheckpointMismatch {
                    authorized: authorization.checkpoint(),
                    ground: ground_checkpoint,
                });
            }
            if let Some(previous) = latest_recovery_order
                && previous >= authorization.scope.order
            {
                return Err(JoinerBootstrapError::RecoveryHistoryOrderMismatch {
                    previous,
                    next: authorization.scope.order,
                });
            }
        }

        let mut replica =
            Self::with_profile(checkpoint.station, &roster, horizon, checkpoint.profile);
        replica.clock.observe(checkpoint.clock);
        replica.epochs = epochs;
        replica.candidate_authority = checkpoint.candidate_authority.entries.clone();
        replica.recovery = checkpoint.recovery;
        replica.recovery_history = checkpoint.recovery_history.clone();
        replica.stability = Stability::new(roster.iter().copied());
        replica.retirement = Retirement::new(family.iter().copied());
        replica.generation = checkpoint.generation;
        replica.counter = checkpoint.counter;
        replica.text = checkpoint.base_text.clone();
        replica.moves = checkpoint.base_moves.clone();
        replica.base_text = checkpoint.base_text.clone();
        replica.base_moves = checkpoint.base_moves.clone();
        replica.have = checkpoint
            .base_text
            .context()
            .merge(checkpoint.base_moves.context());
        replica.recorded = replica.have.clone();
        replica.seals = checkpoint.seals.clone();
        // The certifiable grade a joiner arrives holding. It consigned
        // none of these records itself: they came as *verified peer
        // claims*, checked against an authenticated checkpoint certificate
        // one layer up, which is a stronger warrant than local acceptance
        // and one Minerva cannot re-derive. That is the first of exactly
        // two honest callers of `Consigned::vouch`.
        replica.vouch_restored_authority();
        replica.journal = Journal {
            generation: checkpoint.generation,
            base_text: checkpoint.base_text,
            base_moves: checkpoint.base_moves,
            epochs: replica.epochs.clone(),
            candidate_authority: checkpoint.candidate_authority,
            recovery: checkpoint.recovery,
            recovery_history: checkpoint.recovery_history,
            counter: checkpoint.counter,
            clock: checkpoint.clock,
            seals: checkpoint.seals,
            departed: BTreeSet::new(),
            attested: checkpoint.attested.clone(),
            notes: Vec::new(),
        };
        // The attested departures ride the checkpoint: agreed protocol
        // objects the seat's world carries, without which the joiner
        // holds a meet the evicted member pins forever and window rounds
        // no substitution covers. The bounds re-derive from the restored
        // base's own compacted prefixes, like every restore. Bare
        // abandonments deliberately do not ride: each operator reads its
        // own (R-84).
        replica.restore_departures(&BTreeSet::new(), &checkpoint.attested);
        observe_pair_ranks(&replica.clock, &replica.text, &replica.moves);
        Ok(replica)
    }

    /// Re-bootstraps from a consigned checkpoint under carrier-authorized
    /// abandonment of one content-equivocated current window.
    pub(in crate::metis::tests::fleet) fn bootstrap_recovered(
        mut checkpoint: JoinerCheckpoint,
        ground: &VerifiedRetainedGround,
        horizon: NonZeroUsize,
        expected: RecoveryScope,
        authorization: RecoveryAuthorization,
    ) -> Result<Self, JoinerBootstrapError> {
        if authorization.scope() != expected {
            return Err(JoinerBootstrapError::RecoveryScopeMismatch {
                expected,
                offered: authorization.scope(),
            });
        }
        if let Some(held) = checkpoint.recovery {
            if held.checkpoint != authorization.checkpoint {
                return Err(JoinerBootstrapError::RecoveryCheckpointConflict {
                    held: held.checkpoint,
                    offered: authorization.checkpoint,
                });
            }
            if held.conviction != authorization.conviction {
                return Err(JoinerBootstrapError::RecoveryConvictionConflict {
                    epoch: authorization.abandoned(),
                });
            }
            if held.scope.configuration != authorization.scope.configuration {
                return Err(JoinerBootstrapError::RecoveryConfigurationConflict {
                    held: held.scope.configuration,
                    offered: authorization.scope.configuration,
                });
            }
            if held.scope.order != authorization.scope.order {
                return Err(JoinerBootstrapError::RecoveryOrderConflict {
                    held: held.scope.order,
                    offered: authorization.scope.order,
                });
            }
        }
        checkpoint.recovery = Some(authorization);
        Self::bootstrap(checkpoint, ground, horizon)
    }

    /// The modeled durable store as it stands right now: what a crash at
    /// this instant would leave on disk.
    pub const fn journal(&self) -> &Journal {
        &self.journal
    }

    /// The current generation's log length: one entry per unique data
    /// note under the bounded-record rule, however much redelivery and
    /// repair traffic flowed.
    pub fn log_len(&self) -> usize {
        self.log.len()
    }

    /// How many data notes (old or native deltas) the journal holds: the
    /// bounded-record read, exactly one per unique event.
    pub fn journal_data_notes(&self) -> usize {
        self.journal
            .notes
            .iter()
            .filter(|note| matches!(note, Note::Old { .. } | Note::Native { .. }))
            .count()
    }

    /// The journal's total fenced-note count: under effect-based fencing
    /// this grows only with genuine state change, so a no-effect repair
    /// round leaves it exactly where it was.
    pub fn journal_notes_len(&self) -> usize {
        self.journal.notes.len()
    }

    /// The parked set's size: bounded by *distinct* out-of-reach notes
    /// under the park-once rule, however often a repair round re-states
    /// them.
    pub fn parked_len(&self) -> usize {
        self.parked.len()
    }

    /// Number of typed fail-closed verdicts observed at epoch-message ingress.
    pub const fn epoch_refusal_count(&self) -> usize {
        self.epoch_refusal_count
    }

    /// Most recent typed fail-closed verdict at epoch-message ingress.
    pub const fn last_epoch_refusal(&self) -> Option<&EpochIngressRefusal> {
        self.last_epoch_refusal.as_ref()
    }

    /// The volatile buffer's size: what a crash right now would lose.
    /// Effect-based fencing keeps it bounded by genuine new information.
    pub fn volatile_len(&self) -> usize {
        self.volatile.len()
    }

    /// Received-but-unfenced data notes: the sharp settled-state read.
    /// A drained fleet fences every data note (the last novel delta
    /// raises the floor, the floor change emits a report, and the
    /// emission fences), so only protocol tails may sit volatile, the
    /// bounded loss the repair lane re-states.
    pub fn volatile_data_notes(&self) -> usize {
        self.volatile
            .iter()
            .filter(|note| matches!(note, Note::Old { .. } | Note::Native { .. }))
            .count()
    }

    /// Rebuilds a replica from its journal alone: the rehydration
    /// recipe's mechanical half, and deliberately nothing but a replay.
    ///
    /// The checkpoint seeds the generation, the base pair, the epoch
    /// lineage, and the allocator basis; every fenced note then replays
    /// through the ordinary inbound door with the outbox discarded, so
    /// recovery is re-derivation by the very code paths delivery uses,
    /// never a second semantics. The pairs, the have-set, the log, the
    /// stability and retirement trackers, the parked set, the window
    /// state, and the [`Adopted`](crate::metis::Adopted) witness itself
    /// (re-earned by the profile-specific adoption door re-running over the
    /// rebuilt record, exactly because it is unforgeable and was never persisted) all fall out of
    /// the replay. Afterwards the allocators and the clock re-derive
    /// their high waters from the rebuilt planes; under the mint duty the
    /// journal covers every dot this replica ever emitted, so the
    /// re-derived allocator can never re-mint one.
    ///
    /// What a crash loses is the volatile buffer: receipts since the last
    /// fence. Losing them silences this replica (floors sit lower, rounds
    /// stall) but never un-says it, and the repair lane (`resync`)
    /// restores liveness by re-serving logs and re-stating the idempotent
    /// round positions.
    pub fn rehydrate(id: u32, roster: &[u32], horizon: NonZeroUsize, journal: &Journal) -> Self {
        Self::rehydrate_inner(id, roster, horizon, journal, false)
    }

    /// [`Replica::rehydrate`] with the observable halt armed *before* the
    /// journal replays.
    ///
    /// The `byzantine` exposure module is the only caller. Arming after
    /// `rehydrate` returns is too late to observe a durable wedge: the
    /// replay itself re-derives the seal that refuses, so the strict panic
    /// fires inside the constructor and the harness never gets to look.
    pub fn rehydrate_tolerating_refusals(
        id: u32,
        roster: &[u32],
        horizon: NonZeroUsize,
        journal: &Journal,
    ) -> Self {
        Self::rehydrate_inner(id, roster, horizon, journal, true)
    }

    fn rehydrate_inner(
        id: u32,
        roster: &[u32],
        horizon: NonZeroUsize,
        journal: &Journal,
        halt_on_refusal: bool,
    ) -> Self {
        let profile = journal.epochs.profile();
        let snapshot = journal.epochs.snapshot();
        let epochs = match profile {
            EpochProfile::CrashOnly => {
                Epochs::rehydrate_crash_only(&snapshot, roster.iter().copied(), horizon)
            }
            EpochProfile::Recorded => Epochs::rehydrate_recorded(
                &snapshot,
                roster.iter().copied(),
                horizon,
                candidate_commitment,
            ),
        }
        .expect("the journal checkpoint matches its durable fleet configuration");
        if profile == EpochProfile::Recorded {
            journal
                .candidate_authority
                .validate(&epochs)
                .expect("the recorded journal binds every retained candidate identity exactly");
        }

        let mut replica = Self::with_profile(id, roster, horizon, profile);
        replica.halt_on_refusal = halt_on_refusal;
        replica.generation = journal.generation;
        replica.epochs = epochs;
        replica.candidate_authority = journal.candidate_authority.entries.clone();
        replica.recovery = journal.recovery;
        replica.recovery_history = journal.recovery_history.clone();
        // The restored record supplies both membership roles (PRD 0028 R4):
        // permanent seats may outlive contact eligibility, while an admission
        // widens both. Same-station restore trusts its own durable state (the
        // profile-specific rehydration posture), so these are reads, not checks.
        replica.roster = replica.epochs.roster().collect();
        replica.stability = Stability::new(replica.epochs.roster());
        replica.retirement = Retirement::new(replica.epochs.family());
        replica.base_text = journal.base_text.clone();
        replica.base_moves = journal.base_moves.clone();
        replica.text = journal.base_text.clone();
        replica.moves = journal.base_moves.clone();
        replica.have = journal
            .base_text
            .context()
            .merge(journal.base_moves.context());
        replica.recorded = replica.have.clone();
        replica.counter = journal.counter;
        replica.seals = journal.seals.clone();
        // The second honest caller: the checkpoint this lineage came out
        // of was written *at a seal*, which the seal path reaches only
        // past the consignment door, so a restored lineage is a lineage
        // whose consignments were accepted before the crash. The caller
        // vouches for its own storage, exactly the posture
        // the profile-specific restore door already takes. Records sealed *after* the
        // checkpoint are re-derived by the replay below and must earn the
        // grade again at the door: that is why a wedge survives a restart.
        replica.vouch_restored_authority();
        replica.journal = Journal {
            generation: journal.generation,
            base_text: journal.base_text.clone(),
            base_moves: journal.base_moves.clone(),
            epochs: replica.epochs.clone(),
            candidate_authority: journal.candidate_authority.clone(),
            recovery: journal.recovery,
            recovery_history: journal.recovery_history.clone(),
            counter: journal.counter,
            clock: journal.clock,
            seals: journal.seals.clone(),
            departed: journal.departed.clone(),
            attested: journal.attested.clone(),
            notes: Vec::new(),
        };
        // The departures the checkpoint fenced. The bare half is the caller
        // configuration R-84 records as a re-declaration duty; the attested
        // half is a promise peers have sealed over, so it is restored here
        // rather than waited for --- at the restored base's compacted
        // prefix, which is where the seal that wrote this checkpoint left
        // every attestation.
        replica.restore_departures(&journal.departed, &journal.attested);
        // The clock re-derives its high water before anything can mint:
        // the checkpoint watermark dominates every stamp spoken before
        // the checkpoint (including the sealed window's, whose ranks the
        // re-foundation re-based away), and the journaled notes carry
        // every post-checkpoint stamp that lives in no plane (a native
        // delete's stamp, a declaration's rank).
        replica.clock.observe(journal.clock);
        for note in &journal.notes {
            match note {
                Note::Native { stamp, .. } => replica.clock.observe(*stamp),
                Note::Declare { declaration } | Note::DeclareRecorded { declaration } => {
                    replica.clock.observe(declaration.rank());
                }
                _ => {}
            }
        }
        let mut discard = Vec::new();
        for note in &journal.notes {
            replica.replay(note, &mut discard);
            discard.clear();
        }
        // The replay's own tail fence: the journal ends where it began.
        replica.fence();
        // The allocators re-derive past everything the journal shows
        // emitted (own dots are delivered locally at mint, so the rebuilt
        // planes carry them all).
        replica.counter = replica.counter.max(replica.have.high_water_of(id));
        if let Some(transition) = replica.transition.as_mut() {
            let own_native = transition
                .native_log
                .iter()
                .flat_map(|(dots, _, _)| dots.iter().copied())
                .filter(|dot| dot.station() == id)
                .map(crate::metis::Dot::counter)
                .max();
            if let Some(highest) = own_native {
                transition.native_counter = transition.native_counter.max(highest);
            }
        }
        // The rebuilt planes' ranks complete the clock re-derivation
        // (beside the checkpoint watermark and note stamps above), so no
        // post-restart stamp undercuts one this replica already spoke.
        observe_pair_ranks(&replica.clock, &replica.text, &replica.moves);
        if let Some(transition) = &replica.transition {
            observe_pair_ranks(
                &replica.clock,
                &transition.native_text,
                &transition.native_moves,
            );
        }
        for declaration in replica.epochs.candidates() {
            replica.clock.observe(declaration.rank());
        }
        replica
    }

    /// Re-states this replica's current round positions for a peer that
    /// restarted: the repair lane's protocol half. Everything here is
    /// idempotent by the protocol's own folds (reports and confirmations
    /// join, acknowledgements gather under the cut gate, declarations and
    /// adoption reports absorb as duplicates), so re-stating is always
    /// lawful, whether or not the receiver lost anything.
    ///
    /// A sealed window's adoption round is reconstructed from the
    /// lineage: the sealed join's per-member entry *is* that member's
    /// adoption report (the join of own-station cuts is one vector with
    /// each member's own counter), so a peer that sealed and cleared its
    /// window can still re-state the round a restarted laggard needs to
    /// finish. The restarted member necessarily adopted before the fleet
    /// could seal, so under the round duty its journal already holds the
    /// declaration and the confirmation round; what no live traffic will
    /// repeat are the adoption reports *and the generation's floor
    /// standing*, and both are reconstructed here from the sealed record.
    /// The floor half is the S289 schedule tape's wedge: a member whose
    /// crash regresses its tracker after the fleet seals can re-earn
    /// adoption from its journal yet never pass its own seal gate (the
    /// roster-meet watermark), because its peers' live reports speak a
    /// later generation and lawfully park. The sealed join doubles as the
    /// cure: the seal fired only after the roster meet covered it, so
    /// "member `m`'s floor covered the join" is a *proven under-claim*
    /// for every member (the S286 relay under-claim license, the
    /// transport of claims), and re-stating it as each member's own claim
    /// raises the laggard's stale rows exactly to the seal gate.
    pub fn restate(&self, out: &mut Vec<Note>) {
        out.push(Note::Report {
            generation: self.generation,
            station: self.id,
            cut: Cut::floor_of(&self.have),
        });
        out.push(Note::Retire {
            generation: self.generation,
            station: self.id,
            applied: self.acked.clone(),
            at: Cut::floor_of(&self.have),
        });
        for declaration in self.epochs.candidates() {
            match self.epochs.profile() {
                EpochProfile::CrashOnly => out.push(Note::Declare {
                    declaration: declaration.clone(),
                }),
                EpochProfile::Recorded => out.push(Note::DeclareRecorded {
                    declaration: declaration.clone(),
                }),
            }
        }
        let floor = self.have.floor();
        for &address in &self.confirmed {
            let dot = address.declaration();
            if floor.get(dot.station()) >= dot.counter() {
                match self.epochs.profile() {
                    EpochProfile::CrashOnly => out.push(Note::Confirm {
                        generation: self.generation,
                        epoch: address,
                        station: self.id,
                        cut: Cut::floor_of(&self.have),
                    }),
                    EpochProfile::Recorded => out.push(Note::ConfirmRecorded {
                        candidate: self.candidate_reference(address),
                        station: self.id,
                        cut: Cut::floor_of(&self.have),
                    }),
                }
            }
        }
        if let Some(transition) = &self.transition {
            let address = transition.adopted.address();
            match self.epochs.profile() {
                EpochProfile::CrashOnly => out.push(Note::Adoption {
                    generation: self.generation,
                    epoch: address,
                    station: self.id,
                    counter: self.counter,
                }),
                EpochProfile::Recorded => out.push(Note::AdoptionRecorded {
                    candidate: self.candidate_reference(address),
                    station: self.id,
                    counter: self.counter,
                }),
            }
        }
        // An open arrival round's own endorsement, re-stated: a peer that
        // crashed between receiving this word and fencing it holds an
        // incomplete round no live traffic will ever complete (an
        // endorsement is spoken once), so the repair lane re-serves it.
        // Idempotent like every restatement here: the fold latches, a
        // repeat absorbs, and a receiver past the base drops it as void.
        if let Some(round) = self.epochs.arrival() {
            out.push(Note::Endorse {
                by: self.id,
                admission: round.admission().clone(),
                commitment: round.commitment(),
            });
        }
        self.restate_departure(out);
        for sealed in self.epochs.sealed() {
            let address = sealed.declaration();
            // Walk the active family, not the join's entries: the sealed join
            // is sparse, so a member that adopted at counter zero
            // (no mints of its own that generation) has no entry, yet its
            // adoption report is exactly as load-bearing for a laggard's
            // round completeness as anyone's (the review-caught gap,
            // pinned by the zero-counter restatement exhibit).
            for station in self.epochs.family() {
                match self.epochs.profile() {
                    EpochProfile::CrashOnly => out.push(Note::Adoption {
                        generation: address.generation(),
                        epoch: address,
                        station,
                        counter: sealed.sealed_join().get(station),
                    }),
                    EpochProfile::Recorded => out.push(Note::AdoptionRecorded {
                        candidate: self.candidate_reference(address),
                        station,
                        counter: sealed.sealed_join().get(station),
                    }),
                }
            }
            // The generation's floor standing, re-stated as every
            // member's proven under-claim (the doc paragraph above; the
            // S286 license): same-generation rows fold at the laggard,
            // and every advanced receiver drops the stale generation.
            for station in self.epochs.family() {
                out.push(Note::Report {
                    generation: address.generation(),
                    station,
                    cut: Cut::from_witnessed(sealed.sealed_join().clone()),
                });
            }
        }
    }

    fn restate_departure(&self, out: &mut Vec<Note>) {
        let Some(round) = self.epochs.departure() else {
            return;
        };
        let Some(prefix) = departure_proposal(round, self.id) else {
            return;
        };
        out.push(Note::Depart {
            generation: self.generation,
            departing: round.station(),
            by: self.id,
            prefix,
        });
    }

    /// Re-serves every logged delta of the planes this replica holds: the
    /// repair lane's data half, the anti-entropy duty the recipe assigns
    /// to the consumer's transport. The lane is a pure read: old-plane
    /// deltas re-carry their generation, native deltas re-carry the
    /// adopted address under their *original* stamps, and nothing is
    /// minted, because a freshly minted repair stamp would be
    /// spoken-but-unfenced, the exact class the recipe forbids (a crash
    /// right after would re-derive the clock below it and the next mint
    /// could re-speak it). An entry learned as a sealed peer's
    /// next-generation old traffic never carried a stamp and re-serves
    /// in that same stampless shape.
    pub fn reserve_logs(&self, out: &mut Vec<Note>) {
        for (dots, delta) in &self.log {
            out.push(Note::Old {
                generation: self.generation,
                dots: dots.clone(),
                delta: delta.clone(),
            });
        }
        if let Some(transition) = &self.transition {
            for (dots, delta, stamp) in &transition.native_log {
                match stamp {
                    Some(stamp) => out.push(Note::Native {
                        epoch: transition.adopted.address(),
                        stamp: *stamp,
                        dots: dots.clone(),
                        delta: delta.clone(),
                    }),
                    None => out.push(Note::Old {
                        generation: self.generation + 1,
                        dots: dots.clone(),
                        delta: delta.clone(),
                    }),
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{CandidateAuthority, CandidateContentMismatch};
    use super::*;
    use crate::kairos::Kairos;
    use crate::metis::tests::fleet::fabric::Fabric;
    use crate::metis::tests::fleet::{act, lineage_of, recorded_fleet_of, retained_ground};
    use crate::metis::{CandidateContentCommitment, CandidateReference, EpochAddress, Vouched};

    const ACTIVE: [u32; 2] = [1, 2];
    const PERMANENT: [u32; 3] = [1, 2, 3];

    fn narrow_ground_fixture() -> (JoinerCheckpoint, VerifiedRetainedGround, NonZeroUsize) {
        let horizon = NonZeroUsize::new(2).expect("positive");
        let mut fleet = recorded_fleet_of(&ACTIVE, horizon);
        let mut fabric = Fabric::new(0xFA91_1E00, &ACTIVE, 0);
        for station in ACTIVE {
            let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
                replica.insert_visible(0, out)
            });
        }
        fabric.drain(&mut fleet);
        let _ = act(&mut fabric, &mut fleet, 1, Replica::try_declare)
            .expect("the settled family declares");
        fabric.drain(&mut fleet);

        let checkpoint = fleet[&1]
            .joiner_checkpoint()
            .expect("station 1 stands at the seal");
        let proof = lineage_of(&fleet[&1]);
        let ground = retained_ground(&PERMANENT, &ACTIVE, proof);
        (checkpoint, ground, horizon)
    }

    fn recorded_sealed_fleet() -> (BTreeMap<u32, Replica>, NonZeroUsize) {
        let horizon = NonZeroUsize::new(2).expect("positive");
        let mut fleet = recorded_fleet_of(&ACTIVE, horizon);
        let mut fabric = Fabric::new(0xFA91_1E01, &ACTIVE, 0);
        for station in ACTIVE {
            let _ = act(&mut fabric, &mut fleet, station, |replica, out| {
                replica.insert_visible(0, out)
            });
        }
        fabric.drain(&mut fleet);
        let _ = act(&mut fabric, &mut fleet, 1, Replica::try_declare)
            .expect("the recorded family declares");
        fabric.drain(&mut fleet);
        (fleet, horizon)
    }

    fn recorded_ground_fixture() -> (JoinerCheckpoint, VerifiedRetainedGround, NonZeroUsize) {
        let (fleet, horizon) = recorded_sealed_fleet();
        let checkpoint = fleet[&1]
            .joiner_checkpoint()
            .expect("station 1 stands at the recorded seal");
        let proof = lineage_of(&fleet[&1]);
        let ground = retained_ground(&ACTIVE, &ACTIVE, proof);
        (checkpoint, ground, horizon)
    }

    fn changed_same_address(
        retained: &CandidateAuthority,
        horizon: NonZeroUsize,
    ) -> CandidateAuthority {
        let mut stability = Stability::new(ACTIVE);
        for station in ACTIVE {
            stability
                .report_cut(Vouched::trust(station, retained.declaration.cut()))
                .expect("each active station may report the retained cut");
        }
        let mut foreign = Epochs::recorded(ACTIVE, horizon);
        let (changed, _) = foreign
            .declare_recorded(
                retained.declaration.dot(),
                Kairos::new(u64::MAX, 0, retained.declaration.dot().station(), 0u16),
                &stability,
                &crate::metis::EpochBasis::founding(),
                candidate_commitment,
            )
            .expect("the foreign machine can mint a different same-address declaration");
        let changed = CandidateAuthority::from_declaration(&changed);
        assert_eq!(
            changed.declaration.address(),
            retained.declaration.address()
        );
        assert_ne!(changed.reference(), retained.reference());
        changed
    }

    #[test]
    fn bootstrap_refuses_a_permanent_seat_outside_the_active_family() {
        let (mut checkpoint, ground, horizon) = narrow_ground_fixture();
        checkpoint.station = 3;

        assert!(matches!(
            Replica::bootstrap(checkpoint, &ground, horizon),
            Err(JoinerBootstrapError::StationOutsideFamily { station: 3 })
        ));
    }

    #[test]
    fn bootstrap_restores_a_pre_horizon_departure_without_recontacting_it() {
        let (mut checkpoint, ground, horizon) = narrow_ground_fixture();
        checkpoint.attested.push(3);

        let replica = Replica::bootstrap(checkpoint, &ground, horizon)
            .expect("the active checkpoint station belongs to the verified family");
        assert!(replica.epochs().roster().eq(PERMANENT));
        assert!(replica.epochs().family().eq(ACTIVE));
        assert_eq!(replica.attested(3), Some(0));
        assert_eq!(replica.departure_fence(3), Some(0));

        let mut restated = Vec::new();
        replica.restate(&mut restated);
        assert!(restated.iter().all(|note| !matches!(
            note,
            Note::Adoption { station: 3, .. } | Note::Report { station: 3, .. }
        )));
    }

    #[test]
    fn profile_mismatched_epoch_notes_are_dropped_before_dispatch() {
        let horizon = NonZeroUsize::new(2).expect("positive");
        let address = EpochAddress::try_from_parts(1, (1, 1)).expect("valid address");
        let candidate =
            CandidateReference::new(address, CandidateContentCommitment::new([0xA5; 32]));

        let cases = [
            (
                Replica::new_recorded(1, &ACTIVE, horizon),
                Note::Adoption {
                    generation: 1,
                    epoch: address,
                    station: 1,
                    counter: 0,
                },
            ),
            (
                Replica::new(1, &ACTIVE, horizon),
                Note::AdoptionRecorded {
                    candidate,
                    station: 1,
                    counter: 0,
                },
            ),
        ];

        for (mut replica, note) in cases {
            let before = replica.epochs().clone();
            let journal_len = replica.journal_notes_len();
            let mut out = Vec::new();
            replica.handle(&note, &mut out);
            assert_eq!(replica.epochs(), &before);
            assert_eq!(replica.journal_notes_len(), journal_len);
            assert_eq!(replica.volatile_len(), 0);
            assert_eq!(replica.parked_len(), 0);
            assert_eq!(out, Vec::new());
        }
    }

    #[test]
    fn live_own_attributed_departure_cannot_enter_the_journal_replay_door() {
        let horizon = NonZeroUsize::new(2).expect("positive");
        let mut replica = Replica::new_recorded(1, &PERMANENT, horizon);
        let note = Note::Depart {
            generation: 1,
            departing: 3,
            by: 1,
            prefix: 7,
        };
        let mut out = Vec::new();

        replica.handle(&note, &mut out);
        assert!(replica.epochs().departure().is_none());
        assert_eq!(replica.journal_notes_len(), 0);
        assert!(out.iter().all(|note| !matches!(note, Note::Depart { .. })));

        out.clear();
        replica.replay(&note, &mut out);
        let round = replica
            .epochs()
            .departure()
            .expect("trusted journal replay restores the local round");
        assert_eq!(departure_proposal(round, 1), Some(7));
    }

    #[test]
    fn bootstrap_refuses_missing_recorded_candidate_authority() {
        let (mut checkpoint, ground, horizon) = recorded_ground_fixture();
        let missing = checkpoint
            .candidate_authority
            .entries
            .first_key_value()
            .map(|(&address, _)| address)
            .expect("the retained recorded seal has a candidate identity");
        let _ = checkpoint.candidate_authority.entries.remove(&missing);

        assert!(matches!(
            Replica::bootstrap(checkpoint, &ground, horizon),
            Err(JoinerBootstrapError::CandidateContents(
                CandidateContentMismatch::Missing(address)
            )) if address == missing
        ));
    }

    #[test]
    fn bootstrap_refuses_changed_sealed_candidate_authority() {
        let (mut checkpoint, ground, horizon) = recorded_ground_fixture();
        let (&address, held) = checkpoint
            .candidate_authority
            .entries
            .first_key_value()
            .expect("the recorded seal retains a candidate identity");
        let changed = CandidateContentCommitment::new([0xC3; 32]);
        assert_ne!(changed, held.content);
        let mut changed_authority = held.clone();
        changed_authority.content = changed;
        let _ = checkpoint
            .candidate_authority
            .entries
            .insert(address, changed_authority);

        assert!(matches!(
            Replica::bootstrap(checkpoint, &ground, horizon),
            Err(JoinerBootstrapError::CandidateContents(
                CandidateContentMismatch::Content(changed_address)
            )) if changed_address == address
        ));
    }

    #[test]
    #[should_panic(expected = "recorded journal binds every retained candidate identity exactly")]
    fn local_rehydrate_refuses_changed_sealed_candidate_authority() {
        let (fleet, horizon) = recorded_sealed_fleet();
        let mut journal = fleet[&1].journal().clone();
        let (&address, held) = journal
            .candidate_authority
            .entries
            .first_key_value()
            .expect("the recorded seal retains a candidate identity");
        let changed = CandidateContentCommitment::new([0xC3; 32]);
        assert_ne!(changed, held.content);
        let mut changed_authority = held.clone();
        changed_authority.content = changed;
        let _ = journal
            .candidate_authority
            .entries
            .insert(address, changed_authority);

        let _ = Replica::rehydrate(1, &ACTIVE, horizon, &journal);
    }

    #[test]
    fn sealed_recorded_declaration_replay_cannot_replace_candidate_authority() {
        let (mut fleet, horizon) = recorded_sealed_fleet();
        let replica = fleet.get_mut(&1).expect("station 1 is present");
        let (&address, retained) = replica
            .candidate_authority
            .first_key_value()
            .expect("the recorded seal retains its declaration authority");
        let retained = retained.clone();
        let changed = changed_same_address(&retained, horizon);
        let changed_reference = changed.reference();

        let epochs_before = replica.epochs.clone();
        let journal_len = replica.journal_notes_len();
        let mut out = Vec::new();
        replica.handle(
            &Note::DeclareRecorded {
                declaration: changed.declaration,
            },
            &mut out,
        );

        assert_eq!(replica.epochs, epochs_before);
        assert_eq!(replica.candidate_authority.get(&address), Some(&retained));
        assert_eq!(replica.journal_notes_len(), journal_len);
        assert_eq!(out, Vec::new());

        replica.restate(&mut out);
        assert!(out.iter().any(|note| {
            matches!(
                note,
                Note::AdoptionRecorded { candidate, .. }
                    if *candidate == retained.reference()
            )
        }));
        assert!(!out.iter().any(|note| {
            matches!(
                note,
                Note::AdoptionRecorded { candidate, .. }
                    if *candidate == changed_reference
            )
        }));
    }

    #[test]
    fn bootstrap_refuses_coherent_sealed_candidate_substitution() {
        let (mut checkpoint, ground, horizon) = recorded_ground_fixture();
        let (&address, retained) = checkpoint
            .candidate_authority
            .entries
            .first_key_value()
            .expect("the recorded seal retains a candidate identity");
        let changed = changed_same_address(retained, horizon);
        let _ = checkpoint
            .candidate_authority
            .entries
            .insert(address, changed);

        assert!(matches!(
            Replica::bootstrap(checkpoint, &ground, horizon),
            Err(JoinerBootstrapError::CandidateContents(
                CandidateContentMismatch::Content(changed_address)
            )) if changed_address == address
        ));
    }

    #[test]
    #[should_panic(expected = "recorded journal binds every retained candidate identity exactly")]
    fn local_rehydrate_refuses_coherent_sealed_candidate_substitution() {
        let (fleet, horizon) = recorded_sealed_fleet();
        let mut journal = fleet[&1].journal().clone();
        let (&address, retained) = journal
            .candidate_authority
            .entries
            .first_key_value()
            .expect("the recorded seal retains a candidate identity");
        let changed = changed_same_address(retained, horizon);
        let _ = journal.candidate_authority.entries.insert(address, changed);

        let _ = Replica::rehydrate(1, &ACTIVE, horizon, &journal);
    }
}
