//! The epoch program's closing measurement: retained-state growth with the
//! re-foundation boundary on, against the epochless curve (horizons axis 13).
//!
//! PRD 0024 fired on the S210 longevity slope (fixed live size, linearly
//! growing history: 13.2 MB of snapshot over 65 live characters at one
//! million events) and its cost section claims steady state becomes
//! `O(live + one window's churn + one shadow)`. This binary observes that
//! claim with the charter's own instrument: two arms over one deterministic
//! workload, an epochless control and a declaration-cadence arm, so the two
//! curves differ in exactly one thing, whether the boundary runs.
//!
//! The workload is the S210 fixed-live churn mix per 1,000 events: 700 tail
//! weaves in 20-character station runs, 250 delete bursts (200 of 3 chars,
//! 50 of 2) alternating tail backspaces with interior punches, and 40 line
//! moves; the epochless instrument's 10 mark ticks idle here, because the
//! epoch machinery carries exactly the text and movement planes and a mark
//! plane would be the plane-family boundary, deliberately uncrossed. Deltas
//! reach peers after fixed 17 and 113-event delays.
//!
//! The retention arm re-derives the fleet recipe's happy path from shipped
//! parts, exactly as a consumer would (the fleet itself is test-only): the
//! have-set floor is the honest `Stability` report, the declarer dry-runs
//! the stratum before opening a window, confirmation and adoption ride the
//! watermark rounds, old-addressed window traffic is judged in the
//! `EpochShadow`, native movement testimonies defer to the seal (the
//! verdict-flip duty), and the seal takes `EpochShadow::consign` as the next
//! generation's base. Crash, repair, and retirement machinery stay out: the
//! measurement's subject is retention, not recovery.
//!
//! Checkpoint rows measure the post-seal current plane. Boundary rows measure
//! every variable-size document-state component retained immediately before
//! consignment, including the real shadow through its instrumentation profile.
//! Every column except `Adopt ms` and `Seal ms` is deterministic.

use std::collections::BTreeSet;
use std::time::Instant;

use minerva::kairos::{Clock, TickCounter};
use minerva::metis::RawDot;
use minerva::metis::{
    Adopted, Cut, Declaration, Dot, DotSet, Dotted, EpochAddress, EpochIdeal, EpochRefusal,
    EpochShadow, Epochs, Metatheses, Rhapsody, Stability, VersionVector,
};

mod editing;
mod lifecycle;
mod local;
mod protocol;
mod receive;
mod retention;
mod staging;

use protocol::{Delta, Note};
use retention::{BoundaryWitness, PairCounts, RetentionPeak};
use staging::Staging;

const CHECKPOINTS: [usize; 5] = [10_000, 30_000, 100_000, 300_000, 1_000_000];
const ROSTER: [u32; 3] = [1, 2, 3];
const SEED: u64 = 0x6A09_E667_F3BC_C909;
const HORIZON: usize = 4;
const DEFAULT_CADENCE: usize = 20_000;
/// Generation-log entries a staging examines per simulated event: sized so
/// the assembly comfortably finishes inside the shortest declare-to-adopt
/// gap the fixed delays produce (about 130 events for the far peer against
/// a 20,000-entry log).
const STAGING_CHUNK: usize = 256;

type Text = Dotted<Rhapsody>;
type Moves = Dotted<Metatheses>;

/// The payload-to-identity crossing for this model's event coordinates.
///
/// The notes and the generation log spell an event coordinate raw, because
/// that is the spelling [`minerva::metis::EpochPreparation`] reads. Every such coordinate
/// is nonetheless a minted event dot: each allocator (`Station::counter`,
/// `Transition::native_counter`) is pre-incremented before the pair is
/// formed, so the counter is one-based and the crossing never refuses
/// (ruling R-91).
fn identity(pair: RawDot) -> Dot {
    Dot::try_from(pair).expect("every model event coordinate is a minted one-based identity")
}

/// The adoption cost split by phase (machine wall time). The S268 closing
/// measurement priced the adoption half as one number; attributing it needs
/// the phases separated: the log re-merge, the pristine re-foundation fold,
/// the stratum construction (whose interior runs its own fold and decision
/// replay), and the shadow replay of the window traffic already delivered.
#[derive(Clone, Copy, Default)]
struct AdoptPhases {
    /// The boundary-path share of the stratum rebuild: with the
    /// declaration-scheduled assembly it is only the residual fold of
    /// entries the background chunks had not reached; on a staging miss it
    /// is the whole rebuild.
    rebuild_millis: f64,
    /// The rebuild share paid ahead of adoption in background chunks,
    /// spread across the declare-to-adopt gap (off the boundary path).
    staged_millis: f64,
    /// `EpochStratum::new`: validation plus the fused derivations (one
    /// decision replay serving the fold, the maintained surface, and the
    /// projection; the pristine core rides out of it).
    stratum_millis: f64,
    /// Opening the shadow and replaying the delivered above-cut traffic.
    replay_millis: f64,
    /// Above-cut deltas replayed through the shadow at adoption.
    replayed: usize,
    /// The whole `open_transition`, the boundary cost's first half.
    total_millis: f64,
}

/// The open-window state between adoption and seal.
struct Transition {
    adopted: Adopted,
    shadow: EpochShadow,
    /// The editing view: the pristine refounded core plus every native
    /// delta folded so far. The next base comes from the consignment,
    /// never from this schedule-dependent view.
    native_text: Text,
    native_moves: Moves,
    native_counter: u64,
    native_have: DotSet,
    /// The window's unique native deltas: the next generation's opening log.
    native_log: Vec<(Vec<RawDot>, Delta)>,
    /// The adoption price paid when this window opened, split by phase.
    phases: AdoptPhases,
}

/// One sealed boundary's record, taken by the station that folded it.
struct Boundary {
    generation: u64,
    /// Unique native deltas the window carried (its churn).
    window_deltas: usize,
    /// The old editing plane frozen at adoption and retained until the fold.
    frozen_skeleton: usize,
    /// Consigned base skeleton dots (live plus window tombstones).
    base_skeleton: usize,
    base_snapshot_bytes: usize,
    phases: AdoptPhases,
    /// Declarer-side dry-run time accumulated since the previous seal
    /// (zero on every non-declaring station).
    dry_run_millis: f64,
    seal_millis: f64,
    witness: Option<BoundaryWitness>,
    peak: RetentionPeak,
}

/// One fleet member driving the shipped epoch stack, the consumer recipe's
/// happy path (`src/metis/tests/fleet/replica.rs` is the adversarial twin).
struct Station {
    id: u32,
    roster: Vec<u32>,
    clock: Clock<TickCounter>,
    epochs: Epochs,
    generation: u64,
    stability: Stability,
    /// The one old-plane dot allocator: weaves, delete markers, movement
    /// testimonies, and declarations all draw from it.
    counter: u64,
    text: Text,
    moves: Moves,
    /// The generation's deterministic base (empty at birth, the consigned
    /// pair thereafter).
    base_text: Text,
    base_moves: Moves,
    /// This generation's unique dotted deltas, the stratum rebuild's input.
    /// Retained only when a cadence can declare: the epochless consumer has
    /// no boundary to rebuild, and holding a million deltas would measure
    /// the instrument rather than the store.
    log: Vec<(Vec<RawDot>, Delta)>,
    retain_log: bool,
    /// Delivered event dots of the current old plane.
    have: DotSet,
    reported: Option<VersionVector>,
    confirmed: BTreeSet<EpochAddress>,
    /// Native traffic held until this replica adopts, one copy per event.
    gate: EpochIdeal<(Vec<RawDot>, Delta)>,
    gated: DotSet,
    /// The declaration-scheduled stratum assembly, seeded when this
    /// station witnesses a declaration and consumed at adoption.
    staging: Option<Staging>,
    transition: Option<Transition>,
    /// Notes that outran their record (a faster peer's next-generation
    /// traffic); redelivery through the retry loop cures them.
    parked: Vec<Note>,
    /// Movement intents queued while a window is open (the deferral duty:
    /// a window-time verdict can flip at the seal), minted after it.
    deferred_moves: usize,
    /// Declarer-side dry-run time since the last seal, moved onto the next
    /// boundary row (the adoption timer never covers it).
    dry_run_millis: f64,
    boundaries: Vec<Boundary>,
}

impl Station {
    fn new(id: u32, roster: &[u32], retain_log: bool) -> Self {
        let horizon = std::num::NonZeroUsize::new(HORIZON).expect("the horizon is nonzero");
        Self {
            id,
            roster: roster.to_vec(),
            clock: Clock::with_default_config(TickCounter::new(), id)
                .expect("the default clock config is valid"),
            epochs: Epochs::new(roster.iter().copied(), horizon),
            generation: 1,
            stability: Stability::new(roster.iter().copied()),
            counter: 0,
            text: Text::new(),
            moves: Moves::new(),
            base_text: Text::new(),
            base_moves: Moves::new(),
            log: Vec::new(),
            retain_log,
            have: DotSet::new(),
            reported: None,
            confirmed: BTreeSet::new(),
            gate: EpochIdeal::default(),
            gated: DotSet::new(),
            staging: None,
            transition: None,
            parked: Vec::new(),
            deferred_moves: 0,
            dry_run_millis: 0.0,
            boundaries: Vec::new(),
        }
    }

    /// One background chunk of the scheduled stratum assembly, run per
    /// simulated event by the driver (any host tick would do: the chunks
    /// are bounded and the fold input is pinned).
    fn advance_staging(&mut self, budget: usize) {
        if let Some(staging) = self.staging.as_mut() {
            staging.advance(&self.log, budget);
        }
    }

    /// Pins the declared candidate and seeds the background assembly,
    /// unless a window is already open locally (a current-generation
    /// declaration always precedes local adoption on this fabric). The
    /// declarer seeds with its dry-run's already-folded pairs (`log_index`
    /// at the log head); a peer seeds from the base and folds forward.
    fn seed_staging(
        &mut self,
        declaration: &Declaration,
        text: Text,
        moves: Moves,
        log_index: usize,
    ) {
        if self.transition.is_none() {
            // Entries already logged but skipped by the seed (the
            // declarer's dry-run folds only the covered prefix) are
            // window traffic from the first examination, classified by
            // the same event-dot rule the fold applied.
            let vector = declaration.cut().as_vector();
            let window = self.log[..log_index]
                .iter()
                .enumerate()
                .filter(|(_, (dots, _))| {
                    dots.iter().any(|raw| raw.counter > vector.get(raw.station))
                })
                .map(|(index, _)| index)
                .collect();
            self.staging = Some(
                Staging::begin(declaration, text, moves, window, log_index)
                    .expect("the seeded base sits below the declared cut"),
            );
        }
    }

    // ---- the declaration door ----------------------------------------------

    /// The generation's base frontier, the declared epoch basis: bottom at
    /// birth, the consigned pair's gap-free floor thereafter.
    fn base_frontier(&self) -> Cut {
        Cut::floor_of(&self.base_text.context().merge(self.base_moves.context()))
    }

    /// Declares a re-foundation at the witnessed watermark, after the same
    /// dry-run every adopter will perform. Returns whether a window opened;
    /// a decline is transient (the watermark climbs) and the driver retries.
    fn try_declare(&mut self, out: &mut Vec<Note>) -> bool {
        if self.transition.is_some() {
            return false;
        }
        let Some(cut) = self.stability.watermark_cut() else {
            return false;
        };
        // The risen precheck keeps the stratum dry-run off the per-event
        // path while the fresh generation's watermark climbs back over the
        // consigned base.
        let basis = self.base_frontier();
        let risen = basis
            .as_vector()
            .iter()
            .all(|(station, required)| cut.as_vector().get(station) >= required);
        if !risen {
            return false;
        }
        let probed = Instant::now();
        let probe = self.stratum_probe(&cut);
        self.dry_run_millis += probed.elapsed().as_secs_f64() * 1e3;
        let Ok((staged_text, staged_moves)) = probe else {
            return false;
        };
        let dot = identity(RawDot::new(self.id, self.counter + 1));
        let rank = self.clock.now(0u16);
        let declaration = match self.epochs.declare(dot, rank, &self.stability, &basis) {
            Ok(declaration) => declaration,
            Err(EpochRefusal::WindowOpen { .. }) => return false,
            Err(refusal) => panic!(
                "station {}: declaration refused unexpectedly: {refusal:?}",
                self.id
            ),
        };
        // The dry-run already folded the whole stratum at this cut: the
        // declarer's staging starts complete instead of paying the same
        // rebuild a second time at its own adoption.
        if declaration.cut() == &cut {
            let log_head = self.log.len();
            self.seed_staging(&declaration, staged_text, staged_moves, log_head);
        }
        self.counter += 1;
        let _ = self.have.insert(dot);
        out.push(Note::Declare { declaration });
        self.poll(out);
        true
    }

    /// The declarer's dry-run: the stratum rebuilt at `cut` when the fold
    /// is licensed, or the first dot at which it would refuse.
    fn stratum_probe(&self, cut: &Cut) -> Result<(Text, Moves), RawDot> {
        let (text, moves) = self.rebuild_at(cut);
        let coverage = text.context().merge(moves.context());
        if let Some(dot) = cut.to_have_set().difference(&coverage).next() {
            return Err(dot.into());
        }
        let vector = cut.as_vector();
        if let Some(dot) = text
            .context()
            .dots()
            .chain(moves.context().dots())
            .find(|dot| dot.counter() > vector.get(dot.station()))
        {
            return Err(dot.into());
        }
        match text.store().refound(moves.store()) {
            Ok(_) => Ok((text, moves)),
            Err(unsealed) => Err(unsealed.dot.into()),
        }
    }

    /// The stratum rebuild: the generation base plus exactly the logged
    /// deltas whose event dots the cut covers.
    fn rebuild_at(&self, cut: &Cut) -> (Text, Moves) {
        let vector = cut.as_vector();
        let mut text = self.base_text.clone();
        let mut moves = self.base_moves.clone();
        for (dots, delta) in &self.log {
            if dots
                .iter()
                .all(|raw| raw.counter <= vector.get(raw.station))
            {
                match delta {
                    Delta::Text(delta) => text.merge_from(delta),
                    Delta::Moves(delta) => moves.merge_from(delta),
                }
            }
        }
        (text, moves)
    }
}

fn fold_native(transition: &mut Transition, dots: &[RawDot], delta: &Delta) {
    let novel = dots
        .iter()
        .any(|&pair| !transition.native_have.contains(identity(pair)));
    for &pair in dots {
        let _ = transition.native_have.insert(identity(pair));
    }
    match delta {
        Delta::Text(delta) => transition.native_text.merge_from(delta),
        Delta::Moves(delta) => transition.native_moves.merge_from(delta),
    }
    if novel {
        transition.native_log.push((dots.to_vec(), delta.clone()));
    }
}

// ---- the driver --------------------------------------------------------------
mod driver;

pub(super) fn run() -> std::process::ExitCode {
    driver::run()
}
