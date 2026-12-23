//! Storage-agnostic deterministic gateway kernel for `lupum`.
//!
//! `loup` is `#![no_std]` with zero external runtime dependencies, designed for
//! Charon/Aeneas extraction into Lean behind an asynchronous gateway shell.
//!
//! Every core invariant is enforced in types before any I/O executes:
//! - two-phase durable monotonic epoch fencing and read-after-write visibility contracts;
//! - dual-lane credit flow control (control traffic cannot be starved by data);
//! - strict hysteresis bands (`low_lag < high_lag`) for `LivePush <-> ColdReplay`;
//! - bounded per-session and cross-session idempotency deduplication with monotonic eviction floors;
//! - session-bound monotonic-tick lease fencing (never wall-clock TTL);
//! - two-phase compaction reservations with exact-replay durable checkpoints and owned snapshot reads;
//! - deterministic model routing over verified token bounds and structured RLVR episode records.
#![no_std]

#[cfg(feature = "alloc")]
extern crate alloc;
#[cfg(test)]
extern crate std;

/// Campaign governance: which writes may start, and when a campaign must stop for a person.
///
/// Needs the `campaign` feature. Every function is pure: the caller holds the
/// [`campaign::CampaignState`], and must:
/// - authenticate whoever acts before passing a [`campaign::GovernanceRole`];
/// - decide `class` and `new_headline_score` itself: a producer that may claim an
///   [`campaign::ArtifactClass::UnconditionalAdvance`] to a higher score every turn escapes the
///   stall ceilings;
/// - record every authorised write, then keep the returned state. Going on from an older copy
///   forgets the debt and stall recorded since;
/// - add the bit of a [`campaign::EscalationKind::NewObstruction`] to
///   `required_obstructions_mask` if it must be discharged before the next unlock.
///
/// ```
/// use loup::campaign::{
///     ArtifactClass, CampaignLimits, CampaignState, GovernanceRole::{Adjudicator, Owner},
///     OwnerDecision, step_authorize_write, step_owner_transition, step_record_producer_turn,
///     step_record_red_team,
/// };
///
/// # fn main() -> Result<(), loup::campaign::CampaignRefusal> {
/// let limits = CampaignLimits::strict_research(0);
/// let mut state = CampaignState::new(0);
/// state = step_owner_transition(limits, state, Owner, OwnerDecision::BeginPaperPhase)?;
/// state = step_record_red_team(limits, state, Adjudicator, true, 0)?;
/// state = step_owner_transition(limits, state, Owner, OwnerDecision::UnlockFormalize)?;
///
/// step_authorize_write(limits, state, 1, 200)?;
/// let (next, refusal) =
///     step_record_producer_turn(limits, state, ArtifactClass::Scaffolding, 0, 1, 180);
/// assert_eq!((next.stalled_turns, refusal), (1, None));
/// # Ok(())
/// # }
/// ```
///
/// # A stalled campaign stays blocked
///
/// Only recording an advance to a higher score resets the stall counters. An owner may resume a
/// stalled campaign to `Formalize` if its red-team pass, obstruction, and revision checks still
/// hold. That clears the latch but keeps both counters:
/// - at `max_stalled_turns`, every write is still refused. The owner has two ways to go on: zero
///   the counters, or raise the ceiling;
/// - at `max_stalled_loc` alone, a write of no lines can still be authorised, and resets the
///   counters if it is recorded as such an advance. Otherwise the same two ways apply.
///
/// Neither lifts the other ceilings: review debt still needs an adjudicator.
///
/// ```
/// use loup::campaign::{
///     ArtifactClass, CampaignLimits, CampaignPhase, CampaignRefusal, CampaignState,
///     EscalationKind, GovernanceRole, OwnerDecision, step_authorize_write,
///     step_owner_transition, step_record_producer_turn,
/// };
///
/// # fn main() -> Result<(), CampaignRefusal> {
/// let limits = CampaignLimits::strict_research(0);
/// let mut stalled = CampaignState::new(0);
/// stalled.phase = CampaignPhase::Escalated(EscalationKind::StallLimit);
/// stalled.escalation_latch = Some(EscalationKind::StallLimit);
/// stalled.red_team_passed = true;
/// stalled.stalled_turns = limits.max_stalled_turns;
///
/// let resume = OwnerDecision::ResumeToPhase(CampaignPhase::Formalize);
/// let resumed = step_owner_transition(limits, stalled, GovernanceRole::Owner, resume)?;
/// assert_eq!(resumed.escalation_latch, None);
/// assert!(matches!(
///     step_authorize_write(limits, resumed, 1, 200),
///     Err(CampaignRefusal::StallTurnsExceeded { .. })
/// ));
///
/// let mut zeroed = resumed;
/// zeroed.stalled_turns = 0;
/// zeroed.stalled_loc = 0;
/// step_authorize_write(limits, zeroed, 1, 200)?;
/// let mut raised = limits;
/// raised.max_stalled_turns = 16;
/// step_authorize_write(raised, resumed, 1, 200)?;
///
/// // At the line ceiling alone, only a write of no lines can go on.
/// let mut full = resumed;
/// full.stalled_turns = 1;
/// full.stalled_loc = limits.max_stalled_loc;
/// assert!(step_authorize_write(limits, full, 1, 1).is_err());
/// step_authorize_write(limits, full, 1, 0)?;
/// let (advanced, refusal) =
///     step_record_producer_turn(limits, full, ArtifactClass::UnconditionalAdvance, 1, 1, 0);
/// assert_eq!((advanced.stalled_turns, advanced.stalled_loc, refusal), (0, 0, None));
/// # Ok(())
/// # }
/// ```
#[cfg(feature = "campaign")]
pub mod campaign;
#[cfg(feature = "campaign")]
mod campaign_text;
pub mod credit;
pub mod extract;
pub mod ids;
#[cfg(feature = "alloc")]
pub mod partition;
#[cfg(feature = "alloc")]
pub mod pipeline;
#[cfg(feature = "alloc")]
pub mod routing;
#[cfg(feature = "alloc")]
pub mod storage;

pub use credit::{
    CreditError, DeliveryMode, DualLaneCredits, HysteresisWatermarks, Lane, SubscriberState,
};
pub use extract::{
    DurableAppendRefusal, LeaseVerifyRefusal, check_compaction_pin, check_durable_append,
    check_lease_fence, check_workspace_cas, step_dual_lane_consume, step_hysteresis,
    step_lease_verify,
};
#[cfg(feature = "alloc")]
pub use ids::ValidatedName;
pub use ids::{
    CommandId, CoreIncarnation, EpisodeId, Epoch, LeaseGeneration, LeaseToken, MAX_NAME_LEN,
    NameError, Offset, PartitionId, PolicyVersion, RequestId, SessionId, SubscriberId, Tick,
    TurnId, WorkspaceVersion,
};
#[cfg(feature = "alloc")]
pub use partition::{
    DedupDecision, DedupWindow, EpochOwnership, FenceReconciliation, InflightAppend,
    InflightAppendState, InflightCompaction, InflightCompactionState, LeaseState, PartitionConfig,
    PartitionCore, PartitionError, PartitionMetrics, RecoverySnapshot, WorkspaceCas,
};
#[cfg(feature = "alloc")]
pub use pipeline::{EpisodeRecord, PipelineStage, StageTrace, VerifierSignal};
#[cfg(feature = "alloc")]
pub use routing::{
    ChatRequest, ChatResponse, ModelMessage, Role, RouteDecision, RouteTarget, RoutingError,
    RoutingPolicy, TokenUsage,
};
#[cfg(feature = "alloc")]
pub use storage::{
    CompactionCompletion, DurableLogRecord, FenceCompletion, LeaseCompletion, PartitionStorage,
    RecordKind, StorageCommand, StorageCompletion, StorageError, WorkspaceCasTransition,
};
