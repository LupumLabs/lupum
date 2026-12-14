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
