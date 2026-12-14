//! Modular pipeline stage telemetry and immutable RLVR episode records.
//!
//! All verifier scores inside `lupum` use exact clamped integer basis points
//! (`[-10_000, +10_000]`) so episode records remain bit-identical across targets
//! and can be fed into `lupo`'s `ExactSum64` optimizer without pre-rounding noise.

use alloc::string::String;
use alloc::vec::Vec;

use crate::ids::{
    EpisodeId, Offset, PartitionId, PolicyVersion, RequestId, SessionId, ValidatedName,
};
use crate::routing::{ChatResponse, TokenUsage};

/// Minimum representable verifier reward in basis points (`-1.0`).
pub const MIN_SCORE_BPS: i32 = -10_000;
/// Maximum representable verifier reward in basis points (`+1.0`).
pub const MAX_SCORE_BPS: i32 = 10_000;

/// Ordered stages of the `lupum` service pipeline.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PipelineStage {
    /// Request validation and normalization at trust boundary.
    Ingress,
    /// Partition append, dedup check, and lease fence.
    LogAppend,
    /// Deterministic route selection against active [`crate::routing::RoutingPolicy`].
    Route,
    /// Pre-commit budget check and executor (`lupe`) dispatch.
    Execute,
    /// RLVR deterministic verifier evaluation.
    Verify,
    /// Episode persistence and telemetry fan-out.
    Record,
    /// Response serialization back to caller / `marcellus`.
    Egress,
}

/// Measured timing and status of one pipeline stage execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StageTrace {
    /// Stage executed.
    pub stage: PipelineStage,
    /// Elapsed wall duration in microseconds (telemetry only; never alters core transitions).
    pub elapsed_us: u64,
    /// Logical work units billed by this stage.
    pub work_units: u64,
    /// Whether the stage succeeded.
    pub succeeded: bool,
}

/// Outcome emitted by a single RLVR verifier hook on a completed model turn.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifierSignal {
    /// Stable verifier name (e.g. `lean-check`, `cargo-test`, `json-schema`).
    pub verifier_id: ValidatedName,
    /// Hard binary verification verdict.
    pub passed: bool,
    /// Normalized integer reward in basis points, clamped to `[-10_000, 10_000]`.
    score_bps: i32,
    /// Logical verification work units consumed.
    pub cost_work: u64,
    /// Short human-readable diagnostic summary.
    pub detail: String,
}

impl VerifierSignal {
    /// Constructs a verifier signal, clamping `score_bps` into `[-10_000, 10_000]`.
    pub fn new(
        verifier_id: ValidatedName,
        passed: bool,
        score_bps: i32,
        cost_work: u64,
        detail: impl Into<String>,
    ) -> Self {
        Self {
            verifier_id,
            passed,
            score_bps: score_bps.clamp(MIN_SCORE_BPS, MAX_SCORE_BPS),
            cost_work,
            detail: detail.into(),
        }
    }

    /// Clamped integer score in basis points (`-10_000..=10_000`).
    pub const fn score_bps(&self) -> i32 {
        self.score_bps
    }

    /// Nearest-even binary64 approximation of `score_bps / 10_000.0`; [`Self::score_bps`] retains the exact integer reward.
    pub fn reward_f64(&self) -> f64 {
        f64::from(self.score_bps) / 10_000.0
    }
}

/// Structured RLVR trajectory record produced by one monitored gateway turn.
///
/// Individual verifier scores are range-enforced by [`VerifierSignal`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EpisodeRecord {
    /// Unique episode identifier.
    pub episode_id: EpisodeId,
    /// Partition where the episode was committed.
    pub partition: PartitionId,
    /// Durable log offset of the committed request record.
    pub log_offset: Offset,
    /// Originating session.
    pub session: SessionId,
    /// Idempotency request identifier.
    pub request_id: RequestId,
    /// Optional rollout group key (shared by sibling attempts for GRPO/RLOO advantage estimation).
    pub task_group: Option<ValidatedName>,
    /// Policy version that selected the route.
    pub policy_version: PolicyVersion,
    /// Selected route identifier.
    pub route_id: ValidatedName,
    /// Provider and model response details.
    pub response: ChatResponse,
    /// Estimated or billed cost in micro-USD.
    pub cost_micro_usd: u64,
    /// Verifier verdicts and rewards attached to this turn.
    pub verifiers: Vec<VerifierSignal>,
    /// Per-stage execution timings and work counts.
    pub stages: Vec<StageTrace>,
}

impl EpisodeRecord {
    /// Returns `true` iff at least one verifier ran and every verifier passed.
    pub fn all_verifiers_passed(&self) -> bool {
        !self.verifiers.is_empty() && self.verifiers.iter().all(|v| v.passed)
    }

    /// Average verifier reward in basis points (integer division truncating toward zero), or `0` if unverified.
    pub fn mean_score_bps(&self) -> i32 {
        if self.verifiers.is_empty() {
            return 0;
        }
        let sum: i64 = self
            .verifiers
            .iter()
            .map(|v| i64::from(v.score_bps()))
            .sum();
        (sum / (self.verifiers.len() as i64)) as i32
    }

    /// Total logical work billed across all pipeline stages and verifiers.
    pub fn total_work(&self) -> u64 {
        let stage_work: u64 = self
            .stages
            .iter()
            .fold(0u64, |acc, s| acc.saturating_add(s.work_units));
        let verifier_work: u64 = self
            .verifiers
            .iter()
            .fold(0u64, |acc, v| acc.saturating_add(v.cost_work));
        stage_work.saturating_add(verifier_work)
    }

    /// Total prompt + completion tokens (saturating on overflow).
    pub fn total_tokens(&self) -> u64 {
        self.response.usage.total_tokens().unwrap_or(u64::MAX)
    }

    /// Borrows the billed token usage.
    pub const fn usage(&self) -> TokenUsage {
        self.response.usage
    }
}
