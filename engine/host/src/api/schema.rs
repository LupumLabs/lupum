//! Shared, strongly typed HTTP API response schemas used uniformly across core,
//! governance, RLVR, and domain endpoints.

use std::collections::BTreeMap;

use lupo::{PromotionGate, RejectionReason};
use serde::{Deserialize, Serialize};

use super::{DetailedGroupAdvantageDto, RouteArmStatsDto, WeightDeltaDto, detailed_group_dto};
use crate::pipeline::{
    OptimizerEvaluation, PolicyConflictStage, PolicyHistoryRecord, PolicyRouteSnapshot,
};

/// Structured optimistic-concurrency conflict metadata returned on HTTP `409 Conflict`.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct PolicyConflictDetail {
    /// Policy version supplied by the caller (`expected_policy_version` or `If-Match`).
    pub expected_policy_version: u64,
    /// Current live policy version active in the gateway.
    pub current_policy_version: u64,
    /// Whether the conflict happened before execution (`preflight`) or after billable
    /// episodes were already committed (`post_execution_promotion`).
    pub stage: PolicyConflictStage,
    /// Number of episodes already durably committed when `stage == post_execution_promotion`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub episodes_committed: Option<usize>,
}

/// Structured pre-commit resource budget violation metadata returned on budget refusal.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct BudgetDetail {
    /// Logical resource ceiling breached (`read_words`, `rounds`, `actions`, `peak_work`).
    pub resource: String,
    /// Work units requested by the rejected step.
    pub requested: u64,
    /// Remaining allowance prior to the rejected step.
    pub remaining: u64,
}

/// Actionable billing reconciliation coordinates returned when a post-dispatch
/// failure leaves an autopilot session with unsettled spend.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct ReconcileHint {
    /// Session identifier holding the retained unsettled billing kernel.
    pub session_id: u64,
    /// Exact base-10 decimal string representation of `session_id` (lossless in JS/JSON).
    pub session_id_str: String,
    /// Specific attempt request ID to reconcile via `POST /v1/autopilot/runs/{session}/reconcile`.
    pub request_id: u64,
    /// Exact base-10 decimal string representation of `request_id` (lossless in JS/JSON).
    pub request_id_str: String,
    /// Durable non-repeating attempt identifier required by `POST /v1/autopilot/runs/{session}/reconcile`.
    pub attempt_id: String,
}

impl ReconcileHint {
    /// Constructs a [`ReconcileHint`] with exact decimal-string companions for both IDs.
    pub fn new(session_id: u64, request_id: u64, attempt_id: String) -> Self {
        Self {
            session_id,
            session_id_str: session_id.to_string(),
            request_id,
            request_id_str: request_id.to_string(),
            attempt_id,
        }
    }
}

/// Confirmed provider-billing receipt attached when a post-dispatch storage or commit
/// failure occurs AFTER upstream billing was measured and settled.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct BilledAttemptDetail {
    /// Session identifier that was billed upstream.
    pub session_id: u64,
    /// Exact base-10 decimal string representation of `session_id` (lossless in JS/JSON).
    pub session_id_str: String,
    /// Specific attempt request ID that was billed upstream.
    pub request_id: u64,
    /// Exact base-10 decimal string representation of `request_id` (lossless in JS/JSON).
    pub request_id_str: String,
    /// Confirmed provider-measured tokens billed for this attempt.
    pub billed_tokens: u64,
    /// Confirmed provider-measured micro-USD billed for this attempt.
    pub billed_cost_micro_usd: u64,
}

impl BilledAttemptDetail {
    /// Constructs a [`BilledAttemptDetail`] with exact decimal-string companions for both IDs.
    pub fn new(
        session_id: u64,
        request_id: u64,
        billed_tokens: u64,
        billed_cost_micro_usd: u64,
    ) -> Self {
        Self {
            session_id,
            session_id_str: session_id.to_string(),
            request_id,
            request_id_str: request_id.to_string(),
            billed_tokens,
            billed_cost_micro_usd,
        }
    }
}

/// Unsettled or unmeasured post-dispatch attempt coordinates inside a partial batch or single-attempt failure.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct UnsettledAttemptDetail {
    /// Session identifier associated with the unsettled or unmeasured provider attempt.
    pub session_id: u64,
    /// Exact base-10 decimal string representation of `session_id` (lossless in JS/JSON).
    pub session_id_str: String,
    /// Specific attempt request ID whose durable commit failed.
    pub request_id: u64,
    /// Exact base-10 decimal string representation of `request_id` (lossless in JS/JSON).
    pub request_id_str: String,
    /// Durable non-repeating reconciliation attempt ID when an autopilot kernel is retained.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub attempt_id: Option<String>,
}

impl UnsettledAttemptDetail {
    /// Constructs an [`UnsettledAttemptDetail`] with exact decimal-string companions for both IDs.
    pub fn new(session_id: u64, request_id: u64, attempt_id: Option<String>) -> Self {
        Self {
            session_id,
            session_id_str: session_id.to_string(),
            request_id,
            request_id_str: request_id.to_string(),
            attempt_id,
        }
    }
}

/// Structured partial-execution metadata attached when a multi-episode batch (rollouts, eval
/// suite, or domain RLVR campaign) fails after committing episodes or starting concurrent
/// provider dispatches so callers do not automatically replay billable work.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct PartialBatchDetail {
    /// Number of episodes already durably committed before the batch aborted.
    pub episodes_committed: usize,
    /// Whether additional sibling tasks had started provider or execution work.
    pub sibling_dispatches_started: bool,
    /// Bounded list of confirmed provider-billing receipts across all failing workers.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub billed_attempts: Vec<BilledAttemptDetail>,
    /// Bounded list of unsettled or unmeasured attempt coordinates across all failing workers.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unsettled_attempts: Vec<UnsettledAttemptDetail>,
    /// Count of additional failing-worker receipts omitted once the per-error bound is reached.
    #[serde(default, skip_serializing_if = "is_zero_usize")]
    pub additional_billing_failures_omitted: usize,
}

fn is_zero_usize(v: &usize) -> bool {
    *v == 0
}

/// Structured partial-run accounting metadata attached when a standalone autopilot run or
/// resume fails after already committing turns, accruing spend, or retaining unsettled attempts.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct PartialAutopilotDetail {
    /// Autopilot session identifier.
    pub session_id: u64,
    /// Exact base-10 decimal string representation of `session_id` (lossless in JS/JSON).
    pub session_id_str: String,
    /// Total turns executed prior to the abort.
    pub turns_executed: u32,
    /// Ordered episode IDs durably committed prior to the abort.
    pub episode_ids: Vec<u64>,
    /// Whether all billable attempts for this session have settled.
    pub billing_settled: bool,
    /// Whether the exclusive session reservation has been released.
    pub session_released: bool,
    /// Saturating `u64` view of cumulative accounted tokens prior to the abort.
    pub total_tokens: u64,
    /// Exact decimal string of 128-bit cumulative accounted tokens prior to the abort.
    pub total_tokens_str: String,
    /// Saturating `u64` view of cumulative accounted micro-USD cost prior to the abort.
    pub total_cost_micro_usd: u64,
    /// Exact decimal string of 128-bit cumulative accounted micro-USD cost prior to the abort.
    pub total_cost_micro_usd_str: String,
    /// Pending reconciliation attempt IDs keyed by request ID if any attempt remains unsettled.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub pending_billing_attempt_ids: BTreeMap<u64, String>,
}

/// Canonical three-level decision outcome shared across all Lupum safety, audit,
/// and verification kernels so CI pipelines and SDKs can enforce one uniform policy gate.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum GateOutcome {
    /// All invariants, verifiers, and safety obligations passed.
    Pass,
    /// No hard blockers, but warnings or risk acceptance require operator review.
    Warn,
    /// One or more hard security, soundness, or correctness blockers failed.
    Block,
}

/// Counts of findings by severity tier for a [`GateVerdict`].
#[derive(Clone, Copy, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
pub struct GateFindingCounts {
    /// Hard blocking findings (for example `P0` / blocker / failed invariant).
    pub blocker: usize,
    /// Non-blocking warnings or risk-acceptance findings (for example `P1` risk-gate / warning).
    pub warn: usize,
    /// Informational notes or passing checks (for example `P2` hygiene / redaction notes).
    pub info: usize,
}

/// Uniform top-level verdict summary embedded across audit, review, alignment,
/// attestation, physics, and SRE endpoints.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct GateVerdict {
    /// Canonical policy gate outcome (`pass`, `warn`, `block`).
    pub outcome: GateOutcome,
    /// Optional RLVR-compatible score in basis points (`-10_000..=10_000`).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub score_bps: Option<i32>,
    /// Structured finding counts by severity tier.
    pub findings: GateFindingCounts,
    /// Optional canonical SHA-256 hex digest committing the evaluated artifact/report.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub digest_sha256: Option<String>,
    /// Concise human-readable summary of the gate decision.
    pub summary: String,
}

/// Flattened HTTP response wrapper attaching a canonical top-level [`GateVerdict`]
/// to any domain audit, review, security, or verification report without coupling
/// core domain structs to HTTP presentation.
#[derive(Clone, Debug, Serialize)]
pub struct GatedResponse<T> {
    /// Uniform machine-readable policy gate verdict.
    pub gate: GateVerdict,
    /// Domain-specific report fields flattened at the top level.
    #[serde(flatten)]
    pub body: T,
}

/// Machine-readable discriminated union replacing opaque Rust `Debug` strings for
/// `lupo` policy promotion gate outcomes.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum PromotionGateDto {
    /// Proposal satisfied all sample-size, pass-rate, eligibility, and utility invariants.
    Approved,
    /// Proposal was withheld because an invariant failed.
    Rejected {
        /// Stable snake_case rejection reason identifier.
        reason: PromotionRejectionKind,
        /// Human-readable diagnostic explanation.
        detail: String,
        /// Observed count or basis-point value when applicable.
        #[serde(skip_serializing_if = "Option::is_none")]
        observed: Option<u64>,
        /// Required threshold count or floor when applicable.
        #[serde(skip_serializing_if = "Option::is_none")]
        required: Option<u64>,
    },
}

/// Closed set of structured `lupo` promotion gate rejection reasons.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum PromotionRejectionKind {
    /// No episode records were supplied.
    NoEpisodes,
    /// Too few total verified episodes to justify changing weights.
    InsufficientTotalSamples,
    /// Aggregate verified pass rate fell below the safety floor.
    PassRateBelowFloor,
    /// Projected weighted pass rate under proposed weights fell below the safety floor.
    ProjectedPassRateBelowFloor,
    /// Required per-request route eligibility cohort evidence was missing or invalid.
    MissingEligibilityEvidence,
    /// Proposed weights matched current weights (no-op update).
    NoWeightChange,
    /// Proposed weights would reduce expected Lagrangian utility.
    UtilityRegression,
}

impl From<PromotionGate> for PromotionGateDto {
    fn from(gate: PromotionGate) -> Self {
        match gate {
            PromotionGate::Approved => Self::Approved,
            PromotionGate::Rejected(reason) => match reason {
                RejectionReason::NoEpisodes => Self::Rejected {
                    reason: PromotionRejectionKind::NoEpisodes,
                    detail: "no episodes recorded for policy evaluation".to_owned(),
                    observed: Some(0),
                    required: Some(1),
                },
                RejectionReason::InsufficientTotalSamples { observed, required } => {
                    Self::Rejected {
                        reason: PromotionRejectionKind::InsufficientTotalSamples,
                        detail: format!(
                            "insufficient verified episodes ({observed} observed, {required} required)"
                        ),
                        observed: Some(observed),
                        required: Some(required),
                    }
                }
                RejectionReason::PassRateBelowFloor {
                    observed_bps,
                    floor_bps,
                } => Self::Rejected {
                    reason: PromotionRejectionKind::PassRateBelowFloor,
                    detail: format!(
                        "overall verified pass rate {observed_bps} bps is below safety floor {floor_bps} bps"
                    ),
                    observed: Some(u64::from(observed_bps)),
                    required: Some(u64::from(floor_bps)),
                },
                RejectionReason::ProjectedPassRateBelowFloor {
                    projected_bps,
                    floor_bps,
                } => Self::Rejected {
                    reason: PromotionRejectionKind::ProjectedPassRateBelowFloor,
                    detail: format!(
                        "projected weighted pass rate {projected_bps} bps is below safety floor {floor_bps} bps"
                    ),
                    observed: Some(u64::from(projected_bps)),
                    required: Some(u64::from(floor_bps)),
                },
                RejectionReason::MissingEligibilityEvidence => Self::Rejected {
                    reason: PromotionRejectionKind::MissingEligibilityEvidence,
                    detail: "missing per-request route eligibility cohort evidence".to_owned(),
                    observed: None,
                    required: None,
                },
                RejectionReason::NoWeightChange => Self::Rejected {
                    reason: PromotionRejectionKind::NoWeightChange,
                    detail: "proposed weights match current live weights (no-op)".to_owned(),
                    observed: None,
                    required: None,
                },
                RejectionReason::UtilityRegression => Self::Rejected {
                    reason: PromotionRejectionKind::UtilityRegression,
                    detail: "proposed weights would regress normalized Lagrangian utility"
                        .to_owned(),
                    observed: None,
                    required: None,
                },
            },
        }
    }
}

/// Shared structured `lupo` policy evaluation payload returned uniformly by
/// `POST /v1/optimizer/evaluate`, `POST /v1/rollouts`, and all RLVR campaign endpoints.
#[derive(Clone, Debug, Serialize)]
pub struct PolicyEvaluationDto {
    /// Policy version the proposal was computed against.
    pub base_version: u64,
    /// Candidate next policy version number.
    pub next_version: u64,
    /// Active live policy version after evaluation (equals `next_version` when `applied`).
    pub active_policy_version: u64,
    /// Number of retained episodes analyzed.
    pub episodes_analyzed: u64,
    /// Aggregate verified pass rate across analyzed episodes in basis points (`0..=10_000`).
    pub overall_pass_rate_bps: u32,
    /// `true` iff `gate` is [`PromotionGateDto::Approved`].
    pub approved: bool,
    /// `true` iff the approved proposal was promoted into live routing state.
    pub applied: bool,
    /// Typed machine-readable promotion gate verdict and structured rejection metadata.
    pub gate: PromotionGateDto,
    /// Per-route arm statistics computed over analyzed episodes.
    pub arm_stats: Vec<RouteArmStatsDto>,
    /// Per-task-group `ExactSum64` GRPO/RLOO advantage summaries.
    pub groups: Vec<DetailedGroupAdvantageDto>,
    /// Proposed or applied per-route weight deltas.
    pub weight_deltas: Vec<WeightDeltaDto>,
}

impl From<OptimizerEvaluation> for PolicyEvaluationDto {
    fn from(eval: OptimizerEvaluation) -> Self {
        let approved = eval.proposal.gate == PromotionGate::Approved;
        let gate = PromotionGateDto::from(eval.proposal.gate);
        Self {
            base_version: eval.proposal.base_version.get(),
            next_version: eval.proposal.next_version.get(),
            active_policy_version: eval.active_policy_version.get(),
            episodes_analyzed: eval.proposal.episodes_analyzed,
            overall_pass_rate_bps: eval.proposal.overall_pass_rate_bps,
            approved,
            applied: eval.applied,
            gate,
            arm_stats: eval
                .proposal
                .arm_stats
                .into_iter()
                .map(|s| RouteArmStatsDto {
                    route_id: s.route_id.as_str().to_owned(),
                    episodes: s.episodes,
                    verified_episodes: s.verified_episodes,
                    verified_passes: s.verified_passes,
                    mean_reward: s.mean_reward,
                    mean_cost_micro_usd: (s.total_cost_micro_usd / u128::from(s.episodes.max(1)))
                        as u64,
                })
                .collect(),
            groups: eval.groups.into_iter().map(detailed_group_dto).collect(),
            weight_deltas: eval
                .proposal
                .weight_deltas
                .into_iter()
                .map(|d| WeightDeltaDto {
                    route_id: d.route_id.as_str().to_owned(),
                    old_weight: d.old_weight,
                    new_weight: d.new_weight,
                })
                .collect(),
        }
    }
}

/// Canonical policy mutation response returned by `POST /v1/routes`,
/// `PATCH /v1/routes/{route_id}`, and `POST /v1/optimizer/rollback`.
///
/// Uses `policy_version` consistently with `/healthz`, `/v1/metrics`, `/v1/policy`,
/// and `/v1/routes` while keeping on-disk `PolicyHistoryRecord` format untouched.
#[derive(Clone, Debug, Serialize)]
pub struct PolicyMutationResponse {
    /// New active monotonic routing policy version (`>= 1`).
    pub policy_version: u64,
    /// Committed WAL offset observed when this version took effect.
    pub committed_offset: u64,
    /// Audit reason recorded in `policy.history.jsonl`.
    pub reason: String,
    /// Exact ordered route targets for this active policy version.
    pub targets: Vec<PolicyRouteSnapshot>,
    /// Previous policy history entry SHA-256 hex digest.
    pub prev_sha256: String,
    /// Canonical SHA-256 hex digest committing this policy history entry.
    pub entry_sha256: String,
}

impl From<PolicyHistoryRecord> for PolicyMutationResponse {
    fn from(rec: PolicyHistoryRecord) -> Self {
        Self {
            policy_version: rec.version,
            committed_offset: rec.committed_offset,
            reason: rec.reason,
            targets: rec.targets,
            prev_sha256: rec.prev_sha256,
            entry_sha256: rec.entry_sha256,
        }
    }
}
