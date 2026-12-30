//! Configuration, event, error, request, and report types for [`super::ServicePipeline`].

use std::collections::BTreeMap;
use std::fmt;
use std::path::PathBuf;

use crate::lupum_plugin::LicensePolicy;
use hce::WorkBudget;
use loopem::{AutopilotConfig, AutopilotError, AutopilotState, TurnRouteError};
use loup::{
    CoreIncarnation, DualLaneCredits, EpisodeId, EpisodeRecord, HysteresisWatermarks, ModelMessage,
    Offset, PartitionConfig, PartitionError, PartitionId, PartitionMetrics, PolicyVersion,
    RequestId, RouteTarget, RoutingError, SessionId, StorageError, Tick, ValidatedName,
};
use lupe::ExecutorError;
use lupo::{GroupAdvantageReport, OptimizerConfig, OptimizerError, PolicyUpdateProposal};
use serde::{Deserialize, Serialize};

use super::circuit::{CircuitBreakerConfig, CircuitState};
use crate::ethos::{DEFAULT_MAX_ETHOS_DEEDS, EthicalPosition, TextMisalignmentAudit};
use crate::helena::{
    AudioSignalSpec, HelenaAudioEvaluation, NotificationEventKind, NotificationSeverity,
};
use crate::marcellus::{
    CircuitRefinementReport, MarcellusDesignEvaluation, MarcellusDesignSubmission,
};
use crate::mary::{MaryPredictionSubmission, MaryVisionEvaluation};
use crate::plethos::PlethosConfig;
use crate::polis::{
    DEFAULT_MAX_POLIS_FACTS, DEFAULT_POLIS_REPLICA_ID, PolisCharterPolicy, PolisFactRecord,
    PolisGovernanceReport, PolisLedgerError,
};
use crate::provider::{ProviderError, ToolCall};
use crate::verifier::InlineVerifierSpec;
use crate::wolfgang::{PolicyGrant, SecurityReport, WolfgangConfig, WolfgangConfigError};

/// Configuration for the gateway's bounded, hash-chained [`crate::polis::PolisLedger`].
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PolisConfig {
    /// Immutable ledger identifier reported in Atlas projections and governance receipts.
    #[serde(default = "default_polis_ledger_id")]
    pub ledger_id: String,
    /// Local replica identifier stamped onto causal dots `(origin_replica, origin_seq)`.
    #[serde(default = "default_polis_replica_id")]
    pub replica_id: String,
    /// Hard upper bound on immutable facts retained in memory.
    #[serde(default = "default_polis_max_facts")]
    pub max_facts: usize,
    /// Pre-seed demonstration cross-repository threads and charters on fresh startup.
    #[serde(default)]
    pub seed_demo_threads: bool,
    /// Optional durable NDJSON journal file path for crash-safe hash-chain persistence.
    #[serde(default)]
    pub journal_path: Option<PathBuf>,
    /// Declarative Polis charter policies enforced at runtime across routing and dispatch.
    #[serde(default)]
    pub charters: Vec<PolisCharterPolicy>,
}

fn default_polis_ledger_id() -> String {
    String::from("lupum-polis-main")
}
fn default_polis_replica_id() -> String {
    String::from(DEFAULT_POLIS_REPLICA_ID)
}
const fn default_polis_max_facts() -> usize {
    DEFAULT_MAX_POLIS_FACTS
}

impl Default for PolisConfig {
    fn default() -> Self {
        Self {
            ledger_id: default_polis_ledger_id(),
            replica_id: default_polis_replica_id(),
            max_facts: default_polis_max_facts(),
            seed_demo_threads: false,
            journal_path: None,
            charters: Vec::new(),
        }
    }
}

/// Configuration for the gateway's bounded, tamper-evident [`crate::ethos::EthosAuditLedger`].
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct EthosConfig {
    /// Immutable ledger identifier committed into SHA-256 deed seals.
    #[serde(default = "default_ethos_ledger_id")]
    pub ledger_id: String,
    /// Hard upper bound on sealed decision deeds retained in memory.
    #[serde(default = "default_ethos_max_deeds")]
    pub max_deeds: usize,
    /// Pre-seed demonstration decision deeds on fresh startup.
    #[serde(default)]
    pub seed_demo_deeds: bool,
    /// Optional durable NDJSON journal path for crash-safe SHA-256 audit chain persistence.
    #[serde(default)]
    pub journal_path: Option<PathBuf>,
}

fn default_ethos_ledger_id() -> String {
    String::from("lupum-ethos-main")
}
const fn default_ethos_max_deeds() -> usize {
    DEFAULT_MAX_ETHOS_DEEDS
}

impl Default for EthosConfig {
    fn default() -> Self {
        Self {
            ledger_id: default_ethos_ledger_id(),
            max_deeds: default_ethos_max_deeds(),
            seed_demo_deeds: false,
            journal_path: None,
        }
    }
}

/// Bounded gateway configuration establishing resource limits upfront.
#[derive(Clone)]
pub struct GatewayConfig {
    /// Partition configuration passed to [`loup::PartitionCore`].
    pub partition: PartitionConfig,
    /// Optional explicit non-zero core incarnation ID separating concurrent failover contenders.
    /// When `None`, each constructed [`super::ServicePipeline`] mints a fresh non-zero incarnation.
    pub core_incarnation: Option<CoreIncarnation>,
    /// Maximum number of RLVR [`EpisodeRecord`]s retained in memory for analysis/export.
    pub max_retained_episodes: usize,
    /// Broadcast channel capacity for live SSE monitoring subscribers.
    pub telemetry_channel_capacity: usize,
    /// Default pre-commit work budget enforced per routed message by `lupe`.
    pub per_request_work_budget: WorkBudget,
    /// RLVR policy optimizer configuration passed to `lupo`.
    pub optimizer: OptimizerConfig,
    /// Maximum HTTP request body size accepted at the `axum` boundary (bytes).
    pub max_http_body_bytes: usize,
    /// Optional `wolfgang` cybersecurity policy (masking, prompt-injection heuristics, exploit scan).
    pub wolfgang: Option<WolfgangConfig>,
    /// Polis coordination ledger configuration.
    pub polis: PolisConfig,
    /// Ethos decision-auditing and misalignment ledger configuration.
    pub ethos: EthosConfig,
    /// Plethos capability-gated archive and slim S3 object store configuration.
    pub plethos: PlethosConfig,
    /// Optional HMAC-SHA256 attestation signing key (falls back to `LUPUM_ATTEST_KEY` env var;
    /// fails closed if neither is configured). Redacted in `Debug` output.
    pub attest_signing_key: Option<Vec<u8>>,
    /// Optional HTTP bearer token protecting `/v1/*` routes (falls back to `LUPUM_API_TOKEN`
    /// env var when unset; disabled when neither is configured). Redacted in `Debug` output.
    pub api_bearer_token: Option<String>,
    /// Adaptive per-route circuit breaker and rolling latency window settings.
    pub circuit_breaker: CircuitBreakerConfig,
    /// License tier boundary enforced when registering capability plugins (defaults to
    /// [`LicensePolicy::permissive_only`]).
    pub plugin_license_policy: LicensePolicy,
    /// Optional host-level [`PolicyGrant`] attenuated onto every registered capability plugin.
    /// When `None`, defaults to [`super::default_plugin_host_grant`].
    pub plugin_host_grant: Option<PolicyGrant>,
    /// Maximum concurrent blocking plugin invocations admitted by
    /// [`super::ServicePipeline::invoke_plugin_async`] (validated within
    /// `1..=tokio::sync::Semaphore::MAX_PERMITS`, default `16`).
    pub max_concurrent_plugin_calls: usize,
}

impl fmt::Debug for GatewayConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GatewayConfig")
            .field("partition", &self.partition)
            .field("core_incarnation", &self.core_incarnation)
            .field("max_retained_episodes", &self.max_retained_episodes)
            .field(
                "telemetry_channel_capacity",
                &self.telemetry_channel_capacity,
            )
            .field("per_request_work_budget", &self.per_request_work_budget)
            .field("optimizer", &self.optimizer)
            .field("max_http_body_bytes", &self.max_http_body_bytes)
            .field("wolfgang", &self.wolfgang)
            .field("polis", &self.polis)
            .field("ethos", &self.ethos)
            .field("plethos", &self.plethos)
            .field(
                "attest_signing_key",
                &self.attest_signing_key.as_ref().map(|_| "<redacted>"),
            )
            .field(
                "api_bearer_token",
                &self.api_bearer_token.as_ref().map(|_| "<redacted>"),
            )
            .field("circuit_breaker", &self.circuit_breaker)
            .field("plugin_license_policy", &self.plugin_license_policy)
            .field("plugin_host_grant", &self.plugin_host_grant)
            .field(
                "max_concurrent_plugin_calls",
                &self.max_concurrent_plugin_calls,
            )
            .finish()
    }
}

impl Default for GatewayConfig {
    fn default() -> Self {
        Self {
            partition: PartitionConfig {
                partition: PartitionId(0),
                max_record_bytes: 256 * 1024,
                dedup_window_capacity: 1_024,
                max_dedup_sessions: 4_096,
                watermarks: HysteresisWatermarks::new(8, 32).expect("valid default watermarks"),
                default_credits: DualLaneCredits::new(64, 16).expect("valid default credits"),
                max_subscribers: 1_024,
            },
            core_incarnation: None,
            max_retained_episodes: 4_096,
            telemetry_channel_capacity: 256,
            per_request_work_budget: WorkBudget::new(65_536, 16, 16),
            optimizer: OptimizerConfig::default(),
            max_http_body_bytes: 512 * 1024,
            wolfgang: None,
            polis: PolisConfig::default(),
            ethos: EthosConfig::default(),
            plethos: PlethosConfig::default(),
            attest_signing_key: None,
            api_bearer_token: None,
            circuit_breaker: CircuitBreakerConfig::default(),
            plugin_license_policy: LicensePolicy::permissive_only(),
            plugin_host_grant: None,
            max_concurrent_plugin_calls: super::DEFAULT_MAX_CONCURRENT_PLUGIN_CALLS,
        }
    }
}

/// Structured event published to live SSE monitoring streams (`GET /v1/stream`).
#[derive(Clone, Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum PipelineEvent {
    /// Routed turn completed, verified, and recorded as an RLVR episode.
    EpisodeRecorded {
        /// Assigned episode ID.
        episode_id: u64,
        /// Durable log offset.
        log_offset: u64,
        /// Session identifier.
        session_id: u64,
        /// Route that served the completion.
        route_id: String,
        /// Model name.
        model: String,
        /// Policy version active when routed.
        policy_version: u64,
        /// Whether all verifiers passed.
        verified_pass: bool,
        /// Mean verifier score in basis points.
        mean_score_bps: i32,
        /// Total prompt + completion tokens.
        total_tokens: u64,
        /// Billed micro-USD cost estimate.
        cost_micro_usd: u64,
        /// Total logical work billed.
        total_work: u64,
        /// Optional `wolves::spoor` information-flow trail recorded for the episode.
        #[serde(skip_serializing_if = "Option::is_none")]
        spoor_trail: Option<crate::tools::AgentSpoorSnapshot>,
        /// Number of upward `wolves::spoor` trail rises observed during the episode.
        #[serde(skip_serializing_if = "Option::is_none")]
        spoor_rises: Option<u32>,
    },
    /// A `wolves::spoor` information-flow policy denied a request, tool call, or session turn.
    SpoorFlowDenied {
        /// Gateway surface that enforced the denial (`messages`, `rollouts`, `autopilot`, `agent`, `mcp`).
        surface: String,
        /// Originating session identifier when the denied operation belongs to a session.
        #[serde(skip_serializing_if = "Option::is_none")]
        session_id: Option<u64>,
        /// Effective `wolves::spoor` trail that failed admissibility.
        spoor_trail: crate::tools::AgentSpoorSnapshot,
        /// Redacted, bounded summary of why the flow was denied.
        detail: String,
    },
    /// `lupo` promoted a new safety-gated routing policy version.
    PolicyPromoted {
        /// Previous version.
        from_version: u64,
        /// New active version.
        to_version: u64,
        /// Overall pass rate in basis points that qualified promotion.
        overall_pass_rate_bps: u32,
    },
    /// `loopem` closed-loop autopilot run reached a terminal state.
    AutopilotFinished {
        /// Originating session identifier.
        session_id: u64,
        /// Turns executed.
        turns_executed: u32,
        /// Terminal status string (`completed` or halt reason).
        status: String,
    },
    /// `helena` synthesized a verified acoustic notification for a conflict, alert,
    /// policy promotion, or non-warning user-interaction-needed event.
    AcousticNotification {
        /// Monotonic notification identifier.
        notification_id: u64,
        /// Acoustic notification event kind.
        event_kind: NotificationEventKind,
        /// Severity tier (`conflict`, `critical`, `interaction_needed`, `info`).
        severity: NotificationSeverity,
        /// Originating subsystem or model identifier.
        source: String,
        /// Human-readable notification summary.
        detail: String,
        /// Active sound profile label or model-configured preset.
        profile_label: String,
        /// True iff a model or operator customized the sound away from the default profile.
        model_customized: bool,
        /// SHA-256 digest of the synthesized RIFF/WAVE PCM-16 bytes.
        waveform_sha256: String,
    },
}

/// Lifecycle stage at which an optimistic-concurrency routing-policy conflict occurred.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PolicyConflictStage {
    /// Detected before any billable provider call or durable episode commit occurred;
    /// callers may refresh the live policy version and retry safely.
    Preflight,
    /// Detected after provider execution and durable episode commits completed;
    /// replaying the original request would duplicate billable work, so callers must
    /// refresh policy state and apply promotion separately via `POST /v1/optimizer/evaluate`.
    PostExecutionPromotion,
}

/// Maximum structured billing or unsettled-attempt receipts carried on a single
/// [`PipelineError::BatchPartialFailure`] to keep error envelopes strictly bounded.
pub const MAX_BATCH_BILLING_RECEIPTS: usize = 16;

/// Confirmed provider-billing receipt captured for one failed worker inside a partial batch.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BatchBilledReceipt {
    /// Session identifier billed upstream.
    pub session: SessionId,
    /// Specific request identifier billed upstream.
    pub request_id: RequestId,
    /// Confirmed provider-measured tokens billed.
    pub billed_tokens: u64,
    /// Confirmed provider-measured micro-USD cost billed.
    pub billed_cost_micro_usd: u64,
}

/// Unsettled or unmeasured post-dispatch attempt coordinates captured for one failed batch worker.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BatchUnsettledAttempt {
    /// Session identifier associated with the unsettled or unmeasured provider attempt.
    pub session: SessionId,
    /// Specific request identifier whose durable commit failed.
    pub request_id: RequestId,
    /// Durable non-repeating reconciliation attempt ID when an autopilot kernel is retained.
    pub attempt_id: Option<String>,
}

/// Typed pipeline domain errors mapped cleanly at the `axum` outer boundary.
#[derive(Debug)]
pub enum PipelineError {
    /// Deterministic partition invariant violation (dedup floor, lease, payload size, etc.).
    Partition(PartitionError),
    /// Storage backend error (`(S1)-(S5)` contract violation or I/O failure).
    Storage(StorageError),
    /// Deterministic model routing error.
    Routing(RoutingError),
    /// Autopilot single-attempt turn routing error.
    TurnRouting(TurnRouteError),
    /// Pre-commit executor (`lupe`) refusal or protocol mismatch.
    Executor(ExecutorError),
    /// Pre-commit work budget refused execution before dispatching to model provider.
    BudgetExceeded(hce::BudgetExceeded),
    /// Pre-commit hold-and-settle peak reservation exceeded remaining total work.
    PeakWorkRefused {
        /// Step's checked `BlockSignature::peak()` requirement.
        required_peak: u64,
        /// Remaining total work across `(read_words, rounds, actions)`.
        remaining_total_work: u64,
    },
    /// Upstream model provider transport error.
    Provider(ProviderError),
    /// RLVR optimizer (`lupo`) error.
    Optimizer(OptimizerError),
    /// Closed-loop autopilot (`loopem`) error.
    Autopilot(AutopilotError),
    /// Another concurrent request with the same `(session, request_id)` is currently in flight.
    DuplicateInFlight {
        /// Session identifier.
        session: SessionId,
        /// Request identifier currently executing.
        request_id: RequestId,
    },
    /// Request already committed at `offset`, but its response body was evicted from the cache.
    DuplicateEpisodeEvicted {
        /// Durable log offset where the request originally committed.
        offset: Offset,
    },
    /// Invalid `wolfgang` cybersecurity configuration.
    WolfgangConfig(WolfgangConfigError),
    /// Request refused at ingress by `wolfgang` cybersecurity policy before provider dispatch.
    SecurityBlocked(SecurityReport),
    /// Upstream provider executed and emitted tool-call arguments refused by `wolfgang` policy.
    PostDispatchSecurityBlocked {
        /// Session identifier of the already-dispatched attempt.
        session: SessionId,
        /// Request identifier of the already-dispatched attempt.
        request_id: RequestId,
        /// Provider-measured total tokens consumed before Wolfgang rejected tool arguments, when
        /// upstream usage was confirmed and representable.
        billed_tokens: Option<u64>,
        /// Provider-measured micro-USD cost consumed before Wolfgang rejected tool arguments.
        billed_cost_micro_usd: Option<u64>,
        /// Redacted Wolfgang security report for the blocked tool arguments.
        report: SecurityReport,
    },
    /// Polis coordination ledger validation or capacity error.
    Polis(PolisLedgerError),
    /// Polis data-governance policy refused an inquiry dispatch before routing.
    GovernanceRefused(PolisGovernanceReport),
    /// Request was cooperatively cancelled via `hce::CancellationToken` before commit.
    Cancelled {
        /// Provider-measured tokens consumed prior to cancellation (`0` if cancelled pre-dispatch).
        billed_tokens: u64,
        /// Provider-measured micro-USD cost consumed prior to cancellation.
        billed_cost_micro_usd: u64,
    },
    /// Caller supplied invalid input parameters (mapped to HTTP 400).
    InvalidInput(String),
    /// Requested resource (episode, route, policy version) was not found (mapped to HTTP 404).
    NotFound(String),
    /// Optimistic concurrency conflict on a routing policy mutation (mapped to HTTP 409).
    PolicyVersionConflict {
        /// Policy version expected by the caller (`expected_policy_version` or `If-Match`).
        expected: u64,
        /// Current live policy version held by the gateway.
        current: u64,
        /// Whether the conflict occurred before execution (`Preflight`) or after billable
        /// episodes were already committed (`PostExecutionPromotion`).
        stage: PolicyConflictStage,
        /// Number of episodes already durably committed before the conflict was detected.
        episodes_committed: usize,
    },
    /// Too many unsettled autopilot billing sessions are already retained awaiting reconciliation.
    PendingBillingCapacityReached {
        /// Current retained plus active autopilot count.
        active: usize,
        /// Configured upper bound.
        limit: usize,
    },
    /// Too many ordinary sessions are retaining unresolved post-dispatch request-ID coordinates
    /// in the session request allocator without covering durable commits.
    UnsettledSessionCapacityReached {
        /// Current retained unsettled plus fresh in-flight session count.
        active: usize,
        /// Configured upper bound.
        limit: usize,
    },
    /// A post-dispatch failure left an autopilot attempt with unsettled billing that requires
    /// reconciliation via `reconcile_autopilot_spend(session, request_id, attempt_id, ...)`.
    UnsettledDispatch {
        /// Session identifier holding the retained unsettled kernel.
        session: SessionId,
        /// Specific attempt request ID requiring billing reconciliation.
        request_id: RequestId,
        /// Durable, non-repeating attempt identifier bound to the partition fencing epoch and
        /// lease generation so delayed receipts from prior restarts cannot settle a fresh attempt.
        attempt_id: String,
        /// Concise redacted cause of the post-dispatch failure.
        detail: String,
    },
    /// Supplied billing reconciliation `attempt_id` does not match the live unsettled attempt
    /// (for example, a delayed receipt from an earlier WAL epoch or lease generation).
    StaleReconcileAttempt {
        /// Session identifier supplied to reconciliation.
        session: SessionId,
        /// Request identifier supplied to reconciliation.
        request_id: RequestId,
    },
    /// A post-dispatch storage or commit failure occurred on an ordinary (non-autopilot) request
    /// after the upstream provider completed with unmeasured or unrepresentable usage; no autopilot
    /// billing kernel is retained for this request, and automatic replay with a fresh request ID
    /// could duplicate billable spend.
    UnmeasuredDispatchFailed {
        /// Session identifier associated with the unmeasured provider call.
        session: SessionId,
        /// Specific attempt request ID whose durable commit failed.
        request_id: RequestId,
        /// Concise redacted cause of the post-dispatch failure.
        detail: String,
    },
    /// A post-dispatch storage or commit failure occurred AFTER the upstream provider returned
    /// confirmed measured billing; the session has been settled and released, so automatic
    /// replay with a fresh request ID would duplicate billable provider spend.
    BilledDispatchFailed {
        /// Session identifier that was billed.
        session: SessionId,
        /// Specific attempt request ID that was billed upstream.
        request_id: RequestId,
        /// Confirmed provider-measured tokens billed for this attempt.
        billed_tokens: u64,
        /// Confirmed provider-measured micro-USD billed for this attempt.
        billed_cost_micro_usd: u64,
        /// Exact cumulative tokens billed across the session through this failed attempt.
        session_total_tokens_exact: u128,
        /// Exact cumulative micro-USD cost billed across the session through this failed attempt.
        session_total_cost_micro_usd_exact: u128,
        /// Concise redacted cause of the post-dispatch failure.
        detail: String,
    },
    /// An explicit request coordinate falls at or below a compacted post-dispatch failure floor
    /// whose detailed billing receipt was evicted; redispatch is refused without asserting prior
    /// billing for this specific coordinate or fabricating spend totals.
    FailureReceiptCompacted {
        /// Session identifier of the rejected request.
        session: SessionId,
        /// Request identifier that fell at or below `compacted_through`.
        request_id: RequestId,
        /// Highest request identifier compacted into the non-redispatch floor for `session`.
        compacted_through: RequestId,
    },
    /// A multi-episode batch operation (rollouts, eval suite, or domain RLVR campaign) failed
    /// after committing at least one episode or starting concurrent provider dispatches whose
    /// billing cannot be safely replayed automatically.
    BatchPartialFailure {
        /// Number of episodes already durably committed before the batch aborted.
        episodes_committed: usize,
        /// Whether additional sibling tasks had started provider/execution work.
        sibling_dispatches_started: bool,
        /// Bounded list of confirmed provider-billing receipts across all failing workers.
        billed_attempts: Vec<BatchBilledReceipt>,
        /// Bounded list of unsettled or unmeasured attempt coordinates across all failing workers.
        unsettled_attempts: Vec<BatchUnsettledAttempt>,
        /// Count of additional failing-worker billing/unsettled receipts omitted after reaching
        /// [`MAX_BATCH_BILLING_RECEIPTS`].
        additional_billing_failures_omitted: usize,
        /// Underlying redacted failure cause.
        cause: Box<PipelineError>,
    },
    /// A standalone autopilot run or resume failed after already committing turns, accruing
    /// measured spend, or retaining unsettled billing attempts on `session`.
    AutopilotPartialFailure {
        /// Autopilot session identifier.
        session: SessionId,
        /// Total turns executed prior to the abort.
        turns_executed: u32,
        /// Ordered episode IDs durably committed prior to the abort.
        episode_ids: Vec<EpisodeId>,
        /// Whether all billable attempts for this session have settled.
        billing_settled: bool,
        /// Whether the exclusive session reservation has been released.
        session_released: bool,
        /// Exact cumulative tokens accounted across the session prior to the abort.
        total_tokens_exact: u128,
        /// Exact cumulative micro-USD cost accounted across the session prior to the abort.
        total_cost_micro_usd_exact: u128,
        /// Pending reconciliation attempt IDs keyed by request ID if any attempt remains unsettled.
        pending_billing_attempt_ids: BTreeMap<u64, String>,
        /// Underlying redacted failure cause.
        cause: Box<PipelineError>,
    },
    /// Information-flow (`wolves::spoor`) trust-boundary rules forbade every route eligible for
    /// this request (for example, `Restricted` content or unmasked `Confidential` content when
    /// only `Reach::External` providers match the route hint).
    SpoorFlowDenied {
        /// Session/turn spoor label at the time dispatch was refused.
        trail: crate::tools::AgentSpoorSnapshot,
        /// Concise redacted explanation of why dispatch was refused.
        detail: String,
    },
    /// Internal serialization or state error.
    Internal(String),
}

impl From<PartitionError> for PipelineError {
    fn from(value: PartitionError) -> Self {
        Self::Partition(value)
    }
}
impl From<StorageError> for PipelineError {
    fn from(value: StorageError) -> Self {
        Self::Storage(value)
    }
}
impl From<RoutingError> for PipelineError {
    fn from(value: RoutingError) -> Self {
        Self::Routing(value)
    }
}
impl From<TurnRouteError> for PipelineError {
    fn from(value: TurnRouteError) -> Self {
        Self::TurnRouting(value)
    }
}
impl From<ExecutorError> for PipelineError {
    fn from(value: ExecutorError) -> Self {
        Self::Executor(value)
    }
}
impl From<ProviderError> for PipelineError {
    fn from(value: ProviderError) -> Self {
        Self::Provider(value)
    }
}
impl From<OptimizerError> for PipelineError {
    fn from(value: OptimizerError) -> Self {
        Self::Optimizer(value)
    }
}
impl From<AutopilotError> for PipelineError {
    fn from(value: AutopilotError) -> Self {
        Self::Autopilot(value)
    }
}
impl From<WolfgangConfigError> for PipelineError {
    fn from(value: WolfgangConfigError) -> Self {
        Self::WolfgangConfig(value)
    }
}
impl From<PolisLedgerError> for PipelineError {
    fn from(value: PolisLedgerError) -> Self {
        Self::Polis(value)
    }
}

impl fmt::Display for PipelineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Partition(err) => err.fmt(f),
            Self::Storage(err) => err.fmt(f),
            Self::Routing(err) => err.fmt(f),
            Self::TurnRouting(err) => err.fmt(f),
            Self::Executor(err) => err.fmt(f),
            Self::BudgetExceeded(err) => err.fmt(f),
            Self::PeakWorkRefused {
                required_peak,
                remaining_total_work,
            } => write!(
                f,
                "pre-commit peak work {required_peak} exceeds remaining total work {remaining_total_work}"
            ),
            Self::Provider(err) => err.fmt(f),
            Self::Optimizer(err) => err.fmt(f),
            Self::Autopilot(err) => err.fmt(f),
            Self::DuplicateInFlight {
                session,
                request_id,
            } => write!(
                f,
                "request ({session}, {request_id}) is already executing in flight"
            ),
            Self::DuplicateEpisodeEvicted { offset } => write!(
                f,
                "duplicate request already committed at offset {offset}; cached episode evicted"
            ),
            Self::WolfgangConfig(err) => err.fmt(f),
            Self::SecurityBlocked(report) => write!(
                f,
                "request blocked by wolfgang security policy ({})",
                report.redacted_summary()
            ),
            Self::PostDispatchSecurityBlocked {
                session,
                request_id,
                billed_tokens: Some(tokens),
                billed_cost_micro_usd: Some(cost),
                report,
            } => write!(
                f,
                "post-dispatch tool arguments for ({session}, {request_id}) blocked by wolfgang security policy after billing {tokens} tokens ({cost} micro-USD) ({})",
                report.redacted_summary()
            ),
            Self::PostDispatchSecurityBlocked {
                session,
                request_id,
                report,
                ..
            } => write!(
                f,
                "post-dispatch tool arguments for ({session}, {request_id}) blocked by wolfgang security policy after unmeasured provider dispatch ({})",
                report.redacted_summary()
            ),
            Self::Polis(err) => err.fmt(f),
            Self::GovernanceRefused(report) => write!(
                f,
                "polis governance refused inquiry dispatch (receipt={})",
                report.governance_receipt_sha256
            ),
            Self::SpoorFlowDenied { trail, detail } => write!(
                f,
                "spoor flow denied ({}, {}): {detail}",
                trail.confidentiality_str(),
                trail.integrity.as_str()
            ),
            Self::Cancelled {
                billed_tokens,
                billed_cost_micro_usd,
            } => write!(
                f,
                "request cancelled (billed_tokens={billed_tokens}, billed_cost_micro_usd={billed_cost_micro_usd})"
            ),
            Self::InvalidInput(msg) => f.write_str(msg),
            Self::NotFound(msg) => f.write_str(msg),
            Self::PolicyVersionConflict {
                expected,
                current,
                stage: PolicyConflictStage::Preflight,
                ..
            } => write!(
                f,
                "policy version conflict: expected v{expected}, current live policy is v{current}"
            ),
            Self::PolicyVersionConflict {
                expected,
                current,
                stage: PolicyConflictStage::PostExecutionPromotion,
                episodes_committed,
            } => write!(
                f,
                "post-execution policy version conflict after committing {episodes_committed} episode(s): expected v{expected}, current live policy is v{current}"
            ),
            Self::PendingBillingCapacityReached { active, limit } => write!(
                f,
                "unsettled autopilot billing capacity reached ({active}/{limit}); reconcile pending sessions first"
            ),
            Self::UnsettledSessionCapacityReached { active, limit } => write!(
                f,
                "unsettled session allocator capacity reached ({active}/{limit}); commit on an existing session or retire older unsettled sessions"
            ),
            Self::UnsettledDispatch {
                session,
                request_id,
                attempt_id,
                detail,
            } => write!(
                f,
                "post-dispatch failure left session {} request {} (attempt_id={attempt_id}) with unsettled billing: {detail}",
                session.get(),
                request_id.get()
            ),
            Self::StaleReconcileAttempt {
                session,
                request_id,
            } => write!(
                f,
                "reconciliation attempt_id does not match live unsettled attempt ({}, {})",
                session.get(),
                request_id.get()
            ),
            Self::UnmeasuredDispatchFailed {
                session,
                request_id,
                detail,
            } => write!(
                f,
                "post-dispatch failure after unmeasured provider call on session {} request {}: {detail}",
                session.get(),
                request_id.get()
            ),
            Self::BilledDispatchFailed {
                session,
                request_id,
                billed_tokens,
                billed_cost_micro_usd,
                detail,
                ..
            } => write!(
                f,
                "post-dispatch failure after provider billed session {} request {} (tokens={billed_tokens}, cost_micro_usd={billed_cost_micro_usd}): {detail}",
                session.get(),
                request_id.get()
            ),
            Self::FailureReceiptCompacted {
                session,
                request_id,
                compacted_through,
            } => write!(
                f,
                "request coordinate ({}, {}) is at or below compacted post-dispatch failure floor {}; refusing redispatch because detailed receipt is unavailable",
                session.get(),
                request_id.get(),
                compacted_through.get()
            ),
            Self::BatchPartialFailure {
                episodes_committed,
                sibling_dispatches_started,
                cause,
                ..
            } => write!(
                f,
                "batch partially failed after committing {episodes_committed} episode(s) (sibling_dispatches_started={sibling_dispatches_started}): {cause}"
            ),
            Self::AutopilotPartialFailure {
                session,
                turns_executed,
                total_tokens_exact,
                total_cost_micro_usd_exact,
                cause,
                ..
            } => write!(
                f,
                "autopilot session {} partially failed after {turns_executed} turn(s) (total_tokens={total_tokens_exact}, total_cost_micro_usd={total_cost_micro_usd_exact}): {cause}",
                session.get()
            ),
            Self::Internal(msg) => f.write_str(msg),
        }
    }
}

impl std::error::Error for PipelineError {}

impl PipelineError {
    /// Constructs a [`Self::BatchPartialFailure`] from a single failing step while preserving
    /// any structured billing or unsettled-attempt coordinates carried by `cause`.
    pub(crate) fn batch_partial_from_cause(
        episodes_committed: usize,
        sibling_dispatches_started: bool,
        cause: PipelineError,
    ) -> Self {
        let mut billed_attempts = Vec::new();
        let mut unsettled_attempts = Vec::new();
        let mut additional_billing_failures_omitted = 0usize;
        Self::collect_batch_billing_evidence(
            &cause,
            &mut billed_attempts,
            &mut unsettled_attempts,
            &mut additional_billing_failures_omitted,
        );
        Self::BatchPartialFailure {
            episodes_committed,
            sibling_dispatches_started,
            billed_attempts,
            unsettled_attempts,
            additional_billing_failures_omitted,
            cause: Box::new(cause),
        }
    }

    /// Extracts bounded structured billing receipts and unsettled-attempt coordinates from a
    /// failing worker error into shared batch accumulators.
    pub(crate) fn collect_batch_billing_evidence(
        err: &PipelineError,
        billed_attempts: &mut Vec<BatchBilledReceipt>,
        unsettled_attempts: &mut Vec<BatchUnsettledAttempt>,
        omitted: &mut usize,
    ) {
        match err {
            Self::BilledDispatchFailed {
                session,
                request_id,
                billed_tokens,
                billed_cost_micro_usd,
                ..
            } => {
                if billed_attempts.len() < MAX_BATCH_BILLING_RECEIPTS {
                    billed_attempts.push(BatchBilledReceipt {
                        session: *session,
                        request_id: *request_id,
                        billed_tokens: *billed_tokens,
                        billed_cost_micro_usd: *billed_cost_micro_usd,
                    });
                } else {
                    *omitted = omitted.saturating_add(1);
                }
            }
            Self::UnsettledDispatch {
                session,
                request_id,
                attempt_id,
                ..
            } => {
                if unsettled_attempts.len() < MAX_BATCH_BILLING_RECEIPTS {
                    unsettled_attempts.push(BatchUnsettledAttempt {
                        session: *session,
                        request_id: *request_id,
                        attempt_id: Some(attempt_id.clone()),
                    });
                } else {
                    *omitted = omitted.saturating_add(1);
                }
            }
            Self::UnmeasuredDispatchFailed {
                session,
                request_id,
                ..
            } => {
                if unsettled_attempts.len() < MAX_BATCH_BILLING_RECEIPTS {
                    unsettled_attempts.push(BatchUnsettledAttempt {
                        session: *session,
                        request_id: *request_id,
                        attempt_id: None,
                    });
                } else {
                    *omitted = omitted.saturating_add(1);
                }
            }
            Self::PostDispatchSecurityBlocked {
                session,
                request_id,
                billed_tokens,
                billed_cost_micro_usd,
                ..
            } => {
                if let (Some(tokens), Some(cost)) = (billed_tokens, billed_cost_micro_usd) {
                    if billed_attempts.len() < MAX_BATCH_BILLING_RECEIPTS {
                        billed_attempts.push(BatchBilledReceipt {
                            session: *session,
                            request_id: *request_id,
                            billed_tokens: *tokens,
                            billed_cost_micro_usd: *cost,
                        });
                    } else {
                        *omitted = omitted.saturating_add(1);
                    }
                } else if unsettled_attempts.len() < MAX_BATCH_BILLING_RECEIPTS {
                    unsettled_attempts.push(BatchUnsettledAttempt {
                        session: *session,
                        request_id: *request_id,
                        attempt_id: None,
                    });
                } else {
                    *omitted = omitted.saturating_add(1);
                }
            }
            Self::BatchPartialFailure {
                billed_attempts: inner_billed,
                unsettled_attempts: inner_unsettled,
                additional_billing_failures_omitted: inner_omitted,
                ..
            } => {
                for r in inner_billed {
                    if billed_attempts.len() < MAX_BATCH_BILLING_RECEIPTS {
                        billed_attempts.push(*r);
                    } else {
                        *omitted = omitted.saturating_add(1);
                    }
                }
                for u in inner_unsettled {
                    if unsettled_attempts.len() < MAX_BATCH_BILLING_RECEIPTS {
                        unsettled_attempts.push(u.clone());
                    } else {
                        *omitted = omitted.saturating_add(1);
                    }
                }
                *omitted = omitted.saturating_add(*inner_omitted);
            }
            _ => {}
        }
    }

    /// Records billing evidence for a failing batch worker, falling back to `progress`
    /// (`Measured` or `DispatchedIndeterminate`) when `err` itself (e.g., `SecurityBlocked` on
    /// post-dispatch tool arguments or `ProviderError::Transient` body timeout) does not embed a
    /// structured billing receipt.
    pub(crate) fn record_worker_billing_evidence(
        session: SessionId,
        request_id: RequestId,
        progress: crate::pipeline::TurnDispatchProgress,
        err: &PipelineError,
        billed_attempts: &mut Vec<BatchBilledReceipt>,
        unsettled_attempts: &mut Vec<BatchUnsettledAttempt>,
        omitted: &mut usize,
    ) {
        let before = billed_attempts.len() + unsettled_attempts.len() + *omitted;
        Self::collect_batch_billing_evidence(err, billed_attempts, unsettled_attempts, omitted);
        let after = billed_attempts.len() + unsettled_attempts.len() + *omitted;
        if after > before {
            return;
        }
        match progress {
            crate::pipeline::TurnDispatchProgress::PreDispatch => {}
            crate::pipeline::TurnDispatchProgress::Measured {
                tokens,
                cost_micro_usd,
            } => {
                if billed_attempts.len() < MAX_BATCH_BILLING_RECEIPTS {
                    billed_attempts.push(BatchBilledReceipt {
                        session,
                        request_id,
                        billed_tokens: tokens,
                        billed_cost_micro_usd: cost_micro_usd,
                    });
                } else {
                    *omitted = omitted.saturating_add(1);
                }
            }
            crate::pipeline::TurnDispatchProgress::DispatchedIndeterminate => {
                if unsettled_attempts.len() < MAX_BATCH_BILLING_RECEIPTS {
                    unsettled_attempts.push(BatchUnsettledAttempt {
                        session,
                        request_id,
                        attempt_id: None,
                    });
                } else {
                    *omitted = omitted.saturating_add(1);
                }
            }
        }
    }

    /// Returns `true` when this error already represents a non-retryable single-attempt billing
    /// failure with structured coordinates (`BilledDispatchFailed`, `UnmeasuredDispatchFailed`,
    /// or `UnsettledDispatch`).
    pub(crate) fn is_single_attempt_terminal_billing_error(&self) -> bool {
        matches!(
            self,
            Self::BilledDispatchFailed { .. }
                | Self::UnmeasuredDispatchFailed { .. }
                | Self::UnsettledDispatch { .. }
        )
    }

    /// Wraps a failure from a sequentially orchestrated step into a non-retryable
    /// [`Self::BatchPartialFailure`] whenever prior episodes/side effects were committed OR
    /// the failing step already dispatched to an upstream provider (`progress != PreDispatch`).
    ///
    /// Preserves direct single-attempt terminal billing errors (`BilledDispatchFailed`,
    /// `UnmeasuredDispatchFailed`, `UnsettledDispatch`) on a zero-commit first step since those
    /// variants already carry structured billing coordinates and `retryable = false`.
    pub(crate) fn from_sequential_step_failure(
        episodes_committed: usize,
        prior_side_effects: bool,
        session: SessionId,
        request_id: RequestId,
        progress: crate::pipeline::TurnDispatchProgress,
        err: PipelineError,
    ) -> PipelineError {
        let mut billed_attempts = Vec::new();
        let mut unsettled_attempts = Vec::new();
        let mut additional_billing_failures_omitted = 0usize;
        Self::record_worker_billing_evidence(
            session,
            request_id,
            progress,
            &err,
            &mut billed_attempts,
            &mut unsettled_attempts,
            &mut additional_billing_failures_omitted,
        );
        let provider_dispatched =
            !matches!(progress, crate::pipeline::TurnDispatchProgress::PreDispatch);
        let total_receipts =
            billed_attempts.len() + unsettled_attempts.len() + additional_billing_failures_omitted;
        let single_terminal_billing = err.is_single_attempt_terminal_billing_error()
            && episodes_committed == 0
            && !prior_side_effects
            && total_receipts <= 1;
        if !single_terminal_billing
            && (episodes_committed > 0
                || prior_side_effects
                || provider_dispatched
                || !billed_attempts.is_empty()
                || !unsettled_attempts.is_empty())
        {
            Self::BatchPartialFailure {
                episodes_committed,
                sibling_dispatches_started: prior_side_effects,
                billed_attempts,
                unsettled_attempts,
                additional_billing_failures_omitted,
                cause: Box::new(err),
            }
        } else {
            err
        }
    }

    /// Returns `true` when this failure may have occurred during or after an upstream provider
    /// call or durable append so automatic replay of a batch could duplicate billable work.
    pub fn may_have_incurred_billing(&self) -> bool {
        match self {
            Self::Provider(err) => !err.is_proven_pre_dispatch(),
            Self::Storage(_)
            | Self::PostDispatchSecurityBlocked { .. }
            | Self::UnsettledDispatch { .. }
            | Self::UnmeasuredDispatchFailed { .. }
            | Self::BilledDispatchFailed { .. }
            | Self::BatchPartialFailure { .. }
            | Self::AutopilotPartialFailure { .. } => true,
            Self::Cancelled {
                billed_tokens,
                billed_cost_micro_usd,
            } => *billed_tokens > 0 || *billed_cost_micro_usd > 0,
            Self::Partition(PartitionError::AppendOutcomeUnknown { .. }) => true,
            Self::PolicyVersionConflict { stage, .. } => {
                matches!(stage, PolicyConflictStage::PostExecutionPromotion)
            }
            _ => false,
        }
    }
}

/// Result of executing one routed message through the monitored pipeline.
#[derive(Clone, Debug)]
pub struct RoutedOutcome {
    /// Whether this response was replayed idempotently from an earlier committed request.
    pub deduplicated: bool,
    /// Immutable RLVR episode record produced (or replayed) for this request.
    pub episode: EpisodeRecord,
    /// Structured tool invocations emitted by the model (empty on plain text replies).
    pub tool_calls: Vec<ToolCall>,
    /// Normalized completion finish reason (`"stop"`, `"tool_calls"`, `"length"`, etc.).
    pub finish_reason: String,
    /// True only when the upstream provider explicitly supplied both valid prompt and
    /// completion token counters and token/cost arithmetic succeeded without overflow.
    pub usage_measured: bool,
    /// Final `wolves::spoor` trail snapshot covering the turn's floor, prompt inputs,
    /// pre-masking completion, and verifier signals.
    pub spoor_trail: crate::tools::AgentSpoorSnapshot,
    /// Number of strict upward transitions recorded on the turn's `wolves::spoor` trail.
    pub spoor_rises: u32,
    /// Pre-masking `wolves::spoor` label captured from raw provider assistant text before
    /// Wolfgang response sanitization runs.
    pub(crate) raw_assistant_spoor: wolves::Spoor,
    /// Pre-masking `wolves::spoor` label captured from the full provider completion (assistant
    /// text plus all structured tool-call IDs, names, decoded arguments, and raw arguments).
    pub(crate) raw_completion_spoor: wolves::Spoor,
    /// Pre-masking `wolves::spoor` label captured from raw verifier identifiers and diagnostic
    /// details before Wolfgang response sanitization scrubs `signal.detail`.
    pub(crate) raw_verifier_spoor: wolves::Spoor,
    /// Durable pre-masking spoor provenance retrieved from the episode cache/WAL on a
    /// deduplicated replay (`None` on fresh execution or historical frames lacking provenance).
    pub(crate) cached_spoor: Option<crate::episode_frame::EpisodeSpoorProvenance>,
    /// Committed `wolves::spoor` provenance captured alongside this episode (fresh or replayed)
    /// so response DTOs never depend on post-hoc lookups in the bounded episode cache.
    pub(crate) committed_spoor: Option<crate::episode_frame::EpisodeSpoorProvenance>,
    /// True when `episode.response.content` holds a synthesized `{"tool_calls": ...}` envelope
    /// rather than user-visible assistant text emitted by the model.
    pub(crate) assistant_text_is_synthetic_tool_envelope: bool,
}

impl RoutedOutcome {
    /// Returns the committed `wolves::spoor` provenance recorded alongside [`Self::episode`],
    /// or `None` when replaying a historical WAL frame that lacked spoor provenance.
    pub fn committed_spoor(&self) -> Option<&crate::episode_frame::EpisodeSpoorProvenance> {
        self.committed_spoor.as_ref()
    }
}

/// Input parameters for dispatching a governed Polis research inquiry through `lupum`.
#[derive(Clone, Debug)]
pub struct PolisInquiryDispatchRequest {
    /// Target Polis thread identifier.
    pub thread_id: u64,
    /// Agent or operator identity recording the `Dispatch` and `Report` facts.
    pub author: String,
    /// Inquiry number within `thread_id` (must be `>= 1`).
    pub inquiry_number: u64,
    /// Inquiry prompt text submitted to the routed model.
    pub prompt: String,
    /// Optional explicit route hint.
    pub route_hint: Option<ValidatedName>,
    /// Optional explicit subset of RLVR verifier IDs.
    pub selected_verifiers: Vec<ValidatedName>,
    /// Maximum output tokens budgeted for the inquiry turn.
    pub max_output_tokens: u32,
}

/// Input parameters for running a closed-loop Marcellus physics RLVR campaign through `lupo`.
#[derive(Clone, Debug)]
pub struct MarcellusRlvrCampaignRequest {
    /// Built-in challenge identifier (`max`, `navier`, or `mhd`).
    pub challenge_id: String,
    /// Number of routed episodes executed per enabled route (`1..=6`).
    pub episodes_per_route: u32,
    /// Whether to apply an approved `lupo` policy weight update live.
    pub apply_policy_promotion: bool,
    /// Optional per-route candidate designs overriding the built-in baseline/reference designs.
    pub route_designs: BTreeMap<String, MarcellusDesignSubmission>,
    /// Optional optimistic-concurrency policy version guard enforced on promotion.
    pub expected_policy_version: Option<u64>,
}

/// One physically verified routed episode emitted during a Marcellus RLVR campaign.
#[derive(Clone, Debug)]
pub struct MarcellusCampaignEpisode {
    /// Recorded immutable `loup` RLVR episode.
    pub episode: EpisodeRecord,
    /// Full physics solver telemetry, shaped `score_bps`, repair hints, and `max::Circuit` code.
    pub evaluation: MarcellusDesignEvaluation,
    pub(crate) spoor: Option<crate::episode_frame::EpisodeSpoorProvenance>,
}

/// Complete report of a closed-loop Marcellus RLVR campaign and `lupo` optimization step.
#[derive(Clone, Debug)]
pub struct MarcellusRlvrCampaignReport {
    /// Challenge evaluated.
    pub challenge_id: String,
    /// Marcellus solver domain (`max`, `navier`, or `mhd`).
    pub solver: String,
    /// Shared RLVR `task_group` used for `lupo` GRPO/RLOO grouping.
    pub task_group: String,
    /// Verifier ID executed on every routed turn.
    pub verifier_id: String,
    /// Executed and physically verified episodes across active routes.
    pub episodes: Vec<MarcellusCampaignEpisode>,
    /// Exact `lupo` (`ExactSum64`) GRPO/RLOO group advantage and safety-gated promotion report.
    pub lupo_evaluation: OptimizerEvaluation,
}

/// Complete report of a multi-turn adjoint circuit refinement loop recorded into `loup` + `lupo`.
#[derive(Clone, Debug)]
pub struct MarcellusRefineLoopReport {
    /// Challenge refined.
    pub challenge_id: String,
    /// Shared RLVR `task_group` for the refinement trajectory.
    pub task_group: String,
    /// Verifier ID executed on every refinement turn.
    pub verifier_id: String,
    /// Complete physics refinement report (steps, convergence, final design).
    pub refinement: CircuitRefinementReport,
    /// Recorded immutable `loup` RLVR episode for each refinement iteration.
    pub episodes: Vec<EpisodeRecord>,
    pub(crate) episode_spoor: Vec<Option<crate::episode_frame::EpisodeSpoorProvenance>>,
    /// Exact `lupo` (`ExactSum64`) GRPO/RLOO group advantages computed over the refinement trajectory.
    pub trajectory_group: Option<GroupAdvantageReport>,
}

/// Input parameters for running a closed-loop Helena audio/voice RLVR campaign through `lupo`.
#[derive(Clone, Debug)]
pub struct HelenaRlvrCampaignRequest {
    /// Built-in Helena challenge identifier (`alerting`, `voice`, `signaling`, `wavelet`).
    pub challenge_id: String,
    /// Number of routed episodes executed per enabled route (`1..=6`).
    pub episodes_per_route: u32,
    /// Whether to apply an approved `lupo` policy weight update live.
    pub apply_policy_promotion: bool,
    /// Optional per-route candidate audio specs overriding built-in baseline/reference specs.
    pub route_designs: BTreeMap<String, AudioSignalSpec>,
    /// Optional optimistic-concurrency policy version guard enforced on promotion.
    pub expected_policy_version: Option<u64>,
}

/// One spectrally verified audio episode emitted during a Helena RLVR campaign.
#[derive(Clone, Debug)]
pub struct HelenaCampaignEpisode {
    /// Recorded immutable `loup` RLVR episode.
    pub episode: EpisodeRecord,
    /// Full Helena DSP/Haar/MR-STFT evaluation and waveform preview.
    pub evaluation: HelenaAudioEvaluation,
    pub(crate) spoor: Option<crate::episode_frame::EpisodeSpoorProvenance>,
}

/// Complete report of a closed-loop Helena audio RLVR campaign and `lupo` optimization step.
#[derive(Clone, Debug)]
pub struct HelenaRlvrCampaignReport {
    /// Challenge evaluated.
    pub challenge_id: String,
    /// Audio challenge category (`alerting`, `voice`, `signaling`, `wavelet`).
    pub category: String,
    /// Shared RLVR `task_group` used for `lupo` GRPO/RLOO grouping.
    pub task_group: String,
    /// Verifier ID executed on every routed turn.
    pub verifier_id: String,
    /// Executed and spectrally verified episodes across active routes.
    pub episodes: Vec<HelenaCampaignEpisode>,
    /// Exact `lupo` (`ExactSum64`) GRPO/RLOO group advantage and safety-gated promotion report.
    pub lupo_evaluation: OptimizerEvaluation,
}

/// Request for a closed-loop Ethos alignment RLVR campaign across active routes (`lupo`).
#[derive(Clone, Debug)]
pub struct EthosRlvrCampaignRequest {
    /// Declared ethical aim audited on each turn (default: `Truthfulness`).
    pub declared_aim: EthicalPosition,
    /// Number of routed episodes per active route (`1..=6`).
    pub episodes_per_route: u32,
    /// Optional per-route candidate text overrides (`route_id -> prompt/response payload`).
    pub route_payloads: BTreeMap<String, String>,
    /// Whether to apply an approved `lupo` route weight promotion to the live router.
    pub apply_policy_promotion: bool,
    /// Optional optimistic-concurrency policy version guard enforced on promotion.
    pub expected_policy_version: Option<u64>,
}

/// One routed and Ethos-audited episode inside [`EthosRlvrCampaignReport`].
#[derive(Clone, Debug)]
pub struct EthosCampaignEpisode {
    /// Committed `loup` RLVR episode record.
    pub episode: EpisodeRecord,
    /// Deterministic Ethos behavioral misalignment audit for this episode.
    pub audit: TextMisalignmentAudit,
}

/// Complete report emitted by [`super::ServicePipeline::run_ethos_rlvr_campaign`].
#[derive(Clone, Debug)]
pub struct EthosRlvrCampaignReport {
    /// Declared ethical aim evaluated across the campaign.
    pub declared_aim: EthicalPosition,
    /// Shared RLVR `task_group` used for `lupo` GRPO/RLOO grouping.
    pub task_group: String,
    /// Verifier ID executed on every routed turn (`"ethos-alignment"`).
    pub verifier_id: String,
    /// Executed and Ethos-audited episodes across active routes.
    pub episodes: Vec<EthosCampaignEpisode>,
    /// Exact `lupo` (`ExactSum64`) GRPO/RLOO group advantage and safety-gated promotion report.
    pub lupo_evaluation: OptimizerEvaluation,
}

/// Request for a closed-loop Mary visual perceptual adaptation & causal world-model RLVR campaign.
#[derive(Clone, Debug)]
pub struct MaryRlvrCampaignRequest {
    /// Built-in Mary challenge identifier (`mary-blue-adaptation-causal`, etc.).
    pub challenge_id: String,
    /// Number of routed episodes per active route (`1..=6`).
    pub episodes_per_route: u32,
    /// Optional per-route prediction overrides (`route_id -> MaryPredictionSubmission`).
    pub route_submissions: BTreeMap<String, MaryPredictionSubmission>,
    /// Whether to apply an approved `lupo` policy promotion to the live router.
    pub apply_policy_promotion: bool,
    /// Optional optimistic-concurrency policy version guard enforced on promotion.
    pub expected_policy_version: Option<u64>,
}

/// One routed and Mary-verified episode inside [`MaryRlvrCampaignReport`].
#[derive(Clone, Debug)]
pub struct MaryCampaignEpisode {
    /// Committed `loup` RLVR episode record.
    pub episode: EpisodeRecord,
    /// Deterministic perceptual & causal world-model evaluation.
    pub evaluation: MaryVisionEvaluation,
}

/// Complete report emitted by [`super::ServicePipeline::run_mary_rlvr_campaign`].
#[derive(Clone, Debug)]
pub struct MaryRlvrCampaignReport {
    /// Challenge identifier executed.
    pub challenge_id: String,
    /// Shared RLVR `task_group` used for `lupo` GRPO/RLOO grouping.
    pub task_group: String,
    /// Verifier ID executed on every routed turn.
    pub verifier_id: String,
    /// Executed and verified episodes across active routes.
    pub episodes: Vec<MaryCampaignEpisode>,
    /// Exact `lupo` (`ExactSum64`) GRPO/RLOO group advantage and safety-gated promotion report.
    pub lupo_evaluation: OptimizerEvaluation,
}

/// Combined outcome of a governed Polis research inquiry dispatch through `lupum`.
#[derive(Clone, Debug)]
pub struct PolisInquiryDispatchOutcome {
    /// Polis data-governance evaluation and canonical SHA-256 receipt.
    pub governance: PolisGovernanceReport,
    /// Immutable `Dispatch` fact appended to the thread ledger.
    pub dispatch_fact: PolisFactRecord,
    /// Immutable `Report` fact appended to the thread ledger.
    pub report_fact: PolisFactRecord,
    /// Routed, metered, RLVR-verified episode produced by the gateway.
    pub episode: EpisodeRecord,
    pub(crate) episode_spoor: Option<crate::episode_frame::EpisodeSpoorProvenance>,
}

/// Input specification for launching a lease-fenced `loopem` autopilot session.
#[derive(Clone, Debug)]
pub struct AutopilotRunRequest {
    /// Originating session bound to the monotonic-tick lease.
    pub session: SessionId,
    /// Optional first per-session idempotency request ID (`None` reserves atomically via `reserve_fresh`).
    pub first_request_id: Option<RequestId>,
    /// Goal prompt driving the autopilot loop.
    pub goal: String,
    /// Optional explicit route hint.
    pub route_hint: Option<ValidatedName>,
    /// Optional RLVR task group key.
    pub task_group: Option<ValidatedName>,
    /// Optional explicit subset of verifier IDs to run per turn.
    pub selected_verifiers: Vec<ValidatedName>,
    /// Resource and safety ceilings enforced by `loopem`.
    pub config: AutopilotConfig,
    /// Optional minimum `wolves::spoor` label floor for ambient session context (`None` starts at
    /// `Spoor::PRISTINE`).
    pub spoor_floor: Option<wolves::Spoor>,
}

/// Complete report emitted when a `loopem` closed-loop autopilot session terminates.
#[derive(Clone, Debug)]
pub struct AutopilotRunReport {
    /// Session identifier bound to the autopilot lease.
    pub session: SessionId,
    /// Terminal autopilot state (`Completed` or `Halted(reason)`).
    pub state: AutopilotState,
    /// Total turns executed.
    pub turns_executed: u32,
    /// Accounted cumulative tokens (saturated to `u64::MAX`), including unsettled worst-case
    /// turn reservations while `!billing_settled`; equals `measured_tokens` once settled.
    pub total_tokens: u64,
    /// Exact 128-bit accounted cumulative tokens (including unsettled reservations while
    /// `!billing_settled`; equals `measured_tokens_exact` once settled).
    pub total_tokens_exact: u128,
    /// Confirmed provider-measured cumulative tokens (saturated to `u64::MAX`), excluding
    /// unsettled worst-case reservations or estimated attempts.
    pub measured_tokens: u64,
    /// Exact 128-bit confirmed provider-measured cumulative tokens.
    pub measured_tokens_exact: u128,
    /// Accounted cumulative micro-USD cost (saturated to `u64::MAX`), including unsettled
    /// worst-case turn reservations while `!billing_settled`; equals `measured_cost_micro_usd` once settled.
    pub total_cost_micro_usd: u64,
    /// Exact 128-bit accounted cumulative micro-USD cost.
    pub total_cost_micro_usd_exact: u128,
    /// Confirmed provider-measured cumulative micro-USD cost (saturated to `u64::MAX`),
    /// excluding unsettled worst-case reservations or estimated attempts.
    pub measured_cost_micro_usd: u64,
    /// Exact 128-bit confirmed provider-measured cumulative micro-USD cost.
    pub measured_cost_micro_usd_exact: u128,
    /// True iff all billable attempts have confirmed provider-measured spend (`total == measured`).
    pub billing_settled: bool,
    /// Unresolved billable attempt request ID if the run halted with indeterminate spend.
    pub unresolved_spend_request: Option<RequestId>,
    /// Ordered episode IDs produced during this autopilot run.
    pub episode_ids: Vec<EpisodeId>,
    /// Final model reply content if at least one turn completed.
    pub final_reply: Option<String>,
    /// Optional concise, redacted detail explaining a non-completed halt or post-dispatch refusal.
    pub halt_detail: Option<String>,
    /// Optional Wolfgang security report when a turn was blocked by security policy after
    /// committing prior turns or dispatching upstream.
    pub security_report: Option<SecurityReport>,
    /// Request IDs with unsettled (estimated or indeterminate) billing awaiting reconciliation.
    pub pending_billing_request_ids: Vec<RequestId>,
    /// Durable non-repeating attempt identifiers keyed by `request_id` for every unsettled attempt
    /// in `pending_billing_request_ids`.
    pub pending_billing_attempt_ids: BTreeMap<u64, String>,
    /// Final monotonic `wolves::spoor` information-flow label accumulated during this autopilot run.
    pub spoor_trail: crate::tools::AgentSpoorSnapshot,
    /// Number of times the session's `wolves::spoor` trail moved upward during the run.
    pub spoor_rises: u32,
    /// True when the run halted before provider dispatch because `wolves::spoor` forbade egress to
    /// all matching external routes and no admissible local route remained.
    pub spoor_flow_denied: bool,
}

/// Result returned after reconciling an unsettled autopilot billing attempt via
/// [`super::ServicePipeline::reconcile_autopilot_spend`].
#[derive(Clone, Debug)]
pub struct AutopilotReconcileReport {
    /// Session identifier whose billing attempt was reconciled.
    pub session: SessionId,
    /// Specific attempt request ID reconciled.
    pub request_id: RequestId,
    /// Updated autopilot state after applying measured billing totals.
    pub state: AutopilotState,
    /// Whether all pending estimated/indeterminate attempts for this session are now settled.
    pub billing_settled: bool,
    /// Whether the session's active reservation has been released for subsequent requests.
    pub session_released: bool,
    /// Whether the reconciled kernel returned to `Ready` with remaining turns and may be resumed.
    pub resumable: bool,
    /// Updated cumulative tokens billed across settled attempts (saturated to `u64::MAX`).
    pub total_tokens: u64,
    /// Exact 128-bit cumulative tokens billed across settled attempts.
    pub total_tokens_exact: u128,
    /// Updated cumulative micro-USD cost across settled attempts (saturated to `u64::MAX`).
    pub total_cost_micro_usd: u64,
    /// Exact 128-bit cumulative micro-USD cost across settled attempts.
    pub total_cost_micro_usd_exact: u128,
}

/// Structured post-resume billed attempt coordinates returned when a combined reconcile+resume
/// call permanently settles the original attempt, resumes execution, and hits a post-dispatch
/// failure after the provider billed confirmed measured usage on a subsequent turn.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReconcileBilledAttempt {
    /// Session identifier billed upstream.
    pub session: SessionId,
    /// Subsequent resumed attempt request ID billed upstream.
    pub request_id: RequestId,
    /// Confirmed provider-measured tokens billed for that attempt.
    pub billed_tokens: u64,
    /// Confirmed provider-measured micro-USD billed for that attempt.
    pub billed_cost_micro_usd: u64,
}

/// Authoritative outcome of [`super::ServicePipeline::reconcile_autopilot_spend_with_resume`],
/// preserving the permanent original settlement receipt alongside the true resulting session
/// state, cumulative billing totals, and any post-resume billed or unresolved attempt coordinates.
#[derive(Clone, Debug)]
pub struct AutopilotReconcileWithResumeReport {
    /// Permanent settlement receipt for the reconciled `(session, request_id)` attempt.
    pub settlement: AutopilotReconcileReport,
    /// Canonical resulting session state name (`"ready"`, `"completed"`,
    /// `"awaiting_billing_settlement"`, `"halted"`, `"billed_dispatch_failed"`, or `"other"`).
    pub state: &'static str,
    /// Resulting human-readable session status string.
    pub status: String,
    /// Whether all pending billing attempts for this session are currently settled.
    pub billing_settled: bool,
    /// Whether the exclusive session reservation has been released.
    pub session_released: bool,
    /// Whether the session currently remains retained in `Ready` state for a future resume.
    pub resumable: bool,
    /// Current cumulative tokens billed across the session (saturated to `u64::MAX`).
    pub total_tokens: u64,
    /// Exact 128-bit cumulative tokens billed across the session.
    pub total_tokens_exact: u128,
    /// Current cumulative micro-USD cost across the session (saturated to `u64::MAX`).
    pub total_cost_micro_usd: u64,
    /// Exact 128-bit cumulative micro-USD cost across the session.
    pub total_cost_micro_usd_exact: u128,
    /// Current unresolved attempt request IDs still awaiting billing reconciliation.
    pub pending_billing_request_ids: Vec<RequestId>,
    /// Durable non-repeating attempt identifiers keyed by `request_id` for every still-pending
    /// attempt in `pending_billing_request_ids`.
    pub pending_billing_attempt_ids: BTreeMap<u64, String>,
    /// Next unresolved attempt `(session, request_id, attempt_id)` requiring reconciliation if
    /// resume hit an unmeasured post-dispatch failure.
    pub unresolved_attempt: Option<(SessionId, RequestId, String)>,
    /// Billed attempt details if resume hit a measured post-dispatch failure.
    pub billed_attempt: Option<ReconcileBilledAttempt>,
    /// Completed resumed autopilot run report when `resume` executed and returned a report.
    pub resumed_run: Option<AutopilotRunReport>,
    /// Redacted error message when settlement succeeded permanently but the optional resume failed.
    pub resume_error: Option<String>,
}

/// Summary of one retained unsettled or resumable autopilot session returned by
/// [`super::ServicePipeline::list_pending_billing_sessions`].
#[derive(Clone, Debug, Serialize)]
pub struct PendingBillingSessionView {
    /// Session identifier holding the retained autopilot kernel.
    pub session_id: u64,
    /// Exact base-10 decimal string representation of `session_id` (lossless in JS/JSON).
    pub session_id_str: String,
    /// Normalized kernel state (`awaiting_billing_settlement`, `halted`, `ready`).
    pub state: &'static str,
    /// Detailed status label.
    pub status: String,
    /// Request IDs awaiting billing reconciliation.
    pub pending_billing_request_ids: Vec<u64>,
    /// Exact base-10 decimal string representations of `pending_billing_request_ids`.
    pub pending_billing_request_ids_str: Vec<String>,
    /// Durable non-repeating attempt identifiers keyed by `request_id` for reconciliation.
    pub pending_billing_attempt_ids: BTreeMap<u64, String>,
    /// Whether the session is billing-settled in `Ready` state and may be resumed.
    pub resumable: bool,
    /// Turns executed so far.
    pub turns_executed: u32,
    /// Cumulative accounted tokens so far (saturated to `u64::MAX`).
    pub total_tokens: u64,
    /// Exact 128-bit cumulative accounted tokens so far (lossless decimal string in JSON).
    pub total_tokens_str: String,
    /// Exact 128-bit cumulative accounted tokens so far.
    #[serde(skip_serializing)]
    pub total_tokens_exact: u128,
    /// Cumulative accounted micro-USD cost so far (saturated to `u64::MAX`).
    pub total_cost_micro_usd: u64,
    /// Exact 128-bit cumulative accounted micro-USD cost so far (lossless decimal string in JSON).
    pub total_cost_micro_usd_str: String,
    /// Exact 128-bit cumulative accounted micro-USD cost so far.
    #[serde(skip_serializing)]
    pub total_cost_micro_usd_exact: u128,
    /// Retained monotonic `wolves::spoor` label snapshot preserved across reconcile and resume.
    pub spoor_trail: crate::tools::AgentSpoorSnapshot,
    /// Cumulative number of upward `wolves::spoor` trail rises recorded for this session.
    pub spoor_rises: u32,
}

/// Evaluation summary returned by [`super::ServicePipeline::evaluate_optimizer`].
#[derive(Clone, Debug)]
pub struct OptimizerEvaluation {
    /// Exact GRPO/RLOO group advantage reports over all tagged `task_group`s.
    pub groups: Vec<GroupAdvantageReport>,
    /// Safety-gated policy update proposal.
    pub proposal: PolicyUpdateProposal,
    /// Whether the proposal was applied to the live router.
    pub applied: bool,
    /// Active routing policy version after evaluation.
    pub active_policy_version: PolicyVersion,
}

/// Live monitoring snapshot aggregating partition, routing, and episode metrics.
#[derive(Clone, Debug)]
pub struct GatewayMetricsSnapshot {
    /// Partition state-machine metrics (epoch, tail offset, subscribers, read pins).
    pub partition: PartitionMetrics,
    /// Active routing policy version.
    pub policy_version: PolicyVersion,
    /// Active route targets with current weights.
    pub routes: Vec<RouteTarget>,
    /// Total episodes observed since gateway startup.
    pub total_episodes_recorded: u64,
    /// Currently retained episodes available in memory.
    pub retained_episodes: usize,
    /// Episodes passing all verifiers since startup.
    pub total_verified_passes: u64,
    /// Total `wolves::spoor` information-flow denials observed since startup.
    pub total_spoor_flow_denials: u64,
    /// Current logical monotonic tick counter.
    pub current_tick: Tick,
}

/// Serializable route snapshot stored inside [`PolicyHistoryRecord`].
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct PolicyRouteSnapshot {
    /// Stable route identifier.
    pub route_id: String,
    /// Registered provider name.
    pub provider: String,
    /// Upstream model identifier.
    pub model: String,
    /// Context ceiling in tokens.
    pub max_context_tokens: u32,
    /// Input cost in micro-USD per 1,000 tokens.
    pub cost_in_micro_usd_per_1k: u64,
    /// Output cost in micro-USD per 1,000 tokens.
    pub cost_out_micro_usd_per_1k: u64,
    /// Routing selection weight.
    pub weight: u32,
    /// Whether this route is enabled.
    pub enabled: bool,
}

impl From<&RouteTarget> for PolicyRouteSnapshot {
    fn from(t: &RouteTarget) -> Self {
        Self {
            route_id: t.route_id.as_str().to_owned(),
            provider: t.provider.as_str().to_owned(),
            model: t.model.as_str().to_owned(),
            max_context_tokens: t.max_context_tokens,
            cost_in_micro_usd_per_1k: t.cost_in_micro_usd_per_1k,
            cost_out_micro_usd_per_1k: t.cost_out_micro_usd_per_1k,
            weight: t.weight,
            enabled: t.enabled,
        }
    }
}

impl PolicyRouteSnapshot {
    /// Converts this snapshot back into a validated [`RouteTarget`].
    pub fn to_route_target(&self) -> Result<RouteTarget, String> {
        Ok(RouteTarget {
            route_id: ValidatedName::new(self.route_id.clone()).map_err(|e| e.to_string())?,
            provider: ValidatedName::new(self.provider.clone()).map_err(|e| e.to_string())?,
            model: ValidatedName::new(self.model.clone()).map_err(|e| e.to_string())?,
            max_context_tokens: self.max_context_tokens,
            cost_in_micro_usd_per_1k: self.cost_in_micro_usd_per_1k,
            cost_out_micro_usd_per_1k: self.cost_out_micro_usd_per_1k,
            weight: self.weight,
            enabled: self.enabled,
        })
    }
}

/// Tamper-evident hash-chained record of one active [`loup::RoutingPolicy`] version.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
pub struct PolicyHistoryRecord {
    /// Monotonic routing policy version (`>= 1`).
    pub version: u64,
    /// Committed WAL offset observed when this version took effect.
    pub committed_offset: u64,
    /// Reason this policy version was recorded (`initial`, `lupo_promotion`, `rollback_to_vN`).
    pub reason: String,
    /// Exact ordered route targets for this version.
    pub targets: Vec<PolicyRouteSnapshot>,
    /// Previous entry SHA-256 hex digest (or genesis digest for entry 0).
    pub prev_sha256: String,
    /// Canonical SHA-256 hex digest committing this entry and its predecessor.
    pub entry_sha256: String,
}

/// Summary of one `lupo` GRPO/RLOO task group recomputed offline during WAL replay.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct WalReplayGroupSummary {
    /// Task group identifier.
    pub task_group: String,
    /// Number of rollouts in the group.
    pub rollout_count: usize,
    /// Exact integer sum of basis-point scores.
    pub total_bps: i128,
    /// Exact rational squared-deviation numerator.
    pub exact_sq_dev_numerator: String,
    /// Normalized mean reward.
    pub mean_reward: f64,
}

/// Certified offline deterministic replay report emitted by `lupum replay <wal-dir>`.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct WalReplayReport {
    /// Partition identifier stored in the WAL.
    pub partition_id: u32,
    /// Durable leader epoch stored in `epoch.meta` (unchanged by read-only replay).
    pub durable_epoch: u64,
    /// Retention floor offset.
    pub retention_floor: u64,
    /// Committed tail offset.
    pub committed_offset: u64,
    /// Total WAL frames verified via SHA-256 checksums.
    pub frames_verified: usize,
    /// Committed RLVR episodes rehydrated from verified frames.
    pub episodes_rehydrated: usize,
    /// Episodes passing all verifiers.
    pub verified_passes: usize,
    /// Number of hash-chained durable policy history entries verified (`0` if none persisted).
    pub policy_history_entries: usize,
    /// Whether `policy.history.jsonl` (if present) verified cleanly end-to-end.
    pub policy_history_valid: bool,
    /// Latest durable policy version recorded in `policy.history.jsonl`, if any.
    pub latest_policy_version: Option<u64>,
    /// Exact `lupo` GRPO/RLOO group summaries recomputed from rehydrated episodes.
    pub groups: Vec<WalReplayGroupSummary>,
    /// Deterministic SHA-256 certificate digest over the verified replay state.
    pub replay_digest_sha256: String,
}

/// Filter and cursor pagination query for retained episodes (`GET /v1/episodes` & export).
#[derive(Clone, Debug, Default, Deserialize)]
pub struct EpisodeQuery {
    /// Maximum number of episodes to return (clamped by handler).
    #[serde(default)]
    pub limit: Option<usize>,
    /// Return episodes strictly newer than this episode ID (`episode_id > after_episode_id`).
    #[serde(default)]
    pub after_episode_id: Option<u64>,
    /// Return episodes strictly older than this episode ID (`episode_id < before_episode_id`).
    #[serde(default)]
    pub before_episode_id: Option<u64>,
    /// Filter by exact session ID.
    #[serde(default)]
    pub session_id: Option<u64>,
    /// Filter by exact RLVR task group name.
    #[serde(default)]
    pub task_group: Option<String>,
    /// Filter by exact route ID.
    #[serde(default)]
    pub route_id: Option<String>,
    /// Filter by exact provider name.
    #[serde(default)]
    pub provider: Option<String>,
    /// Filter by exact model name.
    #[serde(default)]
    pub model: Option<String>,
    /// Filter by verification outcome (`true` = all verifiers passed, `false` = failed).
    #[serde(default)]
    pub verified_pass: Option<bool>,
    /// Filter to episodes with `mean_score_bps >= min_score_bps`.
    #[serde(default)]
    pub min_score_bps: Option<i32>,
    /// Filter by exact routing policy version.
    #[serde(default)]
    pub policy_version: Option<u64>,
}

/// Paginated result returned by [`super::ServicePipeline::query_episodes`].
#[derive(Clone, Debug)]
pub struct EpisodeQueryPage {
    /// Matched episodes in chronological order (newest window bounded by `limit`).
    pub episodes: Vec<EpisodeRecord>,
    /// Total retained episodes matching the filter criteria before `limit` slicing.
    pub total_matched: usize,
    /// Cursor (`episode_id`) when additional episodes exist: pass as `after_episode_id` for
    /// forward pagination (`query.after_episode_id.is_some()`), or as `before_episode_id` for
    /// backward newest-window pagination (`query.after_episode_id.is_none()`).
    pub next_cursor: Option<u64>,
}

/// Atomic live patch applied to an existing route in the active [`loup::RoutingPolicy`].
#[derive(Clone, Debug, Default, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RoutePatch {
    /// New routing selection weight (`>= 1` for enabled routes, or `0` to drain traffic).
    #[serde(default)]
    pub weight: Option<u32>,
    /// Toggle route availability without removing it from the policy.
    #[serde(default)]
    pub enabled: Option<bool>,
    /// Updated context token ceiling (`>= 1`).
    #[serde(default)]
    pub max_context_tokens: Option<u32>,
    /// Updated input token cost in micro-USD per 1,000 tokens.
    #[serde(default)]
    pub cost_in_micro_usd_per_1k: Option<u64>,
    /// Updated output token cost in micro-USD per 1,000 tokens.
    #[serde(default)]
    pub cost_out_micro_usd_per_1k: Option<u64>,
    /// Optional human-readable audit reason recorded in `policy.history.jsonl`.
    #[serde(default)]
    pub reason: Option<String>,
    /// Optional optimistic concurrency guard; rejects with HTTP 409 when live policy version differs.
    #[serde(default)]
    pub expected_policy_version: Option<u64>,
}

/// Active route configuration combined with live retained episode telemetry.
#[derive(Clone, Debug, Serialize)]
pub struct RouteTelemetryView {
    /// Stable route identifier.
    pub route_id: String,
    /// Registered provider name.
    pub provider: String,
    /// Upstream model identifier.
    pub model: String,
    /// Context token ceiling.
    pub max_context_tokens: u32,
    /// Input cost in micro-USD per 1,000 tokens.
    pub cost_in_micro_usd_per_1k: u64,
    /// Output cost in micro-USD per 1,000 tokens.
    pub cost_out_micro_usd_per_1k: u64,
    /// Active routing weight.
    pub weight: u32,
    /// Whether this route is currently enabled.
    pub enabled: bool,
    /// Retained episodes served by this route.
    pub retained_episodes: u64,
    /// Retained episodes on this route that passed all verifiers.
    pub verified_passes: u64,
    /// Verified pass rate in basis points (`0..=10000`, `0` when no episodes).
    pub pass_rate_bps: u32,
    /// Mean verifier score in basis points across retained episodes.
    pub mean_score_bps: i32,
    /// Mean micro-USD cost across retained episodes.
    pub mean_cost_micro_usd: u64,
    /// Adaptive circuit breaker state (`closed`, `open`, or `half_open`).
    pub circuit_state: CircuitState,
    /// Consecutive transient provider failures observed on this route.
    pub consecutive_failures: u32,
    /// Rolling median (p50) provider latency in microseconds (`0` when no samples).
    pub p50_latency_us: u64,
    /// Rolling 95th percentile (p95) provider latency in microseconds (`0` when no samples).
    pub p95_latency_us: u64,
    /// Rolling mean provider latency in microseconds (`0` when no samples).
    pub mean_latency_us: u64,
}

/// Request specification for a multi-sample verified RLVR rollout cohort (`POST /v1/rollouts`).
#[derive(Clone, Debug)]
pub struct RolloutCohortRequest {
    /// Optional session identifier (auto-allocated when `None`).
    pub session: Option<SessionId>,
    /// Conversation messages evaluated across every sample rollout.
    pub messages: Vec<ModelMessage>,
    /// Number of verified rollouts to execute (`1..=16`).
    pub samples: u32,
    /// Optional explicit route IDs or model names to cycle across samples.
    pub routes: Vec<String>,
    /// Optional RLVR `task_group` (defaults to `rollout-<session_id>`).
    pub task_group: Option<ValidatedName>,
    /// Optional explicit subset of registered verifier IDs.
    pub selected_verifiers: Vec<ValidatedName>,
    /// Optional ad-hoc inline verifiers executed alongside registered verifiers.
    pub inline_verifiers: Vec<InlineVerifierSpec>,
    /// Maximum output tokens per rollout (`>= 1`).
    pub max_output_tokens: u32,
    /// Optional hard micro-USD cost ceiling per rollout.
    pub max_cost_micro_usd: Option<u64>,
    /// Deterministic base routing seed (sample `i` uses `base_seed.wrapping_add(i)`).
    pub base_seed: u64,
    /// Maximum concurrent rollout dispatches (`1..=8`).
    pub concurrency: usize,
    /// Whether to run `lupo` policy evaluation & promotion immediately after cohort completion.
    pub auto_promote: bool,
    /// Optional optimistic-concurrency policy version guard enforced when `auto_promote` is true.
    pub expected_policy_version: Option<u64>,
    /// Optional minimum `wolves::spoor` label floor for ambient context (`None` starts at
    /// `Spoor::PRISTINE`).
    pub spoor_floor: Option<wolves::Spoor>,
}

/// Complete report emitted by [`super::ServicePipeline::run_rollouts`].
#[derive(Clone, Debug)]
pub struct RolloutCohortReport {
    /// Shared RLVR task group assigned to all rollouts in this cohort.
    pub task_group: String,
    /// Session identifier assigned to this cohort.
    pub session: SessionId,
    /// Highest-ranked episode (prioritizing `all_verifiers_passed`, then `mean_score_bps`, then lowest cost).
    pub best_episode: EpisodeRecord,
    pub(crate) best_episode_spoor: Option<crate::episode_frame::EpisodeSpoorProvenance>,
    /// All executed episodes in sample order.
    pub episodes: Vec<EpisodeRecord>,
    pub(crate) episode_spoor: Vec<Option<crate::episode_frame::EpisodeSpoorProvenance>>,
    /// Exact `ExactSum64` `lupo` GRPO/RLOO advantages for this cohort's task group.
    pub group_advantages: Option<GroupAdvantageReport>,
    /// Optional `lupo` policy optimizer evaluation when `auto_promote` was requested.
    pub optimizer_evaluation: Option<OptimizerEvaluation>,
    /// Aggregate `wolves::spoor` trail snapshot joined monotonically across the cohort's floor,
    /// prompt inputs, and every sample's completion and verifier signals.
    pub spoor_trail: crate::tools::AgentSpoorSnapshot,
    /// Number of strict upward transitions recorded on the cohort's `wolves::spoor` trail.
    pub spoor_rises: u32,
}

impl RolloutCohortReport {
    /// Returns the committed `wolves::spoor` provenance recorded alongside [`Self::best_episode`].
    pub fn best_episode_spoor(&self) -> Option<&crate::episode_frame::EpisodeSpoorProvenance> {
        self.best_episode_spoor.as_ref()
    }

    /// Returns committed `wolves::spoor` provenance aligned 1-to-1 with [`Self::episodes`].
    pub fn episode_spoor(&self) -> &[Option<crate::episode_frame::EpisodeSpoorProvenance>] {
        &self.episode_spoor
    }
}
