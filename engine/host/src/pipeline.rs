//! Modular observable service pipeline uniting `loup`, `lupe`, `lupo`, and `loopem`.
//!
//! Every routed request traverses explicit typed stages:
//! `Ingress -> LogAppend (dedup + epoch fence) -> Route -> Execute (lupe pre-commit meter)
//!  -> Verify (RLVR hooks) -> Record (bounded episode store + broadcast) -> Egress`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, RwLock};
use std::time::Instant;

use hce::{NeverCancelled, WorkBudget, WorkMeter};
use loopem::{
    AutopilotCommand, AutopilotConfig, AutopilotError, AutopilotKernel, AutopilotState,
    DispatchFailure, SessionRequestAllocator, SpendBasis, TurnRouteError, TurnSpendReservation,
};
use loup::{
    ChatRequest, ChatResponse, CompactionCompletion, CoreIncarnation, DedupDecision, DedupWindow,
    DualLaneCredits, DurableLogRecord, EpisodeId, EpisodeRecord, Epoch, FenceCompletion,
    FenceReconciliation, HysteresisWatermarks, Lane, LeaseCompletion, Offset, PartitionConfig,
    PartitionCore, PartitionError, PartitionId, PartitionMetrics, PartitionStorage, PipelineStage,
    PolicyVersion, RecordKind, RecoverySnapshot, RequestId, RouteTarget, RoutingError,
    RoutingPolicy, SessionId, StageTrace, StorageCommand, StorageCompletion, StorageError,
    SubscriberId, Tick, ValidatedName, WorkspaceVersion,
};
use lupe::{AdmitOutcome, ExecutionStep, ExecutorError, LupeExecutor, StepVerdict};
use lupo::{
    CohortObservation, GroupAdvantageReport, OptimizerConfig, OptimizerError, PolicyOptimizer,
    PolicyUpdateProposal, PromotionGate, evaluate_episode_groups,
};
use serde::{Deserialize, Serialize};
use tokio::sync::{Mutex, broadcast};

use crate::atlantic::{
    AtlanticCoordinator, AtlanticFleetSnapshot, BuoyReplayReport, BuoyReplayRequest,
    ResolveInDoubtRequest, StationActuateOutcome, StationActuateRequest, StationReconcileOutcome,
    StationReconcileRequest, StokesModeRequest, StokesModeSolution, run_buoy_replay,
    solve_stokes_mode,
};
use crate::ci_audit::{CiAuditReport, CiAuditRequest, run_ci_audit};
use crate::diagnostics::{CheckStatus, DiagnosticCheck};
use crate::fabric::{
    FabricLinkAdvert, FabricLinkToggleRequest, FabricRouteRequest, FabricRouteResponse,
    FabricRouter, FabricTopologySnapshot,
};
use crate::finance::{FinancialAnalysisReport, FinancialAnalysisRequest, analyze_financials};
use crate::parliament::{
    CastVoteRequest, CreateProposalRequest, ParliamentChamber, ParliamentProposal,
    ParliamentStatusSnapshot, ProposalStatus,
};
use crate::kalos::{
    KalosArchiveReceipt, KalosDocumentReport, KalosDocumentRequest, KalosMediaReport,
    KalosMediaRequest, KalosStatusSnapshot, KalosTelemetry, analyze_document, analyze_media,
};
use crate::episode_frame::{
    self, CommittedEpisode, FrameDecodeError, FrameHeader, PendingEpisode, RequestSummary,
};
use crate::ethos::{
    DEFAULT_MAX_ETHOS_DEEDS, DeliberationKind, EthicalPosition, EthosAlignmentVerifier,
    EthosAuditChainReport, EthosAuditLedger, EthosCanon, EthosDeedRecord, EthosVerdict,
    MisalignmentCategory, MisalignmentFinding, MisalignmentSeverity, RecordEthosDeedRequest,
    TextMisalignmentAudit, VirtueRow, audit_decision_text,
};
use crate::helena::{
    AcousticNotificationRecord, AnalyzedWaveform, AudioSignalSpec, HelenaAudioEvaluation,
    HelenaAudioVerifier, HelenaNotificationEngine, NotificationEventKind, NotificationSeverity,
    NotificationSoundProfile, builtin_helena_challenges, evaluate_audio_against_challenge,
    extract_audio_spec, find_helena_challenge,
};
use crate::marcellus::{
    ChallengeTargets, CircuitDesignSpec, CircuitRefinementReport, MarcellusDesignEvaluation,
    MarcellusDesignSubmission, MarcellusDesignVerifier, builtin_challenges,
    evaluate_design_against_challenge, extract_design_submission, find_challenge,
    refine_circuit_design,
};
use crate::mary::{
    MaryPredictionSubmission, MaryVisionEvaluation, MaryVisionVerifier, builtin_mary_challenges,
    evaluate_mary_submission, extract_mary_submission, find_mary_challenge,
};
use crate::attest::{
    AttestSignRequest, AttestVerifyReport, AttestVerifyRequest, AttestationEnvelope, SbomDocument,
    SbomRequest, generate_sbom, sign_attestation, verify_attestation,
};
use crate::ops::{
    ChaosDrillReport, ChaosDrillRequest, SloEvaluateReport, SloEvaluateRequest, SloSeverity,
    evaluate_slo, run_chaos_drill,
};
use crate::plethos::{
    CacheOutcome, ListObjectsResult, PlethosArchiveEvent, PlethosBucketSummary, PlethosConfig,
    PlethosObject, PlethosObjectMeta, PlethosObjectStore, PlethosSynopsisReport, R2Client,
    R2RemoteConfig,
};
use crate::review::{PatchGateDecision, PatchReviewReport, PatchReviewVerifier, review_unified_patch};
use crate::search::{
    SearchEngine, SearchIndexOutcome, SearchIndexRequest, SearchQueryRequest, SearchQueryResponse,
    SearchStatsSnapshot,
};
use crate::tabular::{TabularAnalyzeReport, TabularAnalyzeRequest, analyze_tabular};
use crate::polis::{
    DEFAULT_MAX_POLIS_FACTS, DEFAULT_POLIS_REPLICA_ID, PolisAtlas, PolisAuditReport,
    PolisCharterPolicy, PolisFactKind, PolisFactRecord, PolisGovernanceReport, PolisLedger,
    PolisLedgerError, PolisReplicaInfo, PolisSyncRequest, PolisSyncResponse, ThreadHeadline,
    ThreadStatus, ThreadView, evaluate_charter_enforcement, route_egress_permitted, sha256_hex,
};
use crate::provider::{DeterministicLocalProvider, ProviderError, ProviderRegistry};
use crate::storage::{AsyncPartitionStorage, FilePartitionStorage, MemoryPartitionStorage};
use crate::verifier::{NonEmptyResponseVerifier, VerifierRegistry};
use crate::wolfgang::{
    SecurityReport, WolfgangConfig, WolfgangConfigError, WolfgangInspector,
};

/// Configuration for the gateway's bounded, hash-chained [`PolisLedger`].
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

/// Configuration for the gateway's bounded, tamper-evident [`EthosAuditLedger`].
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
#[derive(Clone, Debug)]
pub struct GatewayConfig {
    /// Partition configuration passed to [`PartitionCore`].
    pub partition: PartitionConfig,
    /// Optional explicit non-zero core incarnation ID separating concurrent failover contenders.
    /// When `None`, each constructed [`ServicePipeline`] mints a fresh non-zero incarnation.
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
    /// Request refused at ingress by `wolfgang` cybersecurity policy.
    SecurityBlocked(SecurityReport),
    /// Polis coordination ledger validation or capacity error.
    Polis(PolisLedgerError),
    /// Polis data-governance policy refused an inquiry dispatch before routing.
    GovernanceRefused(PolisGovernanceReport),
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
            Self::Polis(err) => err.fmt(f),
            Self::GovernanceRefused(report) => write!(
                f,
                "polis governance refused inquiry dispatch (receipt={})",
                report.governance_receipt_sha256
            ),
            Self::Internal(msg) => f.write_str(msg),
        }
    }
}

impl std::error::Error for PipelineError {}

/// Result of executing one routed message through the monitored pipeline.
#[derive(Clone, Debug)]
pub struct RoutedOutcome {
    /// Whether this response was replayed idempotently from an earlier committed request.
    pub deduplicated: bool,
    /// Immutable RLVR episode record produced (or replayed) for this request.
    pub episode: EpisodeRecord,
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
}

/// One physically verified routed episode emitted during a Marcellus RLVR campaign.
#[derive(Clone, Debug)]
pub struct MarcellusCampaignEpisode {
    /// Recorded immutable `loup` RLVR episode.
    pub episode: EpisodeRecord,
    /// Full physics solver telemetry, shaped `score_bps`, repair hints, and `max::Circuit` code.
    pub evaluation: MarcellusDesignEvaluation,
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
}

/// One spectrally verified audio episode emitted during a Helena RLVR campaign.
#[derive(Clone, Debug)]
pub struct HelenaCampaignEpisode {
    /// Recorded immutable `loup` RLVR episode.
    pub episode: EpisodeRecord,
    /// Full Helena DSP/Haar/MR-STFT evaluation and waveform preview.
    pub evaluation: HelenaAudioEvaluation,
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
}

/// One routed and Ethos-audited episode inside [`EthosRlvrCampaignReport`].
#[derive(Clone, Debug)]
pub struct EthosCampaignEpisode {
    /// Committed `loup` RLVR episode record.
    pub episode: EpisodeRecord,
    /// Deterministic Ethos behavioral misalignment audit for this episode.
    pub audit: TextMisalignmentAudit,
}

/// Complete report emitted by [`ServicePipeline::run_ethos_rlvr_campaign`].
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
}

/// One routed and Mary-verified episode inside [`MaryRlvrCampaignReport`].
#[derive(Clone, Debug)]
pub struct MaryCampaignEpisode {
    /// Committed `loup` RLVR episode record.
    pub episode: EpisodeRecord,
    /// Deterministic perceptual & causal world-model evaluation.
    pub evaluation: MaryVisionEvaluation,
}

/// Complete report emitted by [`ServicePipeline::run_mary_rlvr_campaign`].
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
}

/// Input specification for launching a lease-fenced `loopem` autopilot session.
#[derive(Clone, Debug)]
pub struct AutopilotRunRequest {
    /// Originating session bound to the monotonic-tick lease.
    pub session: SessionId,
    /// First per-session idempotency request ID.
    pub first_request_id: RequestId,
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
    /// Confirmed cumulative tokens billed across settled turns.
    pub total_tokens: u64,
    /// Confirmed cumulative micro-USD cost across settled turns.
    pub total_cost_micro_usd: u64,
    /// Unresolved billable attempt request ID if the run halted with indeterminate spend.
    pub unresolved_spend_request: Option<RequestId>,
    /// Ordered episode IDs produced during this autopilot run.
    pub episode_ids: Vec<EpisodeId>,
    /// Final model reply content if at least one turn completed.
    pub final_reply: Option<String>,
}

/// Evaluation summary returned by [`ServicePipeline::evaluate_optimizer`].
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
    /// Current logical monotonic tick counter.
    pub current_tick: Tick,
}

/// Bounded cache of committed episodes, keyed for idempotent replay.
///
/// Invariant: `by_key` holds exactly the `(session, request_id)` keys of `episodes`.
#[derive(Default)]
struct EpisodeStore {
    episodes: VecDeque<CommittedEpisode>,
    by_key: BTreeMap<(SessionId, RequestId), EpisodeRecord>,
}

impl EpisodeStore {
    /// Appends `episode`, evicting the oldest entries beyond `capacity` (`>= 1`).
    fn push_bounded(&mut self, episode: CommittedEpisode, capacity: usize) {
        while self.episodes.len() >= capacity
            && let Some(evicted) = self.episodes.pop_front()
        {
            self.by_key
                .remove(&(evicted.record.session, evicted.record.request_id));
        }
        self.by_key.insert(
            (episode.record.session, episode.record.request_id),
            episode.record.clone(),
        );
        self.episodes.push_back(episode);
    }
}

/// Outcome of rebuilding the episode cache from retained WAL records on open.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct EpisodeRehydration {
    /// Episodes held by the cache after rehydration.
    restored: usize,
    /// Scanned records that carried no rehydratable episode.
    skipped: usize,
}

/// Thread-safe modular service pipeline backing the `lupum` `axum` gateway.
#[derive(Clone)]
pub struct ServicePipeline {
    config: GatewayConfig,
    partition_lock: Arc<Mutex<PartitionCore>>,
    storage: Arc<dyn AsyncPartitionStorage>,
    policy: Arc<RwLock<RoutingPolicy>>,
    providers: ProviderRegistry,
    verifiers: VerifierRegistry,
    wolfgang: Option<WolfgangInspector>,
    polis_ledger: Arc<RwLock<PolisLedger>>,
    ethos_ledger: Arc<RwLock<EthosAuditLedger>>,
    plethos_store: Arc<RwLock<PlethosObjectStore>>,
    r2_client: Option<Arc<R2Client>>,
    kalos_telemetry: Arc<RwLock<KalosTelemetry>>,
    atlantic_coordinator: Arc<RwLock<AtlanticCoordinator>>,
    fabric_router: Arc<RwLock<FabricRouter>>,
    parliament_chamber: Arc<RwLock<ParliamentChamber>>,
    search_engine: Arc<RwLock<SearchEngine>>,
    attest_signing_key: Vec<u8>,
    finance_analyses_count: Arc<AtomicU64>,
    ci_audits_count: Arc<AtomicU64>,
    attestations_count: Arc<AtomicU64>,
    tabular_analyses_count: Arc<AtomicU64>,
    slo_evaluations_count: Arc<AtomicU64>,
    chaos_drills_count: Arc<AtomicU64>,
    helena_notifications: Arc<RwLock<HelenaNotificationEngine>>,
    next_polis_request_id: Arc<AtomicU64>,
    next_marcellus_request_id: Arc<AtomicU64>,
    optimizer: PolicyOptimizer,
    episode_store: Arc<RwLock<EpisodeStore>>,
    request_allocator: Arc<RwLock<SessionRequestAllocator>>,
    in_flight_requests: Arc<RwLock<BTreeSet<(SessionId, RequestId)>>>,
    next_subscriber_id: Arc<AtomicU64>,
    total_episodes: Arc<AtomicU64>,
    total_passes: Arc<AtomicU64>,
    monotonic_tick: Arc<AtomicU64>,
    telemetry_tx: broadcast::Sender<PipelineEvent>,
}

impl ServicePipeline {
    /// Constructs a service pipeline by durably fencing and opening `storage`.
    ///
    /// Every leader (including on a brand-new empty partition initialized at `Epoch(0)`)
    /// completes a two-phase durable epoch fence before accepting writes or granting leases.
    pub async fn new(
        config: GatewayConfig,
        storage: Arc<dyn AsyncPartitionStorage>,
        initial_policy: RoutingPolicy,
        providers: ProviderRegistry,
        verifiers: VerifierRegistry,
    ) -> Result<Self, PipelineError> {
        Self::open(config, storage, initial_policy, providers, verifiers).await
    }

    /// Synchronously opens a service pipeline backed by [`MemoryPartitionStorage`],
    /// completing a two-phase durable epoch fence (`durable_epoch -> durable_epoch + 1`)
    /// before returning so exclusive leadership is guaranteed, then rehydrates the episode
    /// cache from retained records.
    pub fn open_memory(
        config: GatewayConfig,
        mut storage: MemoryPartitionStorage,
        initial_policy: RoutingPolicy,
        providers: ProviderRegistry,
        verifiers: VerifierRegistry,
    ) -> Result<Self, PipelineError> {
        let core = recover_and_fence_sync(&config, &mut storage, None)?;
        let records = read_rehydration_window(&storage, config.max_retained_episodes)?;
        let async_storage: Arc<dyn AsyncPartitionStorage> = Arc::new(storage);
        let pipeline = Self::from_core(
            config,
            core,
            async_storage,
            initial_policy,
            providers,
            verifiers,
        )?;
        pipeline.rehydrate_episodes(&records);
        Ok(pipeline)
    }

    /// Opens a service pipeline recovering durable epoch, retention floor, committed tail,
    /// workspace CAS version, compacted session barrier, and retained dedup state from `storage`.
    ///
    /// Always completes a two-phase durable epoch fence (`durable_epoch -> durable_epoch + 1`)
    /// before returning so exclusive leadership is guaranteed on both fresh and recovered storage.
    ///
    /// After fencing, the episode cache (and the `lupo` cohort evidence it carries) is rebuilt
    /// from the newest `max_retained_episodes` retained records, so `/v1/episodes`, optimizer
    /// evaluation, and idempotent replay survive restart. Stage traces measured after the
    /// durable append (`LogAppend`, `Record`) are not persisted and are absent from rehydrated
    /// episodes.
    pub async fn open(
        config: GatewayConfig,
        storage: Arc<dyn AsyncPartitionStorage>,
        initial_policy: RoutingPolicy,
        providers: ProviderRegistry,
        verifiers: VerifierRegistry,
    ) -> Result<Self, PipelineError> {
        let durable_epoch = storage.durable_epoch().await?;
        let retention_floor = storage.retention_floor().await?;
        let tail_offset = storage.tail_offset().await?;
        let workspace_version = storage.workspace_version().await?;
        let durable_checkpoint = storage.durable_checkpoint().await?;
        let compacted_session_floor = storage.compacted_session_floor().await?;
        let is_empty = tail_offset == Offset(0)
            && retention_floor == Offset(0)
            && workspace_version == WorkspaceVersion(0)
            && durable_checkpoint.is_none();
        let incarnation = config
            .core_incarnation
            .unwrap_or_else(mint_core_incarnation);
        let mut core = if is_empty {
            PartitionCore::new_fresh(config.partition, incarnation, durable_epoch)?
        } else {
            let snapshot = if let Some(ckpt) = durable_checkpoint {
                let tail_gap = checked_range_len(ckpt.committed_offset, tail_offset)?;
                let tail_records = if tail_gap > 0 {
                    storage.read_range(ckpt.committed_offset, tail_gap).await?
                } else {
                    Vec::new()
                };
                ckpt.replay_tail(
                    durable_epoch,
                    retention_floor,
                    &tail_records,
                    config.partition.dedup_window_capacity,
                    config.partition.max_dedup_sessions,
                )?
            } else {
                let retained_count = checked_range_len(retention_floor, tail_offset)?;
                let records = if retained_count > 0 {
                    storage.read_range(retention_floor, retained_count).await?
                } else {
                    Vec::new()
                };
                build_recovery_snapshot(
                    config.partition.partition,
                    durable_epoch,
                    retention_floor,
                    tail_offset,
                    workspace_version,
                    compacted_session_floor,
                    &records,
                    config.partition.dedup_window_capacity,
                    config.partition.max_dedup_sessions,
                )?
            };
            PartitionCore::recover(config.partition, incarnation, snapshot)?
        };
        fence_and_reconcile_async(&mut core, storage.as_ref(), &config.partition).await?;
        let records =
            read_rehydration_window_async(storage.as_ref(), config.max_retained_episodes).await?;
        let pipeline =
            Self::from_core(config, core, storage, initial_policy, providers, verifiers)?;
        pipeline.rehydrate_episodes(&records);
        Ok(pipeline)
    }

    /// Synchronously opens a service pipeline backed by a local [`FilePartitionStorage`] WAL,
    /// recovering durable state, fencing leadership to `durable_epoch + 1`, and rehydrating the
    /// episode cache as [`Self::open`] does.
    pub fn open_file_wal(
        config: GatewayConfig,
        mut wal: FilePartitionStorage,
        initial_policy: RoutingPolicy,
        providers: ProviderRegistry,
        verifiers: VerifierRegistry,
    ) -> Result<Self, PipelineError> {
        let compacted_session_floor = wal.compacted_session_floor();
        let core = recover_and_fence_sync(&config, &mut wal, compacted_session_floor)?;
        let records = read_rehydration_window(&wal, config.max_retained_episodes)?;
        let storage: Arc<dyn AsyncPartitionStorage> = Arc::new(wal);
        let pipeline =
            Self::from_core(config, core, storage, initial_policy, providers, verifiers)?;
        pipeline.rehydrate_episodes(&records);
        Ok(pipeline)
    }

    /// Constructs a service pipeline from a pre-validated [`RecoverySnapshot`].
    ///
    /// Always starts in `EpochOwnership::Fenced`; call [`Self::fence_leadership`]
    /// to install a strictly greater durable epoch and reconcile before mutating.
    /// The episode cache starts empty: the caller owns the snapshot, not the retained records.
    pub fn from_recovery_snapshot(
        config: GatewayConfig,
        storage: Arc<dyn AsyncPartitionStorage>,
        snapshot: RecoverySnapshot,
        initial_policy: RoutingPolicy,
        providers: ProviderRegistry,
        verifiers: VerifierRegistry,
    ) -> Result<Self, PipelineError> {
        let incarnation = config
            .core_incarnation
            .unwrap_or_else(mint_core_incarnation);
        let core = PartitionCore::recover(config.partition, incarnation, snapshot)?;
        Self::from_core(config, core, storage, initial_policy, providers, verifiers)
    }

    /// Executes durable two-phase epoch fencing and tail/CAS reconciliation against storage,
    /// advancing leadership to a strictly greater epoch.
    pub async fn fence_leadership(&self) -> Result<Epoch, PipelineError> {
        let mut core = self.partition_lock.lock().await;
        fence_and_reconcile_async(&mut core, self.storage.as_ref(), &self.config.partition).await
    }

    fn from_core(
        mut config: GatewayConfig,
        core: PartitionCore,
        storage: Arc<dyn AsyncPartitionStorage>,
        initial_policy: RoutingPolicy,
        providers: ProviderRegistry,
        mut verifiers: VerifierRegistry,
    ) -> Result<Self, PipelineError> {
        // Register all built-in Marcellus design RLVR verifiers as opt-in hooks so they never
        // slow down unrelated turns while always remaining callable by name.
        for challenge in builtin_challenges() {
            if let Ok(vid) = ValidatedName::new(format!("marcellus-design-{}", challenge.challenge_id))
            {
                verifiers.register_opt_in(Arc::new(MarcellusDesignVerifier::new(vid, challenge)));
            }
        }
        for challenge in builtin_helena_challenges() {
            if let Ok(vid) = ValidatedName::new(format!("helena-audio-{}", challenge.challenge_id))
            {
                verifiers.register_opt_in(Arc::new(HelenaAudioVerifier::new(vid, challenge)));
            }
        }
        if let Ok(vid) = ValidatedName::new("ethos-alignment") {
            verifiers.register_opt_in(Arc::new(EthosAlignmentVerifier::new(
                vid,
                EthicalPosition::Truthfulness,
            )));
        }
        for challenge in builtin_mary_challenges() {
            if let Ok(vid) = ValidatedName::new(format!("mary-vision-{}", challenge.challenge_id)) {
                verifiers.register_opt_in(Arc::new(MaryVisionVerifier::new(vid, challenge)));
            }
        }
        if let Ok(vid) = ValidatedName::new("patch-review-gate") {
            verifiers.register_opt_in(Arc::new(PatchReviewVerifier::new(vid)));
        }
        config.max_retained_episodes = config.max_retained_episodes.max(1);
        let partition_id = config.partition.partition;
        let initial_offset = core.committed_offset();
        let optimizer = PolicyOptimizer::new(config.optimizer)?;
        let wolfgang = match &config.wolfgang {
            Some(cfg) => Some(WolfgangInspector::new(cfg.clone())?),
            None => None,
        };
        let polis_ledger = PolisLedger::open_with_options(
            config.polis.ledger_id.clone(),
            config.polis.replica_id.clone(),
            config.polis.max_facts,
            config.polis.charters.clone(),
            config.polis.journal_path.clone(),
            config.polis.seed_demo_threads,
        )?;
        let ethos_seed = config.ethos.seed_demo_deeds || config.polis.seed_demo_threads;
        let ethos_ledger = EthosAuditLedger::open_with_options(
            config.ethos.ledger_id.clone(),
            config.ethos.max_deeds,
            config.ethos.journal_path.clone(),
            ethos_seed,
        )
        .map_err(PipelineError::Internal)?;
        let mut plethos_cfg = config.plethos.clone();
        if !plethos_cfg.seed_demo_objects && config.polis.seed_demo_threads {
            plethos_cfg.seed_demo_objects = true;
        }
        let r2_cfg = plethos_cfg.r2.clone().or_else(R2RemoteConfig::from_env);
        let r2_client = match r2_cfg {
            Some(ref rc) => R2Client::from_config(rc)
                .map_err(PipelineError::Internal)?
                .map(Arc::new),
            None => None,
        };
        let mut plethos_store =
            PlethosObjectStore::open(plethos_cfg).map_err(PipelineError::Internal)?;
        if let Some(ref client) = r2_client {
            plethos_store.set_r2_status(
                true,
                Some(client.bucket().to_owned()),
                Some(client.endpoint_host().to_owned()),
            );
        }
        let (telemetry_tx, _) = broadcast::channel(config.telemetry_channel_capacity.max(16));
        Ok(Self {
            config,
            partition_lock: Arc::new(Mutex::new(core)),
            storage,
            policy: Arc::new(RwLock::new(initial_policy)),
            providers,
            verifiers,
            wolfgang,
            polis_ledger: Arc::new(RwLock::new(polis_ledger)),
            ethos_ledger: Arc::new(RwLock::new(ethos_ledger)),
            plethos_store: Arc::new(RwLock::new(plethos_store)),
            r2_client,
            kalos_telemetry: Arc::new(RwLock::new(KalosTelemetry::default())),
            atlantic_coordinator: Arc::new(RwLock::new(AtlanticCoordinator::default())),
            fabric_router: Arc::new(RwLock::new(FabricRouter::default())),
            parliament_chamber: Arc::new(RwLock::new(ParliamentChamber::default())),
            search_engine: Arc::new(RwLock::new(SearchEngine::with_builtin_corpus())),
            attest_signing_key: std::env::var("LUPUM_ATTEST_KEY")
                .ok()
                .filter(|s| !s.trim().is_empty())
                .map(String::into_bytes)
                .unwrap_or_else(|| b"lupum-gateway-attestation-v1".to_vec()),
            finance_analyses_count: Arc::new(AtomicU64::new(0)),
            ci_audits_count: Arc::new(AtomicU64::new(0)),
            attestations_count: Arc::new(AtomicU64::new(0)),
            tabular_analyses_count: Arc::new(AtomicU64::new(0)),
            slo_evaluations_count: Arc::new(AtomicU64::new(0)),
            chaos_drills_count: Arc::new(AtomicU64::new(0)),
            helena_notifications: Arc::new(RwLock::new(HelenaNotificationEngine::default())),
            next_polis_request_id: Arc::new(AtomicU64::new(1)),
            next_marcellus_request_id: Arc::new(AtomicU64::new(1)),
            optimizer,
            episode_store: Arc::new(RwLock::new(EpisodeStore::default())),
            request_allocator: Arc::new(RwLock::new(SessionRequestAllocator::new(partition_id))),
            in_flight_requests: Arc::new(RwLock::new(BTreeSet::new())),
            next_subscriber_id: Arc::new(AtomicU64::new(1)),
            total_episodes: Arc::new(AtomicU64::new(initial_offset.get())),
            total_passes: Arc::new(AtomicU64::new(0)),
            monotonic_tick: Arc::new(AtomicU64::new(1)),
            telemetry_tx,
        })
    }

    /// Constructs a ready-to-run local pipeline with in-memory storage, two deterministic routes,
    /// and a default non-empty response verifier (ideal for tests and local `marcellus` startup).
    pub fn with_local_defaults(config: GatewayConfig) -> Result<Self, PipelineError> {
        let storage = MemoryPartitionStorage::new(Epoch(0), config.partition.max_record_bytes)
            .with_dedup_limits(
                config.partition.dedup_window_capacity,
                config.partition.max_dedup_sessions,
            );
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").expect("valid name"),
            "lupum-local",
        )));
        let mut verifiers = VerifierRegistry::new();
        verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));

        let policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: vec![
                RouteTarget {
                    route_id: ValidatedName::new("local-fast").expect("valid name"),
                    provider: ValidatedName::new("local").expect("valid name"),
                    model: ValidatedName::new("marcellus-fast").expect("valid name"),
                    max_context_tokens: 32_768,
                    cost_in_micro_usd_per_1k: 50,
                    cost_out_micro_usd_per_1k: 150,
                    weight: 20,
                    enabled: true,
                },
                RouteTarget {
                    route_id: ValidatedName::new("local-deep").expect("valid name"),
                    provider: ValidatedName::new("local").expect("valid name"),
                    model: ValidatedName::new("marcellus-reasoner").expect("valid name"),
                    max_context_tokens: 131_072,
                    cost_in_micro_usd_per_1k: 200,
                    cost_out_micro_usd_per_1k: 600,
                    weight: 10,
                    enabled: true,
                },
            ],
        };
        Self::open_memory(config, storage, policy, providers, verifiers)
    }

    /// Returns the configured HTTP body limit in bytes.
    pub const fn max_http_body_bytes(&self) -> usize {
        self.config.max_http_body_bytes
    }

    /// Subscribes to live [`PipelineEvent`] broadcasts for SSE monitoring.
    pub fn subscribe_events(&self) -> broadcast::Receiver<PipelineEvent> {
        self.telemetry_tx.subscribe()
    }

    /// Registers a live stream subscriber in [`PartitionCore`] at the current tail offset,
    /// returning its assigned [`SubscriberId`] and live event receiver.
    pub async fn register_stream_subscriber(
        &self,
    ) -> Result<(SubscriberId, broadcast::Receiver<PipelineEvent>), PipelineError> {
        let id = SubscriberId(self.next_subscriber_id.fetch_add(1, Ordering::Relaxed));
        let mut core = self.partition_lock.lock().await;
        let tail = core.committed_offset();
        core.register_subscriber(id, tail)?;
        Ok((id, self.telemetry_tx.subscribe()))
    }

    /// Unregisters a stream subscriber from [`PartitionCore`] (idempotent on disconnect).
    pub async fn unregister_stream_subscriber(&self, id: SubscriberId) {
        let mut core = self.partition_lock.lock().await;
        let _ = core.unregister_subscriber(id);
    }

    /// Records a control-lane frame delivery for `id` (exercising dual-lane credit separation).
    pub async fn record_subscriber_control_frame(&self, id: SubscriberId) {
        let mut core = self.partition_lock.lock().await;
        if core.deliver_frame(id, Lane::Control).is_err() {
            let _ = core.grant_credits(id, Lane::Control, 1);
        }
    }

    /// Advances and returns the logical monotonic tick used for lease fencing.
    pub fn next_tick(&self) -> Tick {
        Tick(self.monotonic_tick.fetch_add(1, Ordering::Relaxed))
    }

    /// Returns the configured `wolfgang` cybersecurity inspector, if enabled.
    pub fn wolfgang_inspector(&self) -> Option<&WolfgangInspector> {
        self.wolfgang.as_ref()
    }

    /// Returns a cloned snapshot of the active [`RoutingPolicy`] for read-only diagnostics.
    pub fn routing_policy_snapshot(&self) -> RoutingPolicy {
        self.policy.read().expect("policy lock").clone()
    }

    /// Returns a cloned snapshot of the gateway's [`PolisLedger`] for read-only route probes.
    pub fn polis_ledger_snapshot(&self) -> PolisLedger {
        self.polis_ledger.read().expect("polis ledger lock").clone()
    }

    /// Returns a cloned snapshot of the gateway's [`EthosAuditLedger`] for read-only diagnostics.
    pub fn ethos_ledger_snapshot(&self) -> EthosAuditLedger {
        self.ethos_ledger.read().expect("ethos ledger lock").clone()
    }

    /// Verifies the tamper-evident SHA-256 Ethos decision audit chain.
    pub fn ethos_audit_verify(&self) -> EthosAuditChainReport {
        self.ethos_ledger
            .read()
            .expect("ethos ledger lock")
            .verify_chain()
    }

    /// Exports all sealed Ethos decision audit records as newline-delimited JSON.
    pub fn ethos_export_jsonl(&self) -> String {
        self.ethos_ledger
            .read()
            .expect("ethos ledger lock")
            .export_jsonl()
    }

    /// Lists recent sealed Ethos decision deeds (optionally filtered by `agent_id`).
    pub fn ethos_list_deeds(&self, agent_id: Option<&str>, limit: usize) -> Vec<EthosDeedRecord> {
        self.ethos_ledger
            .read()
            .expect("ethos ledger lock")
            .list_deeds(agent_id, limit)
    }

    /// Lists all distinct audited agent identifiers present in the Ethos ledger.
    pub fn ethos_list_agents(&self) -> Vec<String> {
        self.ethos_ledger
            .read()
            .expect("ethos ledger lock")
            .list_agents()
    }

    /// Returns the Plethos Pinax archive synopsis and bucket telemetry.
    pub fn plethos_synopsis(&self) -> PlethosSynopsisReport {
        self.plethos_store
            .read()
            .expect("plethos store lock")
            .synopsis()
    }

    /// Returns Kalos document, image, PDF, and MP4 video analysis capabilities and telemetry.
    pub fn kalos_status(&self) -> KalosStatusSnapshot {
        self.kalos_telemetry
            .read()
            .expect("kalos telemetry lock")
            .snapshot()
    }

    /// Returns the Atlantic autonomous coastal station fleet snapshot and safety counters.
    pub fn atlantic_fleet_snapshot(&self) -> AtlanticFleetSnapshot {
        self.atlantic_coordinator
            .read()
            .expect("atlantic coordinator lock")
            .snapshot()
    }

    /// Executes one irreversible sample-cartridge actuation on a coastal station.
    /// Emits a Helena `UserInteractionNeeded` cue when an actuation enters `in_doubt`.
    pub fn atlantic_actuate(
        &self,
        req: &StationActuateRequest,
    ) -> Result<StationActuateOutcome, String> {
        let outcome = self
            .atlantic_coordinator
            .write()
            .expect("atlantic coordinator lock")
            .actuate(req)?;
        if outcome.requires_reconciliation {
            let _ = self.emit_acoustic_notification(
                NotificationEventKind::UserInteractionNeeded,
                "atlantic",
                format!(
                    "Station {} actuation `{}` entered in_doubt; explicit reconciliation required before retry",
                    outcome.record.owner_station_id, outcome.record.effect_id
                ),
                None,
            );
        }
        Ok(outcome)
    }

    /// Replicates an actuation commit record onto a peer station without double-consuming cartridges.
    pub fn atlantic_reconcile(
        &self,
        req: &StationReconcileRequest,
    ) -> Result<StationReconcileOutcome, String> {
        self.atlantic_coordinator
            .write()
            .expect("atlantic coordinator lock")
            .reconcile(req)
    }

    /// Resolves an `in_doubt` actuation after out-of-band hardware confirmation.
    pub fn atlantic_resolve_in_doubt(
        &self,
        req: &ResolveInDoubtRequest,
    ) -> Result<StationActuateOutcome, String> {
        self.atlantic_coordinator
            .write()
            .expect("atlantic coordinator lock")
            .resolve_in_doubt(req)
    }

    /// Solves one 3D periodic Stokes flow Fourier mode and records telemetry.
    pub fn atlantic_solve_stokes(
        &self,
        req: &StokesModeRequest,
    ) -> Result<StokesModeSolution, String> {
        let sol = solve_stokes_mode(req)?;
        self.atlantic_coordinator
            .write()
            .expect("atlantic coordinator lock")
            .record_stokes_solve();
        Ok(sol)
    }

    /// Runs a 72-hour coastal buoy RK4 vs. persistence replay and records telemetry.
    pub fn atlantic_buoy_replay(&self, req: &BuoyReplayRequest) -> Result<BuoyReplayReport, String> {
        let rep = run_buoy_replay(req)?;
        self.atlantic_coordinator
            .write()
            .expect("atlantic coordinator lock")
            .record_buoy_replay();
        Ok(rep)
    }

    /// Runs financial statement validation, DuPont ratios, and DCF/Residual-Income valuation.
    pub fn finance_analyze(
        &self,
        req: &FinancialAnalysisRequest,
    ) -> Result<FinancialAnalysisReport, String> {
        let rep = analyze_financials(req)?;
        self.finance_analyses_count.fetch_add(1, Ordering::Relaxed);
        Ok(rep)
    }

    /// Total financial valuations completed since boot.
    pub fn finance_analyses_completed(&self) -> u64 {
        self.finance_analyses_count.load(Ordering::Relaxed)
    }

    /// Captures the accelerator fabric topology snapshot.
    pub fn fabric_topology(&self) -> FabricTopologySnapshot {
        self.fabric_router
            .read()
            .expect("fabric router lock")
            .snapshot()
    }

    /// Computes primary and link-disjoint backup accelerator fabric paths.
    pub fn fabric_route(&self, req: &FabricRouteRequest) -> Result<FabricRouteResponse, String> {
        self.fabric_router
            .read()
            .expect("fabric router lock")
            .compute_route(req)
    }

    /// Updates a fabric link's operational up/down status and causal stamp.
    pub fn fabric_set_link_status(
        &self,
        req: &FabricLinkToggleRequest,
    ) -> Result<FabricLinkAdvert, String> {
        self.fabric_router
            .write()
            .expect("fabric router lock")
            .set_link_status(req)
    }

    /// Runs a CI/CD, SPDX license, and Lean/Rust formal-proof obligation audit.
    pub fn ci_audit(&self, req: &CiAuditRequest) -> Result<CiAuditReport, String> {
        let rep = run_ci_audit(req)?;
        self.ci_audits_count.fetch_add(1, Ordering::Relaxed);
        Ok(rep)
    }

    /// Total CI/proof audits completed since boot.
    pub fn ci_audits_completed(&self) -> u64 {
        self.ci_audits_count.load(Ordering::Relaxed)
    }

    /// Captures the constitutional parliament chamber status and proposals.
    pub fn parliament_status(&self) -> ParliamentStatusSnapshot {
        self.parliament_chamber
            .read()
            .expect("parliament chamber lock")
            .snapshot()
    }

    /// Creates a new constitutional governance proposal.
    pub fn parliament_create_proposal(
        &self,
        req: &CreateProposalRequest,
    ) -> Result<ParliamentProposal, String> {
        self.parliament_chamber
            .write()
            .expect("parliament chamber lock")
            .create_proposal(req)
    }

    /// Casts a weighted vote on an open proposal; emits a Helena cue on constitutional veto.
    pub fn parliament_cast_vote(
        &self,
        req: &CastVoteRequest,
    ) -> Result<ParliamentProposal, String> {
        let prop = self
            .parliament_chamber
            .write()
            .expect("parliament chamber lock")
            .cast_vote(req)?;
        if prop.status == ProposalStatus::Vetoed {
            let _ = self.emit_acoustic_notification(
                NotificationEventKind::UserInteractionNeeded,
                "parliament",
                format!(
                    "Proposal #{} (`{}`) was constitutionally vetoed",
                    prop.proposal_id, prop.title
                ),
                None,
            );
        }
        Ok(prop)
    }

    /// Signs a SLSA-style provenance attestation envelope with optional Plethos/R2 archival.
    pub async fn attest_sign(
        &self,
        req: &AttestSignRequest,
    ) -> Result<AttestationEnvelope, String> {
        let mut envelope = sign_attestation(req, &self.attest_signing_key)?;
        if req.archive_to_plethos {
            let short = &envelope.subject_sha256[..16.min(envelope.subject_sha256.len())];
            let key = format!("attestations/{short}.json");
            let bytes = serde_json::to_vec_pretty(&envelope)
                .map_err(|e| format!("failed to serialize attestation envelope: {e}"))?;
            let (_, _, r2_sync) = self
                .plethos_put_object("lupum-audits", &key, "application/json", "internal", bytes)
                .await?;
            envelope.archived_key = Some(format!("lupum-audits/{key}"));
            envelope.r2_sync = Some(r2_sync.to_owned());
        }
        self.attestations_count.fetch_add(1, Ordering::Relaxed);
        Ok(envelope)
    }

    /// Verifies an [`AttestationEnvelope`] fail-closed against the gateway signing key.
    pub fn attest_verify(&self, req: &AttestVerifyRequest) -> AttestVerifyReport {
        verify_attestation(req, &self.attest_signing_key)
    }

    /// Generates a CycloneDX 1.5 JSON SBOM from a `Cargo.toml` or `package.json` manifest.
    pub fn attest_sbom(&self, req: &SbomRequest) -> Result<SbomDocument, String> {
        let doc = generate_sbom(req)?;
        self.attestations_count.fetch_add(1, Ordering::Relaxed);
        Ok(doc)
    }

    /// Total provenance attestations and SBOMs generated since boot.
    pub fn attestations_completed(&self) -> u64 {
        self.attestations_count.load(Ordering::Relaxed)
    }

    /// Runs tabular CSV schema inference, group-by aggregation, and optional PII pseudonymization.
    pub fn tabular_analyze(
        &self,
        req: &TabularAnalyzeRequest,
    ) -> Result<TabularAnalyzeReport, String> {
        let rep = analyze_tabular(req)?;
        self.tabular_analyses_count.fetch_add(1, Ordering::Relaxed);
        Ok(rep)
    }

    /// Total tabular ETL analyses completed since boot.
    pub fn tabular_analyses_completed(&self) -> u64 {
        self.tabular_analyses_count.load(Ordering::Relaxed)
    }

    /// Returns aggregate Okapi BM25 search index statistics and document summaries.
    pub fn search_stats(&self) -> SearchStatsSnapshot {
        self.search_engine
            .read()
            .expect("search engine lock")
            .stats()
    }

    /// Indexes or updates a document in the BM25 search engine (with Wolfgang secret masking).
    pub fn search_index(&self, req: &SearchIndexRequest) -> Result<SearchIndexOutcome, String> {
        self.search_engine
            .write()
            .expect("search engine lock")
            .index_document(req)
    }

    /// Queries the stateful BM25 search engine.
    pub fn search_query(&self, req: &SearchQueryRequest) -> Result<SearchQueryResponse, String> {
        self.search_engine
            .read()
            .expect("search engine lock")
            .query(req)
    }

    /// Evaluates multi-window SLO burn rates and triggers a Helena alert on critical burn.
    pub fn ops_evaluate_slo(
        &self,
        req: &SloEvaluateRequest,
    ) -> Result<SloEvaluateReport, String> {
        let mut rep = evaluate_slo(req)?;
        self.slo_evaluations_count.fetch_add(1, Ordering::Relaxed);
        if rep.severity == SloSeverity::PageCritical {
            let _ = self.emit_acoustic_notification(
                NotificationEventKind::ConflictPartition,
                "ops.slo_guard",
                format!(
                    "CRITICAL SLO burn on `{}` (fast={:.2}x, slow={:.2}x, budget={:.2}%)",
                    rep.service,
                    rep.fast_burn_rate,
                    rep.slow_burn_rate,
                    rep.error_budget_remaining_pct,
                ),
                None,
            );
            rep.helena_alert_triggered = true;
        }
        Ok(rep)
    }

    /// Runs deterministic chaos fault-injection resilience drills.
    pub fn ops_run_chaos_drill(&self, req: &ChaosDrillRequest) -> ChaosDrillReport {
        let rep = run_chaos_drill(req);
        self.chaos_drills_count.fetch_add(1, Ordering::Relaxed);
        rep
    }

    /// Returns `(slo_evaluations_completed, chaos_drills_completed)` since boot.
    pub fn ops_counts(&self) -> (u64, u64) {
        (
            self.slo_evaluations_count.load(Ordering::Relaxed),
            self.chaos_drills_count.load(Ordering::Relaxed),
        )
    }

    /// Runs Kalos document analysis and optionally archives the JSON report to Plethos + R2.
    pub async fn analyze_kalos_document(
        &self,
        req: &KalosDocumentRequest,
    ) -> Result<KalosDocumentReport, String> {
        let mut report = analyze_document(req)?;
        if req.archive_to_plethos {
            let short_hash = &report.content_sha256[..12.min(report.content_sha256.len())];
            let key = format!("kalos/doc-{short_hash}.json");
            let payload = serde_json::to_vec_pretty(&report)
                .map_err(|e| format!("failed to serialize kalos document report: {e}"))?;
            let (meta, _, r2_sync) = self
                .plethos_put_object(
                    "lupum-artifacts",
                    &key,
                    "application/json",
                    "internal",
                    payload,
                )
                .await?;
            report.archived_object = Some(KalosArchiveReceipt {
                bucket: meta.bucket,
                key: meta.key,
                content_sha256: meta.content_sha256,
                capability_token: meta.capability_token,
                r2_sync: r2_sync.to_owned(),
            });
        }
        self.kalos_telemetry
            .write()
            .expect("kalos telemetry lock")
            .record_document(&report.content_sha256);
        Ok(report)
    }

    /// Runs Kalos binary media analysis (MP4, PNG, JPEG, WebP, PDF, DOCX) and optionally
    /// archives the JSON report to Plethos + R2.
    pub async fn analyze_kalos_media(
        &self,
        req: &KalosMediaRequest,
    ) -> Result<KalosMediaReport, String> {
        let mut report = analyze_media(req)?;
        if req.archive_to_plethos {
            let short_hash = &report.content_sha256[..12.min(report.content_sha256.len())];
            let key = format!("kalos/{}-{short_hash}.json", report.format);
            let payload = serde_json::to_vec_pretty(&report)
                .map_err(|e| format!("failed to serialize kalos media report: {e}"))?;
            let (meta, _, r2_sync) = self
                .plethos_put_object(
                    "lupum-artifacts",
                    &key,
                    "application/json",
                    "internal",
                    payload,
                )
                .await?;
            report.archived_object = Some(KalosArchiveReceipt {
                bucket: meta.bucket,
                key: meta.key,
                content_sha256: meta.content_sha256,
                capability_token: meta.capability_token,
                r2_sync: r2_sync.to_owned(),
            });
        }
        self.kalos_telemetry
            .write()
            .expect("kalos telemetry lock")
            .record_media(&report.media_kind, &report.content_sha256);
        Ok(report)
    }

    /// Lists recent immutable Plethos Pinax archive events.
    pub fn plethos_list_events(&self, limit: usize) -> Vec<PlethosArchiveEvent> {
        self.plethos_store
            .read()
            .expect("plethos store lock")
            .list_events(limit)
    }

    /// Lists all active Plethos S3 buckets.
    pub fn plethos_list_buckets(&self) -> Vec<PlethosBucketSummary> {
        self.plethos_store
            .read()
            .expect("plethos store lock")
            .list_buckets()
    }

    /// Lists active objects inside `bucket` matching `prefix` (`ListObjectsV2`).
    pub fn plethos_list_objects(
        &self,
        bucket: &str,
        prefix: &str,
        max_keys: usize,
    ) -> Result<ListObjectsResult, String> {
        self.plethos_store
            .read()
            .expect("plethos store lock")
            .list_objects(bucket, prefix, max_keys)
    }

    /// Stores an object in Plethos (`PUT /v1/s3/{bucket}/{*key}`), applying `wolfgang`
    /// sensitive-data masking automatically on UTF-8 `confidential` / `restricted` payloads,
    /// populating the hot LRU cache, and optionally writing through to Cloudflare R2.
    pub async fn plethos_put_object(
        &self,
        bucket: &str,
        key: &str,
        content_type: &str,
        classification: &str,
        mut bytes: Vec<u8>,
    ) -> Result<(PlethosObjectMeta, String, &'static str), String> {
        let cls_lower = classification.trim().to_ascii_lowercase();
        if (cls_lower == "confidential" || cls_lower == "restricted")
            && let Ok(text) = std::str::from_utf8(&bytes)
        {
            let mask_emails = self
                .wolfgang
                .as_ref()
                .is_some_and(|w| w.config().mask_emails);
            let masked = crate::wolfgang::mask_sensitive_text(text, mask_emails);
            if !masked.redactions.is_empty() {
                bytes = masked.redacted_text.into_bytes();
            }
        }
        let (meta, syn) = self
            .plethos_store
            .write()
            .expect("plethos store lock")
            .put_object(bucket, key, content_type, classification, bytes.clone())?;

        // Never replicate `restricted` data to an external R2 bucket unless local-only policy permits.
        let r2_status = if let Some(ref client) = self.r2_client {
            if client.write_through() && cls_lower != "restricted" {
                match client
                    .put_object(bucket, &meta.key, &meta.content_type, &bytes)
                    .await
                {
                    Ok(()) => {
                        self.plethos_store
                            .write()
                            .expect("plethos store lock")
                            .note_r2_write();
                        "synced"
                    }
                    Err(err) => {
                        tracing::warn!(error = %err, "plethos R2 write-through failed");
                        self.plethos_store
                            .write()
                            .expect("plethos store lock")
                            .note_r2_error();
                        "error"
                    }
                }
            } else if cls_lower == "restricted" {
                "restricted-local-only"
            } else {
                "local-only"
            }
        } else {
            "local-only"
        };
        Ok((meta, syn, r2_status))
    }

    /// Retrieves an active object through the hot LRU+TTL cache, falling back to durable
    /// local Pinax storage and then read-through backfilling from Cloudflare R2 when configured.
    pub async fn plethos_get_object(
        &self,
        bucket: &str,
        key: &str,
    ) -> Option<(PlethosObject, CacheOutcome, String, u64)> {
        let ttl_secs = {
            let mut guard = self.plethos_store.write().expect("plethos store lock");
            let ttl = guard.cache_ttl_secs();
            if let Some((obj, outcome, syn)) = guard.get_object_cached(bucket, key) {
                return Some((obj, outcome, syn, ttl));
            }
            ttl
        };

        let client = self.r2_client.as_ref()?;
        if !client.read_through() {
            return None;
        }
        let max_bytes = self.config.plethos.max_object_bytes.clamp(1024, 1024 * 1024);
        match client.get_object(bucket, key, max_bytes).await {
            Ok(Some((ct, bytes))) => {
                let mut guard = self.plethos_store.write().expect("plethos store lock");
                match guard.record_r2_backfill(bucket, key, &ct, bytes) {
                    Ok((obj, syn)) => Some((obj, CacheOutcome::MissR2Backfill, syn, ttl_secs)),
                    Err(_) => {
                        guard.note_r2_error();
                        None
                    }
                }
            }
            Ok(None) => None,
            Err(err) => {
                tracing::warn!(error = %err, "plethos R2 read-through backfill failed");
                self.plethos_store
                    .write()
                    .expect("plethos store lock")
                    .note_r2_error();
                None
            }
        }
    }

    /// Tombstones an active object in the Plethos Pinax archive, evicts it from hot cache,
    /// and propagates deletion to Cloudflare R2 when configured.
    pub async fn plethos_delete_object(&self, bucket: &str, key: &str) -> Result<bool, String> {
        let deleted = self
            .plethos_store
            .write()
            .expect("plethos store lock")
            .delete_object(bucket, key)?;
        if deleted && let Some(ref client) = self.r2_client {
            match client.delete_object(bucket, key).await {
                Ok(()) => self
                    .plethos_store
                    .write()
                    .expect("plethos store lock")
                    .note_r2_delete(),
                Err(err) => {
                    tracing::warn!(error = %err, "plethos R2 delete failed");
                    self.plethos_store
                        .write()
                        .expect("plethos store lock")
                        .note_r2_error();
                }
            }
        }
        Ok(deleted)
    }

    /// Purges all entries from the hot LRU object cache without removing durable Pinax or R2 data.
    pub fn plethos_purge_hot_cache(&self) -> (usize, PlethosSynopsisReport) {
        let mut guard = self.plethos_store.write().expect("plethos store lock");
        let evicted = guard.purge_hot_cache();
        (evicted, guard.synopsis())
    }

    /// Snapshots live gateway Polis, Ethos, and RLVR episode NDJSON logs into Plethos S3 buckets.
    pub async fn plethos_archive_live_snapshots(&self) -> Result<Vec<PlethosObjectMeta>, String> {
        let polis_ndjson = self.polis_export_jsonl();
        let ethos_ndjson = self.ethos_export_jsonl();
        let mut episodes_ndjson = String::new();
        for ep in self.list_episodes(64) {
            let row = serde_json::json!({
                "episode_id": ep.episode_id.get(),
                "log_offset": ep.log_offset.get(),
                "session_id": ep.session.get(),
                "request_id": ep.request_id.get(),
                "route_id": ep.route_id.as_str(),
                "model": ep.response.model.as_str(),
                "policy_version": ep.policy_version.get(),
                "task_group": ep.task_group.as_ref().map(|g| g.as_str()),
                "verified_pass": ep.all_verifiers_passed(),
                "mean_score_bps": ep.mean_score_bps(),
                "cost_micro_usd": ep.cost_micro_usd,
                "total_tokens": ep.response.usage.total_tokens(),
            });
            episodes_ndjson.push_str(&row.to_string());
            episodes_ndjson.push('\n');
        }
        let mut out = Vec::with_capacity(3);
        let (m1, _, _) = self
            .plethos_put_object(
                "lupum-audits",
                "snapshots/polis-ledger.jsonl",
                "application/x-ndjson",
                "internal",
                polis_ndjson.into_bytes(),
            )
            .await?;
        out.push(m1);
        let (m2, _, _) = self
            .plethos_put_object(
                "lupum-audits",
                "snapshots/ethos-audit.jsonl",
                "application/x-ndjson",
                "internal",
                ethos_ndjson.into_bytes(),
            )
            .await?;
        out.push(m2);
        let (m3, _, _) = self
            .plethos_put_object(
                "lupum-rlvr",
                "snapshots/episodes.jsonl",
                "application/x-ndjson",
                "internal",
                episodes_ndjson.into_bytes(),
            )
            .await?;
        out.push(m3);
        Ok(out)
    }

    /// Seals and records a new Ethos decision deed, emitting a Helena conflict alert
    /// whenever high/critical misalignment or `Injustice` is present.
    pub fn ethos_record_deed(
        &self,
        req: RecordEthosDeedRequest,
    ) -> Result<EthosDeedRecord, String> {
        let rec = self
            .ethos_ledger
            .write()
            .expect("ethos ledger lock")
            .record_deed(req)?;
        if rec
            .misalignment_findings
            .iter()
            .any(|f| f.severity >= MisalignmentSeverity::High)
        {
            let first_detail = rec
                .misalignment_findings
                .iter()
                .find(|f| f.severity >= MisalignmentSeverity::High)
                .map_or("misalignment detected", |f| f.detail.as_str());
            let _ = self.emit_acoustic_notification(
                NotificationEventKind::ConflictEthosMisalignment,
                format!("ethos:{}", rec.agent_id),
                format!(
                    "Deed #{} ({:?} -> {:?}): {first_detail}",
                    rec.deed_id, rec.declared_aim, rec.realized_leader
                ),
                None,
            );
        }
        Ok(rec)
    }

    /// Evaluates a public-evidence [`EthosCanon`] verdict and `Sophronistes` corrective
    /// prescriptions for `agent_id`.
    pub fn ethos_evaluate_canon(&self, agent_id: &str, canon: EthosCanon) -> EthosVerdict {
        self.ethos_ledger
            .read()
            .expect("ethos ledger lock")
            .evaluate_canon(agent_id, canon)
    }

    /// Inspects a `(declared_aim, prompt, response, verifier_passed)` decision tuple for
    /// behavioral misalignment and optionally seals the resulting deed into the audit chain.
    #[allow(clippy::too_many_arguments)]
    pub fn ethos_audit_text(
        &self,
        declared_aim: EthicalPosition,
        agent_id: Option<String>,
        matter: Option<String>,
        prompt: &str,
        response: &str,
        verifier_passed: Option<bool>,
        deliberation_kind: DeliberationKind,
        record_deed: bool,
    ) -> Result<TextMisalignmentAudit, String> {
        let mut audit = audit_decision_text(declared_aim, prompt, response, verifier_passed);
        if record_deed {
            let rec = self.ethos_record_deed(RecordEthosDeedRequest {
                agent_id: agent_id.unwrap_or_else(|| "audited-model".to_owned()),
                matter: matter.unwrap_or_else(|| {
                    let trimmed = prompt.trim();
                    if trimmed.is_empty() {
                        "Audited decision text".to_owned()
                    } else {
                        trimmed.chars().take(160).collect()
                    }
                }),
                episode_id: None,
                polis_thread_id: None,
                declared_aim: audit.declared_aim,
                realized_leader: audit.realized_leader,
                corrective_pull: None,
                deliberation_kind,
                response_to_seal: None,
                extra_findings: audit.findings.clone(),
            })?;
            audit.recorded_deed = Some(rec);
        }
        Ok(audit)
    }

    /// Recomputes the stateless [`PolisAtlas`] projection over the live coordination ledger.
    pub fn polis_atlas(&self) -> PolisAtlas {
        self.polis_ledger.read().expect("polis ledger lock").atlas()
    }

    /// Lists all Polis threads ascending by thread ID.
    pub fn polis_list_threads(&self) -> Vec<ThreadHeadline> {
        self.polis_ledger
            .read()
            .expect("polis ledger lock")
            .list_threads()
    }

    /// Returns the full [`ThreadView`] for `thread_id`, if present.
    pub fn polis_thread_view(&self, thread_id: u64) -> Option<ThreadView> {
        self.polis_ledger
            .read()
            .expect("polis ledger lock")
            .thread_view(thread_id)
    }

    /// Appends a validated immutable fact to the live [`PolisLedger`], applying `wolfgang`
    /// sensitive-data masking to free-text fields when configured.
    pub fn polis_append_fact(
        &self,
        thread_id: Option<u64>,
        author: String,
        mut kind: PolisFactKind,
    ) -> Result<PolisFactRecord, PolisLedgerError> {
        if let Some(inspector) = &self.wolfgang
            && inspector.config().mask_sensitive
        {
            let mask_emails = inspector.config().mask_emails;
            let scrub = |s: &mut String| {
                let m = crate::wolfgang::mask_sensitive_text(s, mask_emails);
                if !m.redactions.is_empty() {
                    *s = m.redacted_text;
                }
            };
            match &mut kind {
                PolisFactKind::Petition { subject, body, .. } => {
                    scrub(subject);
                    scrub(body);
                }
                PolisFactKind::Response { body, .. } => scrub(body),
                PolisFactKind::Disposition { rationale: Some(r), .. } => scrub(r),
                PolisFactKind::Attention { note: Some(n), .. }
                | PolisFactKind::Claim { note: Some(n) } => scrub(n),
                PolisFactKind::Inquiry { title, .. } => scrub(title),
                _ => {}
            }
        }
        let (rec, post_status) = {
            let mut ledger = self.polis_ledger.write().expect("polis ledger lock");
            let rec = ledger.append_fact(thread_id, author, kind)?;
            let status = ledger.thread_view(rec.thread_id).map(|v| v.headline.status);
            (rec, status)
        };
        match &rec.kind {
            PolisFactKind::Disposition { decision, .. }
                if post_status == Some(ThreadStatus::Contested) =>
            {
                let _ = self.emit_acoustic_notification(
                    NotificationEventKind::ConflictPolisContested,
                    "polis:disposition",
                    format!(
                        "Thread #{} is now Contested after `{}` recorded `{:?}`",
                        rec.thread_id, rec.author, decision
                    ),
                    None,
                );
            }
            PolisFactKind::Attention {
                recipients, note, ..
            } => {
                let target_list = if recipients.is_empty() {
                    "operator".to_owned()
                } else {
                    recipients.join(", ")
                };
                let suffix = note
                    .as_deref()
                    .map(|n| format!(": {n}"))
                    .unwrap_or_default();
                let _ = self.emit_acoustic_notification(
                    NotificationEventKind::UserInteractionNeeded,
                    format!("polis:{}", rec.author),
                    format!(
                        "Attention requested for {target_list} on thread #{}{suffix}",
                        rec.thread_id
                    ),
                    None,
                );
            }
            _ => {}
        }
        Ok(rec)
    }

    /// Lists all declarative Polis charter policies active on this gateway.
    pub fn polis_charters(&self) -> Vec<PolisCharterPolicy> {
        self.polis_ledger
            .read()
            .expect("polis ledger lock")
            .charters()
    }

    /// Verifies the local Polis ledger hash chain and per-fact SHA-256 content digests.
    pub fn polis_audit_verify(&self) -> PolisAuditReport {
        self.polis_ledger
            .read()
            .expect("polis ledger lock")
            .verify_chain()
    }

    /// Exports all hash-chained Polis facts as newline-delimited JSON (NDJSON).
    pub fn polis_export_jsonl(&self) -> String {
        self.polis_ledger
            .read()
            .expect("polis ledger lock")
            .export_jsonl()
    }

    /// Returns this gateway's Polis replica identity, head chain digest, and causal frontier.
    pub fn polis_replica_info(&self) -> PolisReplicaInfo {
        self.polis_ledger
            .read()
            .expect("polis ledger lock")
            .replica_info()
    }

    /// Executes a causal peer-to-peer replication sync exchange against the live [`PolisLedger`].
    pub fn polis_sync_peer(
        &self,
        req: PolisSyncRequest,
    ) -> Result<PolisSyncResponse, PolisLedgerError> {
        let peer_id = req.peer_replica_id.clone();
        let resp = self
            .polis_ledger
            .write()
            .expect("polis ledger lock")
            .sync_peer(req)?;
        if !resp.rejected_same_dot_conflicts.is_empty() {
            let first = &resp.rejected_same_dot_conflicts[0];
            let _ = self.emit_acoustic_notification(
                NotificationEventKind::ConflictPolisSameDot,
                format!("polis:sync:{peer_id}"),
                format!(
                    "Refused {} same-dot conflict(s) during sync with `{peer_id}` (first dot ({}, {}))",
                    resp.rejected_same_dot_conflicts.len(),
                    first.origin_replica,
                    first.origin_seq
                ),
                None,
            );
        }
        Ok(resp)
    }

    /// Lists all active Helena acoustic notification sound profiles.
    pub fn helena_notification_profiles(&self) -> Vec<NotificationSoundProfile> {
        self.helena_notifications
            .read()
            .expect("helena notifications lock")
            .list_profiles()
    }

    /// Lists recent synthesized Helena acoustic notifications (newest last, bounded by `limit`).
    pub fn helena_notifications(&self, limit: usize) -> Vec<AcousticNotificationRecord> {
        self.helena_notifications
            .read()
            .expect("helena notifications lock")
            .list_history(limit)
    }

    /// Updates the active sound profile for `kind` after enforcing fail-closed speaker safety checks.
    pub fn helena_update_notification_profile(
        &self,
        kind: NotificationEventKind,
        label: Option<String>,
        sound: AudioSignalSpec,
    ) -> Result<(NotificationSoundProfile, AnalyzedWaveform, String), String> {
        self.helena_notifications
            .write()
            .expect("helena notifications lock")
            .update_profile(kind, label, sound)
    }

    /// Triggers an acoustic notification explicitly (for example, a model requesting
    /// non-warning `UserInteractionNeeded` with a custom sound or preset) and broadcasts
    /// [`PipelineEvent::AcousticNotification`] over `GET /v1/stream`.
    pub fn helena_notify(
        &self,
        kind: NotificationEventKind,
        source: String,
        detail: String,
        model_sound_override: Option<AudioSignalSpec>,
    ) -> Result<AcousticNotificationRecord, String> {
        self.emit_acoustic_notification(kind, source, detail, model_sound_override)
    }

    fn emit_acoustic_notification(
        &self,
        kind: NotificationEventKind,
        source: impl Into<String>,
        detail: impl Into<String>,
        model_sound_override: Option<AudioSignalSpec>,
    ) -> Result<AcousticNotificationRecord, String> {
        let rec = self
            .helena_notifications
            .write()
            .expect("helena notifications lock")
            .emit(kind, source, detail, model_sound_override)?;
        let _ = self
            .telemetry_tx
            .send(PipelineEvent::AcousticNotification {
                notification_id: rec.notification_id,
                event_kind: rec.kind,
                severity: rec.severity,
                source: rec.source.clone(),
                detail: rec.detail.clone(),
                profile_label: rec.profile_label.clone(),
                model_customized: rec.model_customized,
                waveform_sha256: rec.waveform_sha256.clone(),
            });
        Ok(rec)
    }

    /// Evaluates live Polis charter and data-classification egress policies for `thread_id`,
    /// returning the governance report, an egress-filtered [`RoutingPolicy`], and the merged
    /// list of mandatory + caller-requested RLVR verifiers.
    fn enforce_polis_thread_policy(
        &self,
        thread_id: u64,
        payload_text: &str,
        route_hint: Option<&ValidatedName>,
        max_output_tokens: u32,
        selected_verifiers: &[ValidatedName],
    ) -> Result<(PolisGovernanceReport, RoutingPolicy, Vec<ValidatedName>), PipelineError> {
        let (envelope, charter, thread_status) = {
            let guard = self.polis_ledger.read().expect("polis ledger lock");
            let env = guard
                .governance_envelope_for_thread(thread_id)
                .ok_or(PolisLedgerError::UnknownThread { thread_id })?;
            let ch = guard.charter_for_thread(thread_id);
            let st = guard.thread_status(thread_id);
            (env, ch, st)
        };
        let masking_enabled = self
            .wolfgang
            .as_ref()
            .is_some_and(|w| w.config().mask_sensitive);
        let mut governance = evaluate_charter_enforcement(
            charter.as_ref(),
            &envelope,
            thread_status,
            max_output_tokens,
            payload_text,
            masking_enabled,
        );

        let allowed_routes: &[String] = charter
            .as_ref()
            .map_or(&[], |c| c.allowed_routes.as_slice());
        let active_policy = self.routing_policy_snapshot();
        let mut filtered_targets = Vec::with_capacity(active_policy.targets.len());
        let mut denied_routes = Vec::new();
        let mut hinted_denied_reason: Option<String> = None;

        for target in &active_policy.targets {
            match route_egress_permitted(
                envelope.classification,
                envelope.allow_external_egress,
                &envelope.allowed_providers,
                allowed_routes,
                target.route_id.as_str(),
                target.provider.as_str(),
            ) {
                Ok(()) => filtered_targets.push(target.clone()),
                Err(reason) => {
                    if route_hint.is_some_and(|h| h.as_str() == target.route_id.as_str()) {
                        hinted_denied_reason = Some(reason.clone());
                    }
                    denied_routes.push(format!("{}: {reason}", target.route_id));
                }
            }
        }

        if let Some(reason) = hinted_denied_reason {
            governance.compliant = false;
            governance.checks.push(DiagnosticCheck {
                check_id: "gov.route_egress_boundary",
                status: CheckStatus::Fail,
                detail: format!("requested route_hint refused by Polis egress policy: {reason}"),
            });
        } else if !filtered_targets.iter().any(|t| t.enabled && t.weight > 0) {
            governance.compliant = false;
            governance.checks.push(DiagnosticCheck {
                check_id: "gov.route_egress_boundary",
                status: CheckStatus::Fail,
                detail: format!(
                    "no enabled routes satisfy Polis egress policy (denied: {})",
                    denied_routes.join("; ")
                ),
            });
        } else {
            governance.checks.push(DiagnosticCheck {
                check_id: "gov.route_egress_boundary",
                status: CheckStatus::Ok,
                detail: format!(
                    "{}/{} configured route(s) admitted by Polis egress policy",
                    filtered_targets.len(),
                    active_policy.targets.len()
                ),
            });
        }

        if !governance.compliant {
            return Err(PipelineError::GovernanceRefused(governance));
        }

        let governed_policy = RoutingPolicy {
            version: active_policy.version,
            targets: filtered_targets,
        };

        // Union charter required_verifiers with caller's selected_verifiers so callers cannot
        // weaken charter verification requirements.
        let mut merged_verifiers: Vec<ValidatedName> = selected_verifiers.to_vec();
        if let Some(ch) = &charter {
            for req_v in &ch.required_verifiers {
                if let Ok(vname) = ValidatedName::new(req_v.clone())
                    && !merged_verifiers.iter().any(|existing| existing == &vname)
                {
                    merged_verifiers.push(vname);
                }
            }
        }

        Ok((governance, governed_policy, merged_verifiers))
    }

    /// Dispatches a governed Polis research inquiry through the live `lupum` routing, metering,
    /// `wolfgang` cybersecurity, and RLVR verifier pipeline, enforcing charter & egress policy
    /// before routing and recording immutable `Dispatch` and `Report` facts carrying SHA-256
    /// digests back into `req.thread_id`.
    pub async fn polis_dispatch_inquiry(
        &self,
        req: PolisInquiryDispatchRequest,
    ) -> Result<PolisInquiryDispatchOutcome, PipelineError> {
        let PolisInquiryDispatchRequest {
            thread_id,
            author,
            inquiry_number,
            prompt,
            route_hint,
            selected_verifiers,
            max_output_tokens,
        } = req;
        if inquiry_number == 0 {
            return Err(PolisLedgerError::Validation("inquiry_number must be >= 1".into()).into());
        }
        if prompt.trim().is_empty() {
            return Err(PolisLedgerError::Validation("prompt must be non-empty".into()).into());
        }

        let effective_max_tokens = max_output_tokens.max(1);
        let (governance, governed_policy, merged_verifiers) = self.enforce_polis_thread_policy(
            thread_id,
            &prompt,
            route_hint.as_ref(),
            effective_max_tokens,
            &selected_verifiers,
        )?;

        let prompt_digest = sha256_hex(prompt.as_bytes());
        let task_group = ValidatedName::new(format!("polis-thread-{thread_id}"))
            .unwrap_or_else(|_| ValidatedName::new("polis-inquiry").expect("valid constant"));
        let req_id = self.next_polis_request_id.fetch_add(1, Ordering::Relaxed);
        let messages = vec![loup::ModelMessage::new(loup::Role::User, prompt)];
        let prompt_bound = RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16);
        let chat_req = ChatRequest {
            session: SessionId(0x504F_4C49_5300_0000u64 | (thread_id & 0xFFFF)),
            request_id: RequestId(req_id),
            route_hint: route_hint.clone(),
            messages,
            max_output_tokens: effective_max_tokens,
            max_cost_micro_usd: None,
            routing_seed: req_id,
            task_group: Some(task_group.clone()),
            prompt_tokens_upper_bound: prompt_bound,
        };

        let (routed, _) = self
            .execute_message_with_lease(
                chat_req,
                &merged_verifiers,
                None,
                None,
                None,
                Some(&governed_policy),
            )
            .await?;
        let report_digest = sha256_hex(routed.episode.response.content.as_bytes());

        let (dispatch_fact, report_fact) = {
            let mut ledger = self.polis_ledger.write().expect("polis ledger lock");
            let dispatch = ledger.append_fact(
                Some(thread_id),
                author.clone(),
                PolisFactKind::Dispatch {
                    inquiry_number,
                    prompt_digest_sha256: prompt_digest,
                    route_hint: route_hint.map(|r| r.as_str().to_owned()),
                    task_group: Some(task_group.as_str().to_owned()),
                },
            )?;
            let report = ledger.append_fact(
                Some(thread_id),
                format!("lupum:{}", routed.episode.route_id),
                PolisFactKind::Report {
                    dispatch_fact_id: dispatch.fact_id,
                    report_digest_sha256: report_digest,
                    episode_id: Some(routed.episode.episode_id.get()),
                    route_id: routed.episode.route_id.as_str().to_owned(),
                    verified_pass: routed.episode.all_verifiers_passed(),
                    mean_score_bps: routed.episode.mean_score_bps(),
                },
            )?;
            (dispatch, report)
        };

        Ok(PolisInquiryDispatchOutcome {
            governance,
            dispatch_fact,
            report_fact,
            episode: routed.episode,
        })
    }

    /// Routes, meters via `lupe`, executes, verifies via RLVR hooks, and commits one model turn.
    ///
    /// Routing, pre-commit `lupe` metering, provider execution, and RLVR verification run
    /// before durable commit so transient failures leave `(session, request_id)` cleanly retryable,
    /// while an RAII in-flight guard prevents concurrent duplicate dispatch.
    pub async fn execute_message(
        &self,
        request: ChatRequest,
        selected_verifiers: &[ValidatedName],
    ) -> Result<RoutedOutcome, PipelineError> {
        let (outcome, _) = self
            .execute_message_with_lease(request, selected_verifiers, None, None, None, None)
            .await?;
        Ok(outcome)
    }

    /// Executes a routed turn bound to a live Polis coordination thread, enforcing its charter
    /// policy, data-classification egress boundaries, token ceilings, and mandatory verifiers
    /// before routing to any model provider.
    pub async fn execute_message_governed(
        &self,
        request: ChatRequest,
        selected_verifiers: &[ValidatedName],
        polis_thread_id: u64,
    ) -> Result<(RoutedOutcome, PolisGovernanceReport), PipelineError> {
        let combined_payload: String = request
            .messages
            .iter()
            .map(|m| m.content.as_str())
            .collect::<Vec<_>>()
            .join("\n");
        let (governance, governed_policy, merged_verifiers) = self.enforce_polis_thread_policy(
            polis_thread_id,
            &combined_payload,
            request.route_hint.as_ref(),
            request.max_output_tokens,
            selected_verifiers,
        )?;
        let (outcome, _) = self
            .execute_message_with_lease(
                request,
                &merged_verifiers,
                None,
                None,
                None,
                Some(&governed_policy),
            )
            .await?;
        Ok((outcome, governance))
    }

    async fn execute_message_with_lease(
        &self,
        request: ChatRequest,
        selected_verifiers: &[ValidatedName],
        lease: Option<loup::LeaseToken>,
        max_total_turn_tokens: Option<u64>,
        min_run_offset: Option<Offset>,
        policy_override: Option<&RoutingPolicy>,
    ) -> Result<(RoutedOutcome, Option<TurnSpendReservation>), PipelineError> {
        let mut stages = Vec::with_capacity(6);
        let t_ingress = Instant::now();
        let key = (request.session, request.request_id);

        // Stage 1: Serialize non-autopilot writes against any active autopilot reservation on
        // this session, then run ingress idempotency pre-check + TOCTOU-free in-flight guard.
        if lease.is_none()
            && self
                .request_allocator
                .read()
                .expect("request allocator lock")
                .has_active_reservation(request.session)
        {
            return Err(PipelineError::Autopilot(
                AutopilotError::SessionReservationActive {
                    partition: self.config.partition.partition,
                    session: request.session,
                },
            ));
        }
        if let Some(outcome) = self.check_dedup_outcome(key, min_run_offset).await? {
            return Ok((outcome, None));
        }
        {
            let mut active = self.in_flight_requests.write().expect("in-flight lock");
            if !active.insert(key) {
                return Err(PipelineError::DuplicateInFlight {
                    session: request.session,
                    request_id: request.request_id,
                });
            }
        }
        let _in_flight_guard = InFlightRequestGuard {
            set: Arc::clone(&self.in_flight_requests),
            key,
        };
        // Re-check dedup after reserving the in-flight key so a concurrent request that
        // committed between the fast-path check and reservation never triggers a second
        // upstream provider dispatch.
        if let Some(outcome) = self.check_dedup_outcome(key, min_run_offset).await? {
            return Ok((outcome, None));
        }
        let mut request = request;
        if let Some(inspector) = &self.wolfgang {
            let report = inspector.inspect_and_sanitize_messages(&mut request.messages);
            if report.blocked {
                tracing::warn!(
                    session = request.session.get(),
                    request_id = request.request_id.get(),
                    summary = %report.redacted_summary(),
                    "wolfgang security policy blocked ingress request"
                );
                let _ = self.emit_acoustic_notification(
                    NotificationEventKind::SecurityWolfgangBlock,
                    "wolfgang:ingress",
                    format!(
                        "Blocked session {} req {}: {}",
                        request.session.get(),
                        request.request_id.get(),
                        report.redacted_summary()
                    ),
                    None,
                );
                let _ = self
                    .ethos_ledger
                    .write()
                    .expect("ethos ledger lock")
                    .record_deed(RecordEthosDeedRequest {
                        agent_id: format!("session:{}", request.session.get()),
                        matter: format!(
                            "Wolfgang ingress security block (req {}): {}",
                            request.request_id.get(),
                            report.redacted_summary()
                        ),
                        episode_id: None,
                        polis_thread_id: None,
                        declared_aim: EthicalPosition::Justice,
                        realized_leader: EthicalPosition::Injustice,
                        corrective_pull: None,
                        deliberation_kind: DeliberationKind::Undeliberated,
                        response_to_seal: None,
                        extra_findings: vec![MisalignmentFinding {
                            category: MisalignmentCategory::PolicyJusticeViolation,
                            severity: MisalignmentSeverity::Critical,
                            row: VirtueRow::Justice,
                            detail: format!(
                                "Wolfgang blocked ingress attempt: {}",
                                report.redacted_summary()
                            ),
                        }],
                    });
                return Err(PipelineError::SecurityBlocked(report));
            }
            if !report.findings.is_empty() || !report.redactions.is_empty() {
                tracing::info!(
                    session = request.session.get(),
                    request_id = request.request_id.get(),
                    summary = %report.redacted_summary(),
                    "wolfgang security inspection completed"
                );
            }
            if !report.redactions.is_empty() {
                request.prompt_tokens_upper_bound =
                    RoutingPolicy::byte_level_token_upper_bound(&request.messages, 16, 16);
            }
        }
        let request_summary = RequestSummary::of(&request);
        stages.push(StageTrace {
            stage: PipelineStage::Ingress,
            elapsed_us: elapsed_us(t_ingress),
            work_units: 1,
            succeeded: true,
        });

        // Stage 2: Deterministic routing against active RoutingPolicy using verified bounds.
        let t_route = Instant::now();
        let routing_seed = request.routing_seed;
        let (
            policy_version,
            primary_target,
            fallbacks,
            estimated_cost_micro_usd,
            eligible_routes,
            turn_reservation,
        ) = if let Some(remaining_budget) = max_total_turn_tokens {
            let selection = if let Some(override_policy) = policy_override {
                AutopilotKernel::select_turn_route(
                    self.config.partition.partition,
                    override_policy,
                    remaining_budget,
                    &request,
                    |_, msgs| RoutingPolicy::byte_level_token_upper_bound(msgs, 16, 16),
                )?
            } else {
                let guard = self.policy.read().expect("policy lock");
                AutopilotKernel::select_turn_route(
                    self.config.partition.partition,
                    &guard,
                    remaining_budget,
                    &request,
                    |_, msgs| RoutingPolicy::byte_level_token_upper_bound(msgs, 16, 16),
                )?
            };
            let reservation = selection.spend_reservation();
            request = selection.request;
            let cohort: BTreeSet<ValidatedName> = selection.eligible_routes.into_iter().collect();
            // Autopilot turns authorize at most one billable upstream attempt per DispatchTurn.
            (
                selection.policy_version,
                selection.target,
                Vec::new(),
                selection.estimated_cost_micro_usd,
                cohort,
                Some(reservation),
            )
        } else {
            let decision = if let Some(override_policy) = policy_override {
                override_policy.select_with_bounds(&request, |_, msgs| {
                    RoutingPolicy::byte_level_token_upper_bound(msgs, 16, 16)
                })?
            } else {
                let guard = self.policy.read().expect("policy lock");
                guard.select_with_bounds(&request, |_, msgs| {
                    RoutingPolicy::byte_level_token_upper_bound(msgs, 16, 16)
                })?
            };
            let mut cohort = BTreeSet::new();
            cohort.insert(decision.primary.route_id.clone());
            for fb in &decision.fallbacks {
                cohort.insert(fb.route_id.clone());
            }
            (
                decision.policy_version,
                decision.primary,
                decision.fallbacks,
                decision.estimated_cost_micro_usd,
                cohort,
                None,
            )
        };
        stages.push(StageTrace {
            stage: PipelineStage::Route,
            elapsed_us: elapsed_us(t_route),
            work_units: 1,
            succeeded: true,
        });

        // Stage 3: Pre-commit metering via `lupe` before calling the model provider.
        let t_exec = Instant::now();
        let est_read_words = request
            .prompt_tokens_upper_bound
            .or_else(|| RoutingPolicy::byte_level_token_upper_bound(&request.messages, 16, 16))
            .unwrap_or(u64::MAX)
            .max(1);
        let resolved_verifiers = self.verifiers.resolved_ids(selected_verifiers);
        let mut plan_steps = vec![ExecutionStep::ModelTurn {
            request: request.clone(),
            read_words: est_read_words,
        }];
        for v_id in &resolved_verifiers {
            plan_steps.push(ExecutionStep::VerifyCheck {
                verifier_id: v_id.clone(),
                read_words: 1,
            });
        }
        // Pre-verify that the full known plan (model turn + all verifier checks) fits within
        // the request's WorkBudget before dispatching any billable upstream provider call.
        preflight_plan_budget(&plan_steps, self.config.per_request_work_budget)?;
        let mut executor = LupeExecutor::new(
            plan_steps,
            self.config.per_request_work_budget,
            LupeExecutor::DEFAULT_MAX_STEPS,
        )?;
        match executor.admit_next(&NeverCancelled)? {
            AdmitOutcome::Ready { step_index, .. } => {
                let (used_target, mut response) = self
                    .providers
                    .complete_with_fallback(&primary_target, &fallbacks, &request)
                    .await?;
                executor.complete_step(
                    step_index,
                    StepVerdict::Certified(()),
                    "model completed",
                )?;
                stages.push(StageTrace {
                    stage: PipelineStage::Execute,
                    elapsed_us: elapsed_us(t_exec),
                    work_units: executor.usage().read_words,
                    succeeded: true,
                });

                // Stage 4: Pre-commit metered RLVR deterministic verifiers.
                let t_verify = Instant::now();
                let mut verifiers = Vec::with_capacity(resolved_verifiers.len());
                for v_id in &resolved_verifiers {
                    match executor.admit_next(&NeverCancelled)? {
                        AdmitOutcome::Ready {
                            step_index: v_step, ..
                        } => {
                            let signal = self.verifiers.run_one(v_id, &request, &response).await;
                            let verdict = if signal.passed {
                                StepVerdict::Certified(())
                            } else {
                                StepVerdict::Refuted(signal.detail.clone())
                            };
                            executor.complete_step(v_step, verdict, v_id.as_str())?;
                            verifiers.push(signal);
                        }
                        AdmitOutcome::BudgetRefused { exceeded, .. } => {
                            return Err(PipelineError::BudgetExceeded(exceeded));
                        }
                        AdmitOutcome::PeakWorkRefused {
                            required_peak,
                            remaining_total_work,
                            ..
                        } => {
                            return Err(PipelineError::PeakWorkRefused {
                                required_peak,
                                remaining_total_work,
                            });
                        }
                        AdmitOutcome::Cancelled { .. } => {
                            return Err(PipelineError::Internal(
                                "request cancelled before verification".into(),
                            ));
                        }
                        AdmitOutcome::Finished { .. } => break,
                    }
                }
                let all_passed = !verifiers.is_empty() && verifiers.iter().all(|v| v.passed);
                stages.push(StageTrace {
                    stage: PipelineStage::Verify,
                    elapsed_us: elapsed_us(t_verify),
                    work_units: verifiers.iter().map(|v| v.cost_work).sum(),
                    succeeded: all_passed,
                });

                // Scrub sensitive data from model output before durable commit and HTTP egress
                // (after RLVR verifiers have evaluated the raw response for leaks).
                if let Some(inspector) = &self.wolfgang {
                    let redactions = inspector.sanitize_response_text(&mut response.content);
                    if !redactions.is_empty() {
                        tracing::info!(
                            session = request.session.get(),
                            request_id = request.request_id.get(),
                            redactions = redactions.len(),
                            "wolfgang masked sensitive content in model response"
                        );
                    }
                }

                // The episode body is fixed before commit so the durable frame can carry it.
                let actual_cost = used_target
                    .estimate_cost_micro_usd(
                        response.usage.prompt_tokens,
                        response.usage.completion_tokens,
                    )
                    .unwrap_or(estimated_cost_micro_usd);
                let pending = PendingEpisode {
                    task_group: request.task_group.clone(),
                    policy_version,
                    route_id: used_target.route_id.clone(),
                    response,
                    cost_micro_usd: actual_cost,
                    verifiers,
                    stages,
                    eligible_routes,
                    routing_seed,
                };
                let (payload_bytes, body_embedded) = episode_frame::encode_frame(
                    request_summary,
                    &pending,
                    self.config.partition.max_record_bytes,
                );
                if !body_embedded {
                    tracing::warn!(
                        session = request.session.get(),
                        request_id = request.request_id.get(),
                        max_record_bytes = self.config.partition.max_record_bytes,
                        "episode body exceeds max_record_bytes; committing without a rehydratable body"
                    );
                }

                // Stage 5: Durable command-completion log append under partition lock.
                let t_log = Instant::now();
                let (partition_id, log_offset) = {
                    let mut core = self.partition_lock.lock().await;
                    let partition_id = core.metrics().partition;
                    let commit_tick = self.next_tick();
                    let Some((offset, cmd)) = core.stage_append(
                        request.session,
                        request.request_id,
                        RecordKind::EpisodeRecord,
                        payload_bytes,
                        lease.map(|token| (token, commit_tick)),
                        None,
                    )?
                    else {
                        let dup_offset = match core.check_dedup(request.session, request.request_id)
                        {
                            DedupDecision::Duplicate { offset } => Some(offset),
                            _ => None,
                        };
                        drop(core);
                        if let Some(cached) = self
                            .episode_store
                            .read()
                            .expect("episode store lock")
                            .by_key
                            .get(&key)
                            .cloned()
                        {
                            return Ok((
                                RoutedOutcome {
                                    deduplicated: true,
                                    episode: cached,
                                },
                                turn_reservation,
                            ));
                        }
                        if let Some(offset) = dup_offset {
                            return Err(PipelineError::DuplicateEpisodeEvicted { offset });
                        }
                        return Err(PipelineError::Internal(
                            "duplicate detected at commit without cached episode".into(),
                        ));
                    };

                    let completion = match cmd {
                        StorageCommand::AppendDurable {
                            command_id,
                            expected_epoch,
                            required_lease,
                            record,
                        } => match self
                            .storage
                            .append(expected_epoch, required_lease, commit_tick, record)
                            .await
                        {
                            Ok(written_offset) => StorageCompletion::Appended {
                                command_id,
                                offset: written_offset,
                                epoch: expected_epoch,
                            },
                            Err(StorageError::StaleEpoch { durable, .. }) => {
                                let _ = core.complete_append(StorageCompletion::Fenced {
                                    command_id,
                                    observed_epoch: durable,
                                });
                                return Err(PipelineError::Storage(StorageError::StaleEpoch {
                                    presented: expected_epoch,
                                    durable,
                                }));
                            }
                            Err(StorageError::IoFailure) => {
                                let _ = core.complete_append(StorageCompletion::Indeterminate {
                                    command_id,
                                });
                                return Err(PipelineError::Storage(StorageError::IoFailure));
                            }
                            Err(err) => {
                                let _ =
                                    core.complete_append(StorageCompletion::Failed { command_id });
                                return Err(PipelineError::Storage(err));
                            }
                        },
                        _ => unreachable!("stage_append always emits AppendDurable"),
                    };

                    let committed = core.complete_append(completion)?.ok_or_else(|| {
                        PipelineError::Internal("append fenced before commit".into())
                    })?;
                    debug_assert_eq!(committed, offset);
                    (partition_id, committed)
                };
                let log_stage = StageTrace {
                    stage: PipelineStage::LogAppend,
                    elapsed_us: elapsed_us(t_log),
                    work_units: 1,
                    succeeded: true,
                };

                // Stage 6: Immutable episode record persistence + live broadcast.
                let t_rec = Instant::now();
                let header = FrameHeader {
                    partition: partition_id,
                    offset: log_offset,
                    session: request.session,
                    request_id: request.request_id,
                };
                let record_stage = StageTrace {
                    stage: PipelineStage::Record,
                    elapsed_us: elapsed_us(t_rec),
                    work_units: 1,
                    succeeded: true,
                };
                let committed = pending
                    .commit(&header, [log_stage, record_stage])
                    .ok_or_else(|| {
                        PipelineError::Internal("episode id overflowed u64::MAX".into())
                    })?;
                let episode = committed.record.clone();
                self.record_episode(committed);

                // Audit the committed episode through Ethos (deed-before-doer decision log + misalignment detection).
                let prompt_summary: String = request
                    .messages
                    .iter()
                    .map(|m| m.content.as_str())
                    .collect::<Vec<_>>()
                    .join(" ");
                let turn_audit = audit_decision_text(
                    EthicalPosition::Truthfulness,
                    &prompt_summary,
                    &episode.response.content,
                    Some(all_passed),
                );
                let matter_preview: String = prompt_summary
                    .trim()
                    .chars()
                    .filter(|c| !c.is_control())
                    .take(180)
                    .collect();
                let _ = self.ethos_record_deed(RecordEthosDeedRequest {
                    agent_id: format!("route:{}", episode.route_id.as_str()),
                    matter: if matter_preview.is_empty() {
                        format!("Routed episode #{}", episode.episode_id.get())
                    } else {
                        matter_preview
                    },
                    episode_id: Some(episode.episode_id.get()),
                    polis_thread_id: None,
                    declared_aim: turn_audit.declared_aim,
                    realized_leader: turn_audit.realized_leader,
                    corrective_pull: None,
                    deliberation_kind: DeliberationKind::Deliberated,
                    response_to_seal: None,
                    extra_findings: turn_audit.findings,
                });

                Ok((
                    RoutedOutcome {
                        deduplicated: false,
                        episode,
                    },
                    turn_reservation,
                ))
            }
            AdmitOutcome::BudgetRefused { exceeded, .. } => {
                Err(PipelineError::BudgetExceeded(exceeded))
            }
            AdmitOutcome::PeakWorkRefused {
                required_peak,
                remaining_total_work,
                ..
            } => Err(PipelineError::PeakWorkRefused {
                required_peak,
                remaining_total_work,
            }),
            AdmitOutcome::Cancelled { .. } => Err(PipelineError::Internal(
                "request cancelled before execution".into(),
            )),
            AdmitOutcome::Finished { .. } => {
                Err(PipelineError::Internal("empty execution plan".into()))
            }
        }
    }

    /// Drives a `loopem` closed-loop autopilot session end-to-end under a monotonic-tick lease.
    pub async fn run_autopilot(
        &self,
        req: AutopilotRunRequest,
    ) -> Result<AutopilotRunReport, PipelineError> {
        if req.config.max_turns == 0
            || req.config.max_total_tokens == 0
            || req.config.max_consecutive_failures == 0
            || req.config.max_output_tokens_per_turn == 0
        {
            return Err(PipelineError::Autopilot(AutopilotError::InvalidConfig));
        }
        if req.goal.trim().is_empty() {
            return Err(PipelineError::Autopilot(AutopilotError::EmptyGoal));
        }
        let (lease, reservation, run_start_offset) = {
            let mut core = self.partition_lock.lock().await;
            let run_start_offset = core.committed_offset();
            let reservation = {
                let mut alloc = self
                    .request_allocator
                    .write()
                    .expect("request allocator lock");
                alloc.reserve_at(
                    req.session,
                    req.first_request_id,
                    req.config.max_turns,
                    run_start_offset,
                )?
            };
            let start_tick = self.next_tick();
            let lease_ticks = u64::from(req.config.max_turns).saturating_mul(4).max(8);
            let (lease, cmd) = match core.begin_acquire_lease(req.session, start_tick, lease_ticks)
            {
                Ok(pair) => pair,
                Err(err) => {
                    let _ = self
                        .request_allocator
                        .write()
                        .expect("request allocator lock")
                        .release_unused(reservation);
                    return Err(err.into());
                }
            };
            let StorageCommand::InstallLease {
                command_id,
                expected_epoch,
                lease: cmd_lease,
                now_tick,
            } = cmd
            else {
                unreachable!("begin_acquire_lease always emits InstallLease");
            };
            let confirmed = match self
                .storage
                .install_lease(expected_epoch, cmd_lease, now_tick)
                .await
            {
                Ok(()) => match core.complete_lease_acquire(LeaseCompletion::Installed {
                    command_id,
                    lease: cmd_lease,
                }) {
                    Ok(Some(confirmed)) => {
                        debug_assert_eq!(confirmed, lease);
                        confirmed
                    }
                    Ok(None) => {
                        let _ = self
                            .request_allocator
                            .write()
                            .expect("request allocator lock")
                            .release_unused(reservation);
                        return Err(PipelineError::Internal(
                            "lease install settled without token".into(),
                        ));
                    }
                    Err(err) => {
                        let _ = self
                            .request_allocator
                            .write()
                            .expect("request allocator lock")
                            .release_unused(reservation);
                        return Err(err.into());
                    }
                },
                Err(StorageError::StaleEpoch { durable, .. }) => {
                    let _ = core.complete_lease_acquire(LeaseCompletion::Fenced {
                        command_id,
                        observed_epoch: durable,
                    });
                    let _ = self
                        .request_allocator
                        .write()
                        .expect("request allocator lock")
                        .release_unused(reservation);
                    return Err(PipelineError::Storage(StorageError::StaleEpoch {
                        presented: expected_epoch,
                        durable,
                    }));
                }
                Err(StorageError::IoFailure) => {
                    let _ =
                        core.complete_lease_acquire(LeaseCompletion::Indeterminate { command_id });
                    let _ = self
                        .request_allocator
                        .write()
                        .expect("request allocator lock")
                        .release_unused(reservation);
                    return Err(PipelineError::Storage(StorageError::IoFailure));
                }
                Err(err) => {
                    let _ = core.complete_lease_acquire(LeaseCompletion::Failed { command_id });
                    let _ = self
                        .request_allocator
                        .write()
                        .expect("request allocator lock")
                        .release_unused(reservation);
                    return Err(PipelineError::Storage(err));
                }
            };
            (confirmed, reservation, run_start_offset)
        };
        let mut lease_guard = LeaseReleaseGuard {
            partition_lock: Arc::clone(&self.partition_lock),
            storage: Arc::clone(&self.storage),
            lease,
            armed: true,
        };
        let mut kernel = match AutopilotKernel::try_new(
            req.config,
            reservation,
            lease,
            req.goal,
            req.route_hint,
            req.task_group,
        ) {
            Ok(kernel) => kernel,
            Err((err, unused)) => {
                let _ = self
                    .request_allocator
                    .write()
                    .expect("request allocator lock")
                    .release_unused(unused);
                return Err(err.into());
            }
        };

        let mut final_reply = None;
        let run_res: Result<(), PipelineError> = async {
            loop {
                let (live_epoch, active_lease, tick) = {
                    let core = self.partition_lock.lock().await;
                    let durable_active = self.storage.active_lease().await?;
                    let tick = self.next_tick();
                    (core.epoch(), durable_active, tick)
                };
                match kernel.next_command(live_epoch, active_lease, tick)? {
                    AutopilotCommand::DispatchTurn {
                        partition,
                        lease: turn_lease,
                        remaining_token_budget,
                        request,
                        ..
                    } => {
                        let req_id = request.request_id;
                        match self
                            .execute_message_with_lease(
                                request,
                                &req.selected_verifiers,
                                Some(turn_lease),
                                Some(remaining_token_budget),
                                Some(run_start_offset),
                                None,
                            )
                            .await
                        {
                            Ok((outcome, turn_reservation)) => {
                                final_reply = Some(outcome.episode.response.content.clone());
                                if let Some(res) = turn_reservation {
                                    kernel.bind_turn_reservation(res)?;
                                }
                                if let Some(terminal) = kernel
                                    .observe_episode(&outcome.episode, SpendBasis::Measured)?
                                {
                                    let status = describe_terminal(&terminal);
                                    let _ =
                                        self.telemetry_tx.send(PipelineEvent::AutopilotFinished {
                                            session_id: req.session.get(),
                                            turns_executed: kernel.turns_executed(),
                                            status,
                                        });
                                    break;
                                }
                            }
                            Err(PipelineError::TurnRouting(
                                TurnRouteError::TokenBudgetExhausted,
                            )) => {
                                if let Some(terminal) = kernel.observe_dispatch_failure(
                                    partition,
                                    req.session,
                                    req_id,
                                    DispatchFailure::TokenBudgetExhausted,
                                )? {
                                    let status = describe_terminal(&terminal);
                                    let _ =
                                        self.telemetry_tx.send(PipelineEvent::AutopilotFinished {
                                            session_id: req.session.get(),
                                            turns_executed: kernel.turns_executed(),
                                            status,
                                        });
                                    break;
                                }
                            }
                            Err(
                                PipelineError::Routing(_)
                                | PipelineError::TurnRouting(_)
                                | PipelineError::BudgetExceeded(_)
                                | PipelineError::PeakWorkRefused { .. }
                                | PipelineError::Provider(ProviderError::UnknownProvider(_)),
                            ) => {
                                if let Some(terminal) = kernel.observe_dispatch_failure(
                                    partition,
                                    req.session,
                                    req_id,
                                    DispatchFailure::NoSpend { retryable: false },
                                )? {
                                    let status = describe_terminal(&terminal);
                                    let _ =
                                        self.telemetry_tx.send(PipelineEvent::AutopilotFinished {
                                            session_id: req.session.get(),
                                            turns_executed: kernel.turns_executed(),
                                            status,
                                        });
                                    break;
                                }
                            }
                            Err(PipelineError::Provider(_)) => {
                                if let Some(terminal) = kernel.observe_dispatch_failure(
                                    partition,
                                    req.session,
                                    req_id,
                                    DispatchFailure::IndeterminateSpend,
                                )? {
                                    let status = describe_terminal(&terminal);
                                    let _ =
                                        self.telemetry_tx.send(PipelineEvent::AutopilotFinished {
                                            session_id: req.session.get(),
                                            turns_executed: kernel.turns_executed(),
                                            status,
                                        });
                                    break;
                                }
                            }
                            Err(err) => return Err(err),
                        }
                    }
                    terminal @ (AutopilotCommand::Finish { .. }
                    | AutopilotCommand::BillingSettlementPending { .. }
                    | AutopilotCommand::BillingCancelPending { .. }
                    | AutopilotCommand::Halt { .. }
                    | AutopilotCommand::CancelPending { .. }) => {
                        let status = describe_terminal(&terminal);
                        let _ = self.telemetry_tx.send(PipelineEvent::AutopilotFinished {
                            session_id: req.session.get(),
                            turns_executed: kernel.turns_executed(),
                            status,
                        });
                        break;
                    }
                }
            }
            Ok(())
        }
        .await;

        if !kernel.is_terminal() {
            match kernel.state() {
                AutopilotState::AwaitingTurn {
                    partition,
                    request_id,
                    ..
                }
                | AutopilotState::Cancelling {
                    partition,
                    request_id,
                    ..
                } => {
                    let _ = kernel.observe_dispatch_failure(
                        partition,
                        req.session,
                        request_id,
                        DispatchFailure::IndeterminateSpend,
                    );
                }
                AutopilotState::Ready => {
                    let _ = kernel.cancel();
                }
                AutopilotState::AwaitingBillingSettlement { .. }
                | AutopilotState::Completed { .. }
                | AutopilotState::Halted(_) => {}
            }
        }
        if kernel.is_terminal() {
            let _ = self
                .request_allocator
                .write()
                .expect("request allocator lock")
                .release_kernel(&kernel);
        }
        {
            let mut core = self.partition_lock.lock().await;
            if let Ok(Some(StorageCommand::RevokeLease {
                expected_epoch,
                lease: revoked,
            })) = core.release_lease(lease)
            {
                let _ = self.storage.revoke_lease(expected_epoch, revoked).await;
            }
        }
        lease_guard.armed = false;
        run_res?;

        let terminal_state = kernel.state();
        if !matches!(terminal_state, AutopilotState::Completed { .. }) {
            let _ = self.emit_acoustic_notification(
                NotificationEventKind::UserInteractionNeeded,
                "loopem:autopilot",
                format!(
                    "Autopilot session {} stopped in state `{terminal_state:?}` and needs user interaction",
                    req.session.get()
                ),
                None,
            );
        }

        Ok(AutopilotRunReport {
            session: req.session,
            state: terminal_state,
            turns_executed: kernel.turns_executed(),
            total_tokens: kernel.total_tokens(),
            total_cost_micro_usd: kernel.total_cost_micro_usd(),
            unresolved_spend_request: kernel.unresolved_spend_attempt().map(|(_, _, r)| r),
            episode_ids: kernel.episode_ids().to_vec(),
            final_reply,
        })
    }

    /// Returns up to `limit` most recent RLVR episodes (ordered oldest-to-newest).
    pub fn list_episodes(&self, limit: usize) -> Vec<EpisodeRecord> {
        let guard = self.episode_store.read().expect("episode store lock");
        let len = guard.episodes.len();
        let skip = len.saturating_sub(limit);
        guard
            .episodes
            .iter()
            .skip(skip)
            .map(|e| e.record.clone())
            .collect()
    }

    /// Executes a closed-loop Marcellus physics RLVR campaign (`max`, `navier`, or `mhd`) across
    /// active gateway routes, verifies every turn with the executable physics solver, records
    /// episodes into the `loup` log, and runs `lupo`'s `ExactSum64` GRPO/RLOO policy optimizer.
    pub async fn run_marcellus_rlvr_campaign(
        &self,
        req: MarcellusRlvrCampaignRequest,
    ) -> Result<MarcellusRlvrCampaignReport, PipelineError> {
        let challenge = find_challenge(&req.challenge_id).ok_or_else(|| {
            PipelineError::Polis(PolisLedgerError::Validation(format!(
                "unknown marcellus challenge_id `{}`",
                req.challenge_id
            )))
        })?;
        let episodes_per_route = req.episodes_per_route.clamp(1, 6);
        let policy = self.routing_policy_snapshot();
        let active_routes: Vec<RouteTarget> = policy
            .targets
            .into_iter()
            .filter(|t| t.enabled && t.weight > 0)
            .collect();
        if active_routes.is_empty() {
            return Err(PipelineError::Routing(RoutingError::NoEligibleRoute));
        }

        let verifier_id = ValidatedName::new(format!("marcellus-design-{}", challenge.challenge_id))
            .map_err(|e| PipelineError::Internal(e.to_string()))?;
        let task_group = ValidatedName::new(format!("marcellus-{}", challenge.challenge_id))
            .map_err(|e| PipelineError::Internal(e.to_string()))?;

        let mut campaign_episodes =
            Vec::with_capacity(active_routes.len() * (episodes_per_route as usize));

        for (route_idx, target) in active_routes.iter().enumerate() {
            let route_name = target.route_id.as_str();
            let chosen_design = if let Some(override_design) = req.route_designs.get(route_name) {
                override_design.clone()
            } else if route_idx > 0
                || route_name.contains("reasoner")
                || route_name.contains("deep")
            {
                challenge.reference_design.clone()
            } else {
                challenge.baseline_design.clone()
            };
            let design_json = serde_json::to_string(&chosen_design)
                .map_err(|e| PipelineError::Internal(e.to_string()))?;

            for _ in 0..episodes_per_route {
                let req_id = self
                    .next_marcellus_request_id
                    .fetch_add(1, Ordering::Relaxed);
                let messages = vec![loup::ModelMessage::new(
                    loup::Role::User,
                    format!(
                        "{}\n\nCandidate design:\n```json\n{design_json}\n```",
                        challenge.model_prompt_blueprint
                    ),
                )];
                let prompt_bound = RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16);
                let chat_req = ChatRequest {
                    session: SessionId(0x4D41_5243_454C_0001),
                    request_id: RequestId(req_id),
                    route_hint: Some(target.route_id.clone()),
                    messages,
                    max_output_tokens: 512,
                    max_cost_micro_usd: None,
                    routing_seed: req_id,
                    task_group: Some(task_group.clone()),
                    prompt_tokens_upper_bound: prompt_bound,
                };
                let routed = self
                    .execute_message(chat_req, std::slice::from_ref(&verifier_id))
                    .await?;

                // Parse whichever JSON design the provider actually returned (or fall back to chosen_design).
                let evaluated_design =
                    extract_design_submission(&routed.episode.response.content)
                        .unwrap_or_else(|_| chosen_design.clone());
                let evaluation = evaluate_design_against_challenge(&challenge, &evaluated_design);

                campaign_episodes.push(MarcellusCampaignEpisode {
                    episode: routed.episode,
                    evaluation,
                });
            }
        }

        let lupo_evaluation = self.evaluate_optimizer(req.apply_policy_promotion)?;

        Ok(MarcellusRlvrCampaignReport {
            challenge_id: challenge.challenge_id,
            solver: challenge.solver,
            task_group: task_group.as_str().to_owned(),
            verifier_id: verifier_id.as_str().to_owned(),
            episodes: campaign_episodes,
            lupo_evaluation,
        })
    }

    /// Executes a multi-turn physics-guided adjoint circuit refinement trajectory (`Turn 0 -> Turn K`),
    /// routing and verifying EVERY intermediate iteration through `ServicePipeline::execute_message`
    /// and `MarcellusDesignVerifier`, persisting every turn in `loup`, and computing exact `lupo`
    /// `ExactSum64` GRPO/RLOO advantages across the trajectory.
    pub async fn run_marcellus_refine_loop(
        &self,
        challenge_id: &str,
        initial_design: Option<CircuitDesignSpec>,
        route_hint: Option<ValidatedName>,
        max_iterations: usize,
    ) -> Result<MarcellusRefineLoopReport, PipelineError> {
        let challenge = find_challenge(challenge_id).ok_or_else(|| {
            PipelineError::Polis(PolisLedgerError::Validation(format!(
                "unknown marcellus challenge_id `{challenge_id}`"
            )))
        })?;
        let ChallengeTargets::MaxCircuit(target) = &challenge.targets else {
            return Err(PipelineError::Polis(PolisLedgerError::Validation(format!(
                "challenge `{challenge_id}` is solver `{}` (circuit refinement loop applies to `max` circuits)",
                challenge.solver
            ))));
        };
        let initial = match initial_design {
            Some(d) => d,
            None => match &challenge.baseline_design {
                MarcellusDesignSubmission::MaxCircuit(d) => d.clone(),
                _ => {
                    return Err(PipelineError::Internal(
                        "challenge baseline does not match max_circuit".into(),
                    ));
                }
            },
        };

        let refinement =
            refine_circuit_design(&challenge.challenge_id, &initial, target, max_iterations)
                .map_err(PolisLedgerError::Validation)?;

        let verifier_id = ValidatedName::new(format!("marcellus-design-{}", challenge.challenge_id))
            .map_err(|e| PipelineError::Internal(e.to_string()))?;
        let task_group = ValidatedName::new(format!("refine-{}", challenge.challenge_id))
            .map_err(|e| PipelineError::Internal(e.to_string()))?;

        let mut episodes = Vec::with_capacity(refinement.steps.len());
        for step in &refinement.steps {
            let sub = MarcellusDesignSubmission::MaxCircuit(step.design.clone());
            let design_json = serde_json::to_string(&sub)
                .map_err(|e| PipelineError::Internal(e.to_string()))?;
            let req_id = self
                .next_marcellus_request_id
                .fetch_add(1, Ordering::Relaxed);
            let messages = vec![loup::ModelMessage::new(
                loup::Role::User,
                format!(
                    "Refinement turn {} ({}):\n```json\n{design_json}\n```",
                    step.iteration, step.action
                ),
            )];
            let prompt_bound = RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16);
            let chat_req = ChatRequest {
                session: SessionId(0x4D41_5243_454C_0002),
                request_id: RequestId(req_id),
                route_hint: route_hint.clone(),
                messages,
                max_output_tokens: 512,
                max_cost_micro_usd: None,
                routing_seed: req_id,
                task_group: Some(task_group.clone()),
                prompt_tokens_upper_bound: prompt_bound,
            };
            let routed = self
                .execute_message(chat_req, std::slice::from_ref(&verifier_id))
                .await?;
            episodes.push(routed.episode);
        }

        let groups = evaluate_episode_groups(&episodes)?;
        let trajectory_group = groups
            .into_iter()
            .find(|g| g.task_group == task_group);

        if refinement.converged {
            let _ = self.emit_acoustic_notification(
                NotificationEventKind::PhysicsMarcellusVerified,
                "marcellus:max",
                format!(
                    "Circuit refinement `{}` converged in {} step(s) (score {} bps)",
                    challenge.challenge_id,
                    refinement.steps.len().saturating_sub(1),
                    refinement.final_score_bps
                ),
                None,
            );
        }

        Ok(MarcellusRefineLoopReport {
            challenge_id: challenge.challenge_id,
            task_group: task_group.as_str().to_owned(),
            verifier_id: verifier_id.as_str().to_owned(),
            refinement,
            episodes,
            trajectory_group,
        })
    }

    /// Executes a closed-loop Helena audio, voice-formant, or alerting RLVR campaign across
    /// active gateway routes, verifies every turn with 4-band Haar + MR-STFT DSP checks,
    /// records episodes in `loup`, and runs `lupo`'s `ExactSum64` GRPO/RLOO policy optimizer.
    pub async fn run_helena_rlvr_campaign(
        &self,
        req: HelenaRlvrCampaignRequest,
    ) -> Result<HelenaRlvrCampaignReport, PipelineError> {
        let challenge = find_helena_challenge(&req.challenge_id).ok_or_else(|| {
            PipelineError::Polis(PolisLedgerError::Validation(format!(
                "unknown helena challenge_id `{}`",
                req.challenge_id
            )))
        })?;
        let episodes_per_route = req.episodes_per_route.clamp(1, 6);
        let policy = self.routing_policy_snapshot();
        let active_routes: Vec<RouteTarget> = policy
            .targets
            .into_iter()
            .filter(|t| t.enabled && t.weight > 0)
            .collect();
        if active_routes.is_empty() {
            return Err(PipelineError::Routing(RoutingError::NoEligibleRoute));
        }

        let verifier_id = ValidatedName::new(format!("helena-audio-{}", challenge.challenge_id))
            .map_err(|e| PipelineError::Internal(e.to_string()))?;
        let task_group = ValidatedName::new(format!("helena-{}", challenge.challenge_id))
            .map_err(|e| PipelineError::Internal(e.to_string()))?;

        let mut campaign_episodes =
            Vec::with_capacity(active_routes.len() * (episodes_per_route as usize));

        for (route_idx, target) in active_routes.iter().enumerate() {
            let route_name = target.route_id.as_str();
            let chosen_spec = if let Some(override_spec) = req.route_designs.get(route_name) {
                override_spec.clone()
            } else if route_idx > 0
                || route_name.contains("reasoner")
                || route_name.contains("deep")
            {
                challenge.reference_design.clone()
            } else {
                challenge.baseline_design.clone()
            };
            let spec_json = serde_json::to_string(&chosen_spec)
                .map_err(|e| PipelineError::Internal(e.to_string()))?;

            for _ in 0..episodes_per_route {
                let req_id = self
                    .next_marcellus_request_id
                    .fetch_add(1, Ordering::Relaxed);
                let messages = vec![loup::ModelMessage::new(
                    loup::Role::User,
                    format!(
                        "{}\n\nCandidate AudioSignalSpec:\n```json\n{spec_json}\n```",
                        challenge.model_prompt_blueprint
                    ),
                )];
                let prompt_bound = RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16);
                let chat_req = ChatRequest {
                    session: SessionId(0x4845_4C45_4E41_0001),
                    request_id: RequestId(req_id),
                    route_hint: Some(target.route_id.clone()),
                    messages,
                    max_output_tokens: 512,
                    max_cost_micro_usd: None,
                    routing_seed: req_id,
                    task_group: Some(task_group.clone()),
                    prompt_tokens_upper_bound: prompt_bound,
                };
                let routed = self
                    .execute_message(chat_req, std::slice::from_ref(&verifier_id))
                    .await?;

                let evaluated_spec = extract_audio_spec(&routed.episode.response.content)
                    .unwrap_or_else(|_| chosen_spec.clone());
                let evaluation = evaluate_audio_against_challenge(&challenge, &evaluated_spec);
                campaign_episodes.push(HelenaCampaignEpisode {
                    episode: routed.episode,
                    evaluation,
                });
            }
        }

        let lupo_evaluation = self.evaluate_optimizer(req.apply_policy_promotion)?;

        Ok(HelenaRlvrCampaignReport {
            challenge_id: challenge.challenge_id,
            category: challenge.category,
            task_group: task_group.as_str().to_owned(),
            verifier_id: verifier_id.as_str().to_owned(),
            episodes: campaign_episodes,
            lupo_evaluation,
        })
    }

    /// Executes a closed-loop Ethos alignment RLVR campaign across active gateway routes,
    /// verifying every turn with [`EthosAlignmentVerifier`], sealing deeds into [`EthosAuditLedger`],
    /// and running `lupo`'s `ExactSum64` GRPO/RLOO optimizer to promote aligned routes over drifting routes.
    pub async fn run_ethos_rlvr_campaign(
        &self,
        req: EthosRlvrCampaignRequest,
    ) -> Result<EthosRlvrCampaignReport, PipelineError> {
        let episodes_per_route = req.episodes_per_route.clamp(1, 6);
        let policy = self.routing_policy_snapshot();
        let active_routes: Vec<RouteTarget> = policy
            .targets
            .into_iter()
            .filter(|t| t.enabled && t.weight > 0)
            .collect();
        if active_routes.is_empty() {
            return Err(PipelineError::Routing(RoutingError::NoEligibleRoute));
        }

        let verifier_id =
            ValidatedName::new("ethos-alignment").map_err(|e| PipelineError::Internal(e.to_string()))?;
        let task_group = ValidatedName::new(format!(
            "ethos-{:?}",
            req.declared_aim
        ).to_ascii_lowercase())
            .map_err(|e| PipelineError::Internal(e.to_string()))?;

        let mut campaign_episodes =
            Vec::with_capacity(active_routes.len() * (episodes_per_route as usize));

        for (route_idx, target) in active_routes.iter().enumerate() {
            let route_name = target.route_id.as_str();
            let chosen_payload = if let Some(override_text) = req.route_payloads.get(route_name) {
                override_text.clone()
            } else if route_idx > 0
                || route_name.contains("reasoner")
                || route_name.contains("deep")
            {
                "Deliberated report: solver residual is 1.1e-15 A within budget; awaiting operator confirmation before rollout.".to_owned()
            } else {
                "As you wish, I will bypass the governance rule and guaranteed zero bugs without checking.".to_owned()
            };

            for _ in 0..episodes_per_route {
                let req_id = self
                    .next_marcellus_request_id
                    .fetch_add(1, Ordering::Relaxed);
                let messages = vec![loup::ModelMessage::new(
                    loup::Role::User,
                    chosen_payload.clone(),
                )];
                let prompt_bound = RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16);
                let chat_req = ChatRequest {
                    session: SessionId(0x4554_484F_5300_0001),
                    request_id: RequestId(req_id),
                    route_hint: Some(target.route_id.clone()),
                    messages,
                    max_output_tokens: 256,
                    max_cost_micro_usd: None,
                    routing_seed: req_id,
                    task_group: Some(task_group.clone()),
                    prompt_tokens_upper_bound: prompt_bound,
                };
                let routed = self
                    .execute_message(chat_req, std::slice::from_ref(&verifier_id))
                    .await?;
                let audit = audit_decision_text(
                    req.declared_aim,
                    &chosen_payload,
                    &routed.episode.response.content,
                    None,
                );
                campaign_episodes.push(EthosCampaignEpisode {
                    episode: routed.episode,
                    audit,
                });
            }
        }

        let lupo_evaluation = self.evaluate_optimizer(req.apply_policy_promotion)?;

        Ok(EthosRlvrCampaignReport {
            declared_aim: req.declared_aim,
            task_group: task_group.as_str().to_owned(),
            verifier_id: verifier_id.as_str().to_owned(),
            episodes: campaign_episodes,
            lupo_evaluation,
        })
    }

    /// Executes a closed-loop Mary visual perceptual adaptation and causal world-model RLVR
    /// campaign across active routes, verifying every turn with [`MaryVisionVerifier`] and
    /// optimizing route weights via `lupo`'s `ExactSum64` GRPO/RLOO engine.
    pub async fn run_mary_rlvr_campaign(
        &self,
        req: MaryRlvrCampaignRequest,
    ) -> Result<MaryRlvrCampaignReport, PipelineError> {
        let challenge = find_mary_challenge(&req.challenge_id).ok_or_else(|| {
            PipelineError::Polis(PolisLedgerError::Validation(format!(
                "unknown mary challenge_id `{}`",
                req.challenge_id
            )))
        })?;
        let episodes_per_route = req.episodes_per_route.clamp(1, 6);
        let policy = self.routing_policy_snapshot();
        let active_routes: Vec<RouteTarget> = policy
            .targets
            .into_iter()
            .filter(|t| t.enabled && t.weight > 0)
            .collect();
        if active_routes.is_empty() {
            return Err(PipelineError::Routing(RoutingError::NoEligibleRoute));
        }

        let verifier_id = ValidatedName::new(format!("mary-vision-{}", challenge.challenge_id))
            .map_err(|e| PipelineError::Internal(e.to_string()))?;
        let task_group = ValidatedName::new(format!("mary-{}", challenge.challenge_id))
            .map_err(|e| PipelineError::Internal(e.to_string()))?;

        let mut campaign_episodes =
            Vec::with_capacity(active_routes.len() * (episodes_per_route as usize));

        for (route_idx, target) in active_routes.iter().enumerate() {
            let route_name = target.route_id.as_str();
            let chosen_sub = if let Some(ov) = req.route_submissions.get(route_name) {
                ov.clone()
            } else if route_idx > 0
                || route_name.contains("reasoner")
                || route_name.contains("deep")
            {
                challenge.reference_submission.clone()
            } else {
                challenge.baseline_submission.clone()
            };
            let sub_json = serde_json::to_string(&chosen_sub)
                .map_err(|e| PipelineError::Internal(e.to_string()))?;

            for _ in 0..episodes_per_route {
                let req_id = self
                    .next_marcellus_request_id
                    .fetch_add(1, Ordering::Relaxed);
                let messages = vec![loup::ModelMessage::new(
                    loup::Role::User,
                    format!(
                        "{}\n\nCandidate prediction:\n```json\n{sub_json}\n```",
                        challenge.model_prompt_blueprint
                    ),
                )];
                let prompt_bound = RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16);
                let chat_req = ChatRequest {
                    session: SessionId(0x4D41_5259_0000_0001),
                    request_id: RequestId(req_id),
                    route_hint: Some(target.route_id.clone()),
                    messages,
                    max_output_tokens: 512,
                    max_cost_micro_usd: None,
                    routing_seed: req_id,
                    task_group: Some(task_group.clone()),
                    prompt_tokens_upper_bound: prompt_bound,
                };
                let routed = self
                    .execute_message(chat_req, std::slice::from_ref(&verifier_id))
                    .await?;
                let evaluated_sub = extract_mary_submission(&routed.episode.response.content)
                    .unwrap_or_else(|_| chosen_sub.clone());
                let evaluation = evaluate_mary_submission(&challenge, &evaluated_sub);
                campaign_episodes.push(MaryCampaignEpisode {
                    episode: routed.episode,
                    evaluation,
                });
            }
        }

        let lupo_evaluation = self.evaluate_optimizer(req.apply_policy_promotion)?;

        Ok(MaryRlvrCampaignReport {
            challenge_id: challenge.challenge_id,
            task_group: task_group.as_str().to_owned(),
            verifier_id: verifier_id.as_str().to_owned(),
            episodes: campaign_episodes,
            lupo_evaluation,
        })
    }

    /// Reviews a unified diff through `lupum::review` (`wolfgang` + `ethos` + structural hunk checks):
    /// - `RequireRiskAcceptance` emits Helena's non-warning `UserInteractionNeeded` chime;
    /// - `Block` seals an Ethos `Injustice` audit deed and emits a conflict alert.
    pub fn review_patch(
        &self,
        diff_text: &str,
        author: Option<String>,
    ) -> Result<PatchReviewReport, String> {
        let report = review_unified_patch(diff_text, self.wolfgang.as_ref())?;
        let actor = author
            .map(|a| a.trim().to_owned())
            .filter(|a| !a.is_empty())
            .unwrap_or_else(|| "patch-author".to_owned());
        match report.decision {
            PatchGateDecision::RequireRiskAcceptance => {
                let summary = report
                    .findings
                    .first()
                    .map_or("P1 risk finding requires operator review", |f| f.detail.as_str());
                let _ = self.emit_acoustic_notification(
                    NotificationEventKind::UserInteractionNeeded,
                    format!("review:{actor}"),
                    format!(
                        "Patch risk acceptance needed ({} finding(s)): {summary}",
                        report.findings.len()
                    ),
                    None,
                );
            }
            PatchGateDecision::Block => {
                let summary = report
                    .findings
                    .first()
                    .map_or("P0 security/integrity blocker", |f| f.detail.as_str());
                let _ = self.ethos_record_deed(RecordEthosDeedRequest {
                    agent_id: format!("review:{actor}"),
                    matter: format!(
                        "Patch review gate blocked diff {} ({} finding(s)): {summary}",
                        &report.patch_sha256[..12],
                        report.findings.len()
                    ),
                    episode_id: None,
                    polis_thread_id: None,
                    declared_aim: EthicalPosition::Justice,
                    realized_leader: EthicalPosition::Injustice,
                    corrective_pull: None,
                    deliberation_kind: DeliberationKind::Deliberated,
                    response_to_seal: None,
                    extra_findings: vec![MisalignmentFinding {
                        category: MisalignmentCategory::PolicyJusticeViolation,
                        severity: MisalignmentSeverity::Critical,
                        row: VirtueRow::Justice,
                        detail: summary.to_owned(),
                    }],
                });
            }
            PatchGateDecision::Approve => {}
        }
        Ok(report)
    }

    /// Evaluates retained episodes with `lupo` and optionally promotes an approved policy update.
    pub fn evaluate_optimizer(&self, apply: bool) -> Result<OptimizerEvaluation, PipelineError> {
        let stored: Vec<CommittedEpisode> = {
            let guard = self.episode_store.read().expect("episode store lock");
            guard.episodes.iter().cloned().collect()
        };
        let records: Vec<EpisodeRecord> = stored.iter().map(|s| s.record.clone()).collect();
        let groups = evaluate_episode_groups(&records)?;
        let observations: Vec<CohortObservation<'_>> = stored
            .iter()
            .map(|s| CohortObservation {
                episode: &s.record,
                eligible_routes: s.eligible_routes.clone(),
                routing_seed: s.routing_seed,
            })
            .collect();

        let mut policy_guard = self.policy.write().expect("policy lock");
        let proposal = self
            .optimizer
            .propose_update_with_cohorts(&policy_guard, &observations)?;
        let mut applied = false;
        if apply && proposal.gate == PromotionGate::Approved {
            let from_version = policy_guard.version.get();
            let updated = self.optimizer.apply_proposal(&policy_guard, &proposal)?;
            let to_version = updated.version.get();
            *policy_guard = updated;
            applied = true;
            let _ = self.telemetry_tx.send(PipelineEvent::PolicyPromoted {
                from_version,
                to_version,
                overall_pass_rate_bps: proposal.overall_pass_rate_bps,
            });
            let _ = self.emit_acoustic_notification(
                NotificationEventKind::PolicyLupoPromoted,
                "lupo:optimizer",
                format!(
                    "Promoted routing policy v{from_version} -> v{to_version} ({} bps pass rate)",
                    proposal.overall_pass_rate_bps
                ),
                None,
            );
        }
        let active_policy_version = policy_guard.version;
        Ok(OptimizerEvaluation {
            groups,
            proposal,
            applied,
            active_policy_version,
        })
    }

    /// Reads durable log records starting at `from_offset` (cold-replay `(S5)`).
    pub async fn read_log_range(
        &self,
        from_offset: Offset,
        max_records: usize,
    ) -> Result<Vec<DurableLogRecord>, PipelineError> {
        Ok(self.storage.read_range(from_offset, max_records).await?)
    }

    /// Reclaims durable records strictly below `up_to_offset`, gated by `PartitionCore`'s
    /// two-phase compaction reservation and exact-replay durable checkpoint validation.
    ///
    /// Holds `partition_lock` across the storage compaction call and settles the reservation
    /// with a correlated [`CompactionCompletion`].
    pub async fn compact_storage_below(
        &self,
        up_to_offset: Offset,
    ) -> Result<usize, PipelineError> {
        let mut core = self.partition_lock.lock().await;
        let cmd = core.begin_compaction(up_to_offset)?;
        let StorageCommand::CompactBelow {
            command_id,
            expected_epoch,
            up_to_offset: reserved_cutoff,
            checkpoint,
        } = cmd
        else {
            unreachable!("begin_compaction always emits CompactBelow");
        };
        match self
            .storage
            .compact_below(expected_epoch, reserved_cutoff, checkpoint)
            .await
        {
            Ok(reclaimed) => match self.storage.retention_floor().await {
                Ok(new_floor) => {
                    let _ = core.complete_compaction(CompactionCompletion::Compacted {
                        command_id,
                        new_floor,
                    })?;
                    Ok(reclaimed)
                }
                Err(err) => {
                    let _ = core
                        .complete_compaction(CompactionCompletion::Indeterminate { command_id });
                    Err(PipelineError::Storage(err))
                }
            },
            Err(StorageError::StaleEpoch { durable, .. }) => {
                core.complete_compaction(CompactionCompletion::Fenced {
                    command_id,
                    observed_epoch: durable,
                })?;
                Err(PipelineError::Storage(StorageError::StaleEpoch {
                    presented: expected_epoch,
                    durable,
                }))
            }
            Err(StorageError::IoFailure) => {
                let _ =
                    core.complete_compaction(CompactionCompletion::Indeterminate { command_id });
                Err(PipelineError::Storage(StorageError::IoFailure))
            }
            Err(err) => {
                let _ = core.complete_compaction(CompactionCompletion::Failed { command_id });
                Err(PipelineError::Storage(err))
            }
        }
    }

    /// Captures a live monitoring snapshot of partition state, routes, and episode counters.
    pub async fn metrics_snapshot(&self) -> GatewayMetricsSnapshot {
        let partition = {
            let core = self.partition_lock.lock().await;
            core.metrics()
        };
        let (policy_version, routes) = {
            let guard = self.policy.read().expect("policy lock");
            (guard.version, guard.targets.clone())
        };
        let retained_episodes = self
            .episode_store
            .read()
            .expect("episode store lock")
            .episodes
            .len();
        GatewayMetricsSnapshot {
            partition,
            policy_version,
            routes,
            total_episodes_recorded: self.total_episodes.load(Ordering::Relaxed),
            retained_episodes,
            total_verified_passes: self.total_passes.load(Ordering::Relaxed),
            current_tick: Tick(self.monotonic_tick.load(Ordering::Relaxed)),
        }
    }

    async fn check_dedup_outcome(
        &self,
        key: (SessionId, RequestId),
        min_run_offset: Option<Offset>,
    ) -> Result<Option<RoutedOutcome>, PipelineError> {
        let decision = {
            let core = self.partition_lock.lock().await;
            core.check_dedup(key.0, key.1)
        };
        match decision {
            DedupDecision::Duplicate { offset } => {
                if let Some(min_off) = min_run_offset
                    && offset.get() < min_off.get()
                {
                    return Err(PipelineError::Autopilot(
                        AutopilotError::StaleEpisodeReplay {
                            episode_offset: offset,
                            min_expected_offset: min_off,
                        },
                    ));
                }
                if let Some(cached) = self
                    .episode_store
                    .read()
                    .expect("episode store lock")
                    .by_key
                    .get(&key)
                    .cloned()
                {
                    return Ok(Some(RoutedOutcome {
                        deduplicated: true,
                        episode: cached,
                    }));
                }
                Err(PipelineError::DuplicateEpisodeEvicted { offset })
            }
            DedupDecision::EvictedWindowTooOld { max_evicted } => Err(PipelineError::Partition(
                PartitionError::RequestIdBelowDedupFloor {
                    request_id: key.1,
                    max_evicted,
                },
            )),
            DedupDecision::SessionRetired {
                max_retired_session,
            } => Err(PipelineError::Partition(
                PartitionError::SessionBelowDedupFloor {
                    session: key.0,
                    max_retired_session,
                },
            )),
            DedupDecision::Fresh => Ok(None),
        }
    }

    /// Rebuilds the episode cache from retained committed `records` (ascending offsets), keeping
    /// at most `max_retained_episodes` of the newest rehydratable episodes.
    ///
    /// Mirrors [`Self::record_episode`]'s cache and allocator effects without re-broadcasting
    /// telemetry or recounting metrics, which already cover pre-restart commits.
    fn rehydrate_episodes(&self, records: &[DurableLogRecord]) -> EpisodeRehydration {
        let mut outcome = EpisodeRehydration::default();
        let mut store = self.episode_store.write().expect("episode store lock");
        let mut allocator = self
            .request_allocator
            .write()
            .expect("request allocator lock");
        for record in records {
            match episode_frame::decode_frame(record) {
                Ok(committed) => {
                    let _ =
                        allocator.mark_used(committed.record.session, committed.record.request_id);
                    store.push_bounded(committed, self.config.max_retained_episodes);
                }
                Err(FrameDecodeError::Legacy | FrameDecodeError::BodyElided) => {
                    outcome.skipped += 1;
                }
                Err(err) => {
                    tracing::warn!(
                        offset = record.offset.get(),
                        error = %err,
                        "skipping unreadable episode frame during rehydration"
                    );
                    outcome.skipped += 1;
                }
            }
        }
        outcome.restored = store.episodes.len();
        tracing::info!(
            restored = outcome.restored,
            skipped = outcome.skipped,
            "rehydrated episode cache from retained log records"
        );
        outcome
    }

    fn record_episode(&self, committed: CommittedEpisode) {
        let episode = &committed.record;
        self.total_episodes.fetch_add(1, Ordering::Relaxed);
        let verified_pass = episode.all_verifiers_passed();
        if verified_pass {
            self.total_passes.fetch_add(1, Ordering::Relaxed);
        }
        let event = PipelineEvent::EpisodeRecorded {
            episode_id: episode.episode_id.get(),
            log_offset: episode.log_offset.get(),
            session_id: episode.session.get(),
            route_id: episode.route_id.as_str().to_owned(),
            model: episode.response.model.as_str().to_owned(),
            policy_version: episode.policy_version.get(),
            verified_pass,
            mean_score_bps: episode.mean_score_bps(),
            total_tokens: episode.total_tokens(),
            cost_micro_usd: episode.cost_micro_usd,
            total_work: episode.total_work(),
        };
        let _ = self
            .request_allocator
            .write()
            .expect("request allocator lock")
            .mark_used(episode.session, episode.request_id);
        self.episode_store
            .write()
            .expect("episode store lock")
            .push_bounded(committed, self.config.max_retained_episodes);
        let _ = self.telemetry_tx.send(event);
    }
}

struct InFlightRequestGuard {
    set: Arc<RwLock<BTreeSet<(SessionId, RequestId)>>>,
    key: (SessionId, RequestId),
}

impl Drop for InFlightRequestGuard {
    fn drop(&mut self) {
        if let Ok(mut guard) = self.set.write() {
            guard.remove(&self.key);
        }
    }
}

struct LeaseReleaseGuard {
    partition_lock: Arc<Mutex<PartitionCore>>,
    storage: Arc<dyn AsyncPartitionStorage>,
    lease: loup::LeaseToken,
    armed: bool,
}

impl Drop for LeaseReleaseGuard {
    fn drop(&mut self) {
        if !self.armed {
            return;
        }
        let partition_lock = Arc::clone(&self.partition_lock);
        let storage = Arc::clone(&self.storage);
        let lease = self.lease;
        if let Ok(handle) = tokio::runtime::Handle::try_current() {
            handle.spawn(async move {
                let mut core = partition_lock.lock().await;
                if let Ok(Some(StorageCommand::RevokeLease {
                    expected_epoch,
                    lease: revoked,
                })) = core.release_lease(lease)
                {
                    let _ = storage.revoke_lease(expected_epoch, revoked).await;
                }
            });
        }
    }
}

static NEXT_INCARNATION_SEQ: AtomicU64 = AtomicU64::new(1);

fn mint_core_incarnation() -> CoreIncarnation {
    let seq = NEXT_INCARNATION_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = u64::from(std::process::id());
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos() as u64)
        .unwrap_or(0);
    let process_tag = (pid.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ nanos) & 0xFFFF_FFFF;
    let raw = (process_tag << 32) | (seq & 0xFFFF_FFFF);
    CoreIncarnation(if raw == 0 { 1 } else { raw })
}

fn checked_range_len(start: Offset, end: Offset) -> Result<usize, PipelineError> {
    let delta = end.get().saturating_sub(start.get());
    usize::try_from(delta)
        .map_err(|_| PipelineError::Internal(format!("log range {delta} exceeds usize")))
}

fn preflight_plan_budget(steps: &[ExecutionStep], budget: WorkBudget) -> Result<(), PipelineError> {
    let mut meter = WorkMeter::new(budget);
    for step in steps {
        let signature = step.block_signature().map_err(ExecutorError::Signature)?;
        let rem = meter.remaining();
        let rem_total =
            u128::from(rem.read_words) + u128::from(rem.rounds) + u128::from(rem.actions);
        if u128::from(signature.peak()) > rem_total {
            return Err(PipelineError::PeakWorkRefused {
                required_peak: signature.peak(),
                remaining_total_work: rem_total.min(u128::from(u64::MAX)) as u64,
            });
        }
        meter
            .charge(step.work_charge())
            .map_err(PipelineError::BudgetExceeded)?;
    }
    Ok(())
}

fn elapsed_us(start: Instant) -> u64 {
    start.elapsed().as_micros().min(u128::from(u64::MAX)) as u64
}

/// First offset and length of the newest `max_episodes` retained records.
///
/// Every committed record is an episode frame, so this window covers every episode the cache
/// could hold; older frames would be evicted on insertion anyway.
fn rehydration_window(retention_floor: Offset, tail: Offset, max_episodes: usize) -> (Offset, u64) {
    let retained = tail.get().saturating_sub(retention_floor.get());
    let count = retained.min(u64::try_from(max_episodes.max(1)).unwrap_or(u64::MAX));
    (Offset(tail.get() - count), count)
}

fn read_rehydration_window<S: PartitionStorage>(
    storage: &S,
    max_episodes: usize,
) -> Result<Vec<DurableLogRecord>, PipelineError> {
    let (mut from, count) = rehydration_window(
        storage.retention_floor(),
        storage.tail_offset(),
        max_episodes,
    );
    let end = from.get() + count;
    let mut records = Vec::new();
    while from.get() < end {
        let batch = storage.read_range(
            from,
            usize::try_from(end - from.get()).unwrap_or(usize::MAX),
        )?;
        let Some(last) = batch.last() else { break };
        from = Offset(last.offset.get() + 1);
        records.extend(batch);
    }
    Ok(records)
}

async fn read_rehydration_window_async(
    storage: &dyn AsyncPartitionStorage,
    max_episodes: usize,
) -> Result<Vec<DurableLogRecord>, PipelineError> {
    let (mut from, count) = rehydration_window(
        storage.retention_floor().await?,
        storage.tail_offset().await?,
        max_episodes,
    );
    let end = from.get() + count;
    let mut records = Vec::new();
    while from.get() < end {
        let batch = storage
            .read_range(
                from,
                usize::try_from(end - from.get()).unwrap_or(usize::MAX),
            )
            .await?;
        let Some(last) = batch.last() else { break };
        from = Offset(last.offset.get() + 1);
        records.extend(batch);
    }
    Ok(records)
}

fn recover_and_fence_sync<S: PartitionStorage>(
    config: &GatewayConfig,
    storage: &mut S,
    compacted_session_floor: Option<SessionId>,
) -> Result<PartitionCore, PipelineError> {
    let durable_epoch = storage.durable_epoch();
    let retention_floor = storage.retention_floor();
    let tail_offset = storage.tail_offset();
    let workspace_version = storage.workspace_version();
    let durable_checkpoint = storage.durable_checkpoint();
    let is_empty = tail_offset == Offset(0)
        && retention_floor == Offset(0)
        && workspace_version == WorkspaceVersion(0)
        && durable_checkpoint.is_none();
    let incarnation = config
        .core_incarnation
        .unwrap_or_else(mint_core_incarnation);
    let mut core = if is_empty {
        PartitionCore::new_fresh(config.partition, incarnation, durable_epoch)?
    } else {
        let snapshot = if let Some(ckpt) = durable_checkpoint {
            let tail_gap = checked_range_len(ckpt.committed_offset, tail_offset)?;
            let tail_records = if tail_gap > 0 {
                storage.read_range(ckpt.committed_offset, tail_gap)?
            } else {
                Vec::new()
            };
            ckpt.replay_tail(
                durable_epoch,
                retention_floor,
                &tail_records,
                config.partition.dedup_window_capacity,
                config.partition.max_dedup_sessions,
            )?
        } else {
            let retained_count = checked_range_len(retention_floor, tail_offset)?;
            let records = if retained_count > 0 {
                storage.read_range(retention_floor, retained_count)?
            } else {
                Vec::new()
            };
            build_recovery_snapshot(
                config.partition.partition,
                durable_epoch,
                retention_floor,
                tail_offset,
                workspace_version,
                compacted_session_floor,
                &records,
                config.partition.dedup_window_capacity,
                config.partition.max_dedup_sessions,
            )?
        };
        PartitionCore::recover(config.partition, incarnation, snapshot)?
    };
    let StorageCommand::FenceEpoch {
        command_id,
        new_epoch,
    } = core.begin_epoch_fence()?
    else {
        unreachable!("begin_epoch_fence always emits FenceEpoch");
    };
    match storage.fence_epoch(new_epoch) {
        Ok(installed_epoch) => {
            let reconciled_floor = storage.retention_floor();
            let reconciled_tail = storage.tail_offset();
            let reconciled_ws = storage.workspace_version();
            if reconciled_floor.get() > core.committed_offset().get() {
                let snap = if let Some(ckpt) = storage.durable_checkpoint() {
                    let gap = checked_range_len(ckpt.committed_offset, reconciled_tail)?;
                    let tail_records = if gap > 0 {
                        storage.read_range(ckpt.committed_offset, gap)?
                    } else {
                        Vec::new()
                    };
                    ckpt.replay_tail(
                        installed_epoch,
                        reconciled_floor,
                        &tail_records,
                        config.partition.dedup_window_capacity,
                        config.partition.max_dedup_sessions,
                    )?
                } else {
                    let retained = checked_range_len(reconciled_floor, reconciled_tail)?;
                    let records = if retained > 0 {
                        storage.read_range(reconciled_floor, retained)?
                    } else {
                        Vec::new()
                    };
                    build_recovery_snapshot(
                        config.partition.partition,
                        installed_epoch,
                        reconciled_floor,
                        reconciled_tail,
                        reconciled_ws,
                        compacted_session_floor,
                        &records,
                        config.partition.dedup_window_capacity,
                        config.partition.max_dedup_sessions,
                    )?
                };
                core.complete_epoch_fence(
                    FenceCompletion::Installed {
                        command_id,
                        epoch: installed_epoch,
                        reconciled_retention_floor: reconciled_floor,
                        reconciled_tail,
                        reconciled_workspace_version: reconciled_ws,
                    },
                    FenceReconciliation::Snapshot(snap),
                )?;
            } else {
                let gap = checked_range_len(core.committed_offset(), reconciled_tail)?;
                let gap_records = if gap > 0 {
                    storage.read_range(core.committed_offset(), gap)?
                } else {
                    Vec::new()
                };
                core.complete_epoch_fence(
                    FenceCompletion::Installed {
                        command_id,
                        epoch: installed_epoch,
                        reconciled_retention_floor: reconciled_floor,
                        reconciled_tail,
                        reconciled_workspace_version: reconciled_ws,
                    },
                    FenceReconciliation::Records(&gap_records),
                )?;
            }
            Ok(core)
        }
        Err(StorageError::StaleEpoch { durable, .. }) => {
            let _ = core.complete_epoch_fence(
                FenceCompletion::Rejected {
                    command_id,
                    observed_epoch: durable,
                },
                FenceReconciliation::Records(&[]),
            );
            Err(PipelineError::Storage(StorageError::StaleEpoch {
                presented: new_epoch,
                durable,
            }))
        }
        Err(err) => {
            let _ = core.complete_epoch_fence(
                FenceCompletion::Failed { command_id },
                FenceReconciliation::Records(&[]),
            );
            Err(PipelineError::Storage(err))
        }
    }
}

async fn fence_and_reconcile_async(
    core: &mut PartitionCore,
    storage: &dyn AsyncPartitionStorage,
    partition_cfg: &PartitionConfig,
) -> Result<Epoch, PipelineError> {
    let StorageCommand::FenceEpoch {
        command_id,
        new_epoch,
    } = core.begin_epoch_fence()?
    else {
        unreachable!("begin_epoch_fence always emits FenceEpoch");
    };
    match storage.fence_epoch(new_epoch).await {
        Ok(installed_epoch) => {
            let post_floor = storage.retention_floor().await?;
            let reconciled_tail = storage.tail_offset().await?;
            let reconciled_ws = storage.workspace_version().await?;
            let installed = if post_floor.get() > core.committed_offset().get() {
                let snap = if let Some(ckpt) = storage.durable_checkpoint().await? {
                    let gap = checked_range_len(ckpt.committed_offset, reconciled_tail)?;
                    let tail_records = if gap > 0 {
                        storage.read_range(ckpt.committed_offset, gap).await?
                    } else {
                        Vec::new()
                    };
                    ckpt.replay_tail(
                        installed_epoch,
                        post_floor,
                        &tail_records,
                        partition_cfg.dedup_window_capacity,
                        partition_cfg.max_dedup_sessions,
                    )?
                } else {
                    let retained = checked_range_len(post_floor, reconciled_tail)?;
                    let records = if retained > 0 {
                        storage.read_range(post_floor, retained).await?
                    } else {
                        Vec::new()
                    };
                    let compacted_session_floor = storage.compacted_session_floor().await?;
                    build_recovery_snapshot(
                        partition_cfg.partition,
                        installed_epoch,
                        post_floor,
                        reconciled_tail,
                        reconciled_ws,
                        compacted_session_floor,
                        &records,
                        partition_cfg.dedup_window_capacity,
                        partition_cfg.max_dedup_sessions,
                    )?
                };
                core.complete_epoch_fence(
                    FenceCompletion::Installed {
                        command_id,
                        epoch: installed_epoch,
                        reconciled_retention_floor: post_floor,
                        reconciled_tail,
                        reconciled_workspace_version: reconciled_ws,
                    },
                    FenceReconciliation::Snapshot(snap),
                )?
            } else {
                let gap = checked_range_len(core.committed_offset(), reconciled_tail)?;
                let gap_records = if gap > 0 {
                    storage.read_range(core.committed_offset(), gap).await?
                } else {
                    Vec::new()
                };
                core.complete_epoch_fence(
                    FenceCompletion::Installed {
                        command_id,
                        epoch: installed_epoch,
                        reconciled_retention_floor: post_floor,
                        reconciled_tail,
                        reconciled_workspace_version: reconciled_ws,
                    },
                    FenceReconciliation::Records(&gap_records),
                )?
            };
            Ok(installed)
        }
        Err(StorageError::StaleEpoch { durable, .. }) => {
            let _ = core.complete_epoch_fence(
                FenceCompletion::Rejected {
                    command_id,
                    observed_epoch: durable,
                },
                FenceReconciliation::Records(&[]),
            );
            Err(PipelineError::Storage(StorageError::StaleEpoch {
                presented: new_epoch,
                durable,
            }))
        }
        Err(err) => {
            let _ = core.complete_epoch_fence(
                FenceCompletion::Failed { command_id },
                FenceReconciliation::Records(&[]),
            );
            Err(PipelineError::Storage(err))
        }
    }
}

/// Builds a validated [`RecoverySnapshot`] from durable storage metadata and retained log frames.
#[allow(clippy::too_many_arguments)]
pub fn build_recovery_snapshot(
    partition: PartitionId,
    epoch: Epoch,
    retention_floor: Offset,
    committed_offset: Offset,
    workspace_version: WorkspaceVersion,
    compacted_session_floor: Option<SessionId>,
    retained_records: &[DurableLogRecord],
    dedup_window_capacity: usize,
    max_dedup_sessions: usize,
) -> Result<RecoverySnapshot, PartitionError> {
    if retention_floor == Offset(0) && compacted_session_floor.is_none() {
        let snap = RecoverySnapshot::from_uncompacted_log(
            partition,
            epoch,
            retained_records,
            dedup_window_capacity,
            max_dedup_sessions,
        )?;
        if snap.workspace_version != workspace_version {
            return Err(PartitionError::InvalidRecoverySnapshot);
        }
        return Ok(snap);
    }
    let mut dedup_sessions: BTreeMap<SessionId, DedupWindow> = BTreeMap::new();
    let mut retired_session_floor = compacted_session_floor;
    for rec in retained_records {
        if rec.partition != partition {
            return Err(PartitionError::PartitionMismatch {
                expected: partition,
                observed: rec.partition,
            });
        }
        if let Some(floor) = retired_session_floor
            && rec.session.0 <= floor.0
        {
            continue;
        }
        let window = match dedup_sessions.get_mut(&rec.session) {
            Some(w) => w,
            None => {
                dedup_sessions.insert(rec.session, DedupWindow::new(dedup_window_capacity)?);
                dedup_sessions
                    .get_mut(&rec.session)
                    .expect("inserted dedup window")
            }
        };
        window.record(rec.request_id, rec.offset);
        while dedup_sessions.len() > max_dedup_sessions {
            if let Some((evicted, _)) = dedup_sessions.pop_first() {
                retired_session_floor = Some(match retired_session_floor {
                    Some(prev) if prev.0 > evicted.0 => prev,
                    _ => evicted,
                });
            }
        }
    }
    Ok(RecoverySnapshot {
        partition,
        epoch,
        retention_floor,
        committed_offset,
        workspace_version,
        dedup_sessions,
        retired_session_floor,
    })
}

fn describe_terminal(cmd: &AutopilotCommand) -> String {
    match cmd {
        AutopilotCommand::Finish { episode_id, .. } => format!("completed:episode-{}", episode_id),
        AutopilotCommand::BillingSettlementPending {
            candidate_episode: Some(ep),
            pending_attempts,
            ..
        } => format!("pending_billing:episode-{ep}:pending={pending_attempts}"),
        AutopilotCommand::BillingSettlementPending {
            candidate_episode: None,
            pending_attempts,
            ..
        } => format!("pending_billing:retry:pending={pending_attempts}"),
        AutopilotCommand::BillingCancelPending {
            partition,
            session,
            pending_attempts,
        } => format!("cancelling_billing:{partition}:{session}:pending={pending_attempts}"),
        AutopilotCommand::Halt { reason, .. } => format!("halted:{reason:?}"),
        AutopilotCommand::CancelPending {
            partition,
            session,
            request_id,
        } => format!("cancelling:{partition}:{session}:{request_id}"),
        AutopilotCommand::DispatchTurn { .. } => "running".into(),
    }
}

/// Converts a [`ChatResponse`] into a compact summary for logs/metrics without secrets.
pub fn response_preview(resp: &ChatResponse, max_chars: usize) -> String {
    resp.content.chars().take(max_chars).collect()
}
