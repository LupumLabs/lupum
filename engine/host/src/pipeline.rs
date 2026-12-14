//! Modular observable service pipeline uniting `loup`, `lupe`, `lupo`, and `loopem`.
//!
//! Every routed request traverses explicit typed stages:
//! `Ingress -> LogAppend (dedup + epoch fence) -> Route -> Execute (lupe pre-commit meter)
//!  -> Verify (RLVR hooks) -> Record (bounded episode store + broadcast) -> Egress`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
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
use serde::Serialize;
use tokio::sync::{Mutex, broadcast};

use crate::episode_frame::{
    self, CommittedEpisode, FrameDecodeError, FrameHeader, PendingEpisode, RequestSummary,
};
use crate::provider::{DeterministicLocalProvider, ProviderError, ProviderRegistry};
use crate::storage::{AsyncPartitionStorage, FilePartitionStorage, MemoryPartitionStorage};
use crate::verifier::{NonEmptyResponseVerifier, VerifierRegistry};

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
        verifiers: VerifierRegistry,
    ) -> Result<Self, PipelineError> {
        config.max_retained_episodes = config.max_retained_episodes.max(1);
        let partition_id = config.partition.partition;
        let initial_offset = core.committed_offset();
        let optimizer = PolicyOptimizer::new(config.optimizer)?;
        let (telemetry_tx, _) = broadcast::channel(config.telemetry_channel_capacity.max(16));
        Ok(Self {
            config,
            partition_lock: Arc::new(Mutex::new(core)),
            storage,
            policy: Arc::new(RwLock::new(initial_policy)),
            providers,
            verifiers,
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
            .execute_message_with_lease(request, selected_verifiers, None, None, None)
            .await?;
        Ok(outcome)
    }

    async fn execute_message_with_lease(
        &self,
        request: ChatRequest,
        selected_verifiers: &[ValidatedName],
        lease: Option<loup::LeaseToken>,
        max_total_turn_tokens: Option<u64>,
        min_run_offset: Option<Offset>,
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
        let request_summary = RequestSummary::of(&request);
        stages.push(StageTrace {
            stage: PipelineStage::Ingress,
            elapsed_us: elapsed_us(t_ingress),
            work_units: 1,
            succeeded: true,
        });

        // Stage 2: Deterministic routing against active RoutingPolicy using verified bounds.
        let t_route = Instant::now();
        let mut request = request;
        let routing_seed = request.routing_seed;
        let (
            policy_version,
            primary_target,
            fallbacks,
            estimated_cost_micro_usd,
            eligible_routes,
            turn_reservation,
        ) = if let Some(remaining_budget) = max_total_turn_tokens {
            let selection = {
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
            let decision = {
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
                let (used_target, response) = self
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

        Ok(AutopilotRunReport {
            session: req.session,
            state: kernel.state(),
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
