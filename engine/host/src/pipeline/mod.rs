//! Modular async gateway service pipeline uniting `loup`, `lupe`, `lupo`, and `loopem`
//! with durable storage, pluggable model providers, RLVR verifiers, and domain subsystems.

mod agent;
mod autopilot;
mod campaign;
mod circuit;
mod core;
mod domains;
mod governance;
mod plugins;
mod policy_ops;
mod r2_sync;
mod recovery;
mod rlvr;
mod telemetry;
mod types;

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, RwLock};

use crate::lupum_plugin::PluginRegistry;
use loopem::SessionRequestAllocator;
use loup::{
    EpisodeRecord, Epoch, Lane, Offset, PartitionCore, PolicyVersion, RecoverySnapshot, RequestId,
    RouteTarget, RoutingPolicy, SessionId, SubscriberId, Tick, ValidatedName, WorkspaceVersion,
};
use lupo::PolicyOptimizer;
use tokio::sync::{Mutex, OwnedSemaphorePermit, Semaphore, broadcast};

pub(crate) use self::campaign::{CampaignAsk, halted_status};
use self::campaign::{CampaignBook, HostKernel};
pub use self::campaign::{CampaignError, CampaignStatus, GovernedAutoReport, GovernedRunError};
use self::circuit::RouteCircuitTracker;
pub use self::circuit::{
    AnalyticsBreakdownRow, AnalyticsSnapshot, CircuitBreakerConfig, CircuitHealthSummary,
    CircuitState, DEFAULT_CIRCUIT_COOLDOWN_MS, DEFAULT_CIRCUIT_FAILURE_THRESHOLD,
    DEFAULT_LATENCY_WINDOW, RouteCircuitStatus,
};
pub use self::core::AllocatedRequestId;
pub(crate) use self::core::{
    BatchStopGuard, PanickedWorkerLog, TurnDispatchProgress, TurnInputSpoor, WorkerPanicGuard,
    compile_inline_verifiers, record_spoor_rise, resolve_route_or_model_in_policy,
};
pub(crate) use self::plugins::build_plugin_registry;
pub use self::plugins::{
    DEFAULT_MAX_CONCURRENT_PLUGIN_CALLS, DEFAULT_PLUGIN_EXECUTION_TIMEOUT, PluginDispatchError,
    PluginInvokeRequest, default_plugin_host_grant,
};
use self::recovery::{
    POLICY_HISTORY_GENESIS_SHA256, build_policy_history_record, fence_and_reconcile_async,
    load_policy_history, mint_core_incarnation, persist_policy_history, read_rehydration_window,
    read_rehydration_window_async, recover_and_fence_sync, routing_policy_from_record,
};
pub use self::recovery::{build_recovery_snapshot, replay_wal_directory, response_preview};
pub use self::telemetry::{EpisodeWithSpoor, EpisodeWithSpoorPage};
pub use self::types::*;
pub use crate::episode_frame::EpisodeSpoorProvenance;

use crate::atlantic::AtlanticCoordinator;
use crate::episode_frame::CommittedEpisode;
use crate::ethos::{EthicalPosition, EthosAlignmentVerifier, EthosAuditLedger};
use crate::fabric::FabricRouter;
use crate::helena::{HelenaAudioVerifier, HelenaNotificationEngine, builtin_helena_challenges};
use crate::kalos::KalosTelemetry;
use crate::marcellus::{MarcellusDesignVerifier, builtin_challenges};
use crate::mary::{MaryVisionVerifier, builtin_mary_challenges};
use crate::parliament::ParliamentChamber;
use crate::plethos::{PlethosObjectStore, R2Client, R2RemoteConfig};
use crate::polis::PolisLedger;
use crate::provider::{DeterministicLocalProvider, ProviderRegistry};
use crate::review::PatchReviewVerifier;
use crate::search::SearchEngine;
use crate::storage::{AsyncPartitionStorage, FilePartitionStorage, MemoryPartitionStorage};
use crate::tools::{ToolDescriptor, ToolHandler, ToolRegistry};
use crate::verifier::{NonEmptyResponseVerifier, VerifierRegistry};
use crate::wolfgang::WolfgangInspector;

/// Outcome of inserting an episode into [`EpisodeStore`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EpisodeInsertOutcome {
    /// Episode was newly inserted (caller should increment counters and broadcast telemetry).
    Inserted,
    /// Episode was already present by `log_offset` or `(session, request_id)` (provenance may
    /// have been upgraded from recovered to measured, without duplicating entries or counters).
    AlreadyPresent,
}

/// Cached episode entry paired with billing-certainty and pre-masking spoor provenance.
#[derive(Clone)]
pub(super) struct CachedEpisode {
    pub(super) record: EpisodeRecord,
    pub(super) usage_measured: bool,
    pub(super) spoor: Option<crate::episode_frame::EpisodeSpoorProvenance>,
}

/// Bounded cache of committed episodes, keyed for idempotent replay alongside
/// billing-certainty provenance (`usage_measured`) and pre-masking spoor provenance.
///
/// Invariant: `by_key` and `by_offset` hold exactly the keys/offsets of `episodes`.
#[derive(Default)]
struct EpisodeStore {
    episodes: VecDeque<CommittedEpisode>,
    by_key: BTreeMap<(SessionId, RequestId), CachedEpisode>,
    by_offset: BTreeSet<Offset>,
}

impl EpisodeStore {
    /// Inserts `episode` in ascending `log_offset` order, keeping at most `capacity` (`>= 1`)
    /// newest episodes and maintaining exact `by_offset` / `by_key` synchronization.
    ///
    /// When already present by `log_offset` or `(session, request_id)`, upgrades `usage_measured`
    /// from `false` to `true` and fills missing spoor provenance in place without duplicating
    /// entries or evicting unrelated episodes.
    fn insert_or_upgrade(
        &mut self,
        episode: CommittedEpisode,
        usage_measured: bool,
        capacity: usize,
    ) -> EpisodeInsertOutcome {
        let key = (episode.record.session, episode.record.request_id);
        let offset = episode.record.log_offset;
        if self.by_offset.contains(&offset) || self.by_key.contains_key(&key) {
            if let Some(existing) = self.by_key.get_mut(&key) {
                if usage_measured {
                    existing.usage_measured = true;
                }
                if existing.spoor.is_none() && episode.spoor.is_some() {
                    existing.spoor = episode.spoor.clone();
                }
            }
            if let Some(spoor) = episode.spoor
                && let Ok(idx) = self
                    .episodes
                    .binary_search_by_key(&offset, |e| e.record.log_offset)
                && self.episodes[idx].spoor.is_none()
            {
                self.episodes[idx].spoor = Some(spoor);
            }
            return EpisodeInsertOutcome::AlreadyPresent;
        }
        if capacity == 0 {
            return EpisodeInsertOutcome::Inserted;
        }
        let pos = self
            .episodes
            .partition_point(|existing| existing.record.log_offset < offset);
        // If cache is already full of strictly newer episodes, skip inserting an older tail entry
        // while still reporting `Inserted` so recovered pass accounting sees the unseen offset.
        if pos == 0 && self.episodes.len() >= capacity {
            return EpisodeInsertOutcome::Inserted;
        }
        self.by_offset.insert(offset);
        self.by_key.insert(
            key,
            CachedEpisode {
                record: episode.record.clone(),
                usage_measured,
                spoor: episode.spoor.clone(),
            },
        );
        self.episodes.insert(pos, episode);
        while self.episodes.len() > capacity
            && let Some(evicted) = self.episodes.pop_front()
        {
            self.by_offset.remove(&evicted.record.log_offset);
            let evicted_key = (evicted.record.session, evicted.record.request_id);
            if self
                .by_key
                .get(&evicted_key)
                .is_some_and(|cur| cur.record.log_offset == evicted.record.log_offset)
            {
                self.by_key.remove(&evicted_key);
            }
        }
        EpisodeInsertOutcome::Inserted
    }

    /// Inserts a durably recovered episode in ascending `log_offset` order iff neither its
    /// `log_offset` nor `(session, request_id)` key is already cached, preserving existing
    /// entries and their exact `usage_measured` provenance.
    fn merge_recovered(&mut self, episode: CommittedEpisode, capacity: usize) -> bool {
        matches!(
            self.insert_or_upgrade(episode, false, capacity),
            EpisodeInsertOutcome::Inserted
        )
    }
}

/// Retained unsettled or paused-for-reconciliation autopilot session holding its
/// exclusive admission permit until the session reservation is fully released.
pub(super) struct PendingBillingSession {
    kernel: HostKernel,
    pub(super) selected_verifiers: Vec<ValidatedName>,
    pub(super) attempt_ids: BTreeMap<RequestId, String>,
    pub(super) capacity_permit: OwnedSemaphorePermit,
    pub(super) spoor_trail: wolves::Trail,
    pub(super) spoor_rises: u32,
}

/// Hard upper bound on simultaneously retained unsettled autopilot billing sessions.
pub(super) const MAX_PENDING_BILLING_SESSIONS: usize = 256;

/// Outcome of rebuilding the episode cache from retained WAL records on open.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct EpisodeRehydration {
    /// Episodes held by the cache after rehydration.
    restored: usize,
    /// Scanned records that carried no rehydratable episode.
    skipped: usize,
}

static NEXT_PIPELINE_INCARNATION: AtomicU64 = AtomicU64::new(1);

fn mint_pipeline_incarnation_id() -> u128 {
    use sha2::{Digest, Sha256};

    let seq = NEXT_PIPELINE_INCARNATION.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let mut hasher = Sha256::new();
    hasher.update(pid.to_le_bytes());
    hasher.update(nanos.to_le_bytes());
    hasher.update(seq.to_le_bytes());
    let digest = hasher.finalize();
    let mut bytes = [0u8; 16];
    bytes.copy_from_slice(&digest[..16]);
    u128::from_be_bytes(bytes)
}

/// Bounded FIFO-evicted table of measured post-dispatch failure receipts for explicit ordinary
/// request coordinates `(session, request_id)` that failed before durable commit (e.g.
/// `PayloadTooLarge`, `StaleEpoch`, commit collision, or post-dispatch security block).
///
/// Retained independently of `SessionRequestAllocator`'s automatic high-water marks so retrying
/// the same explicit `(session, Idempotency-Key)` replays the original `BilledDispatchFailed`
/// receipt without triggering a duplicate billable upstream call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct BilledFailureReceipt {
    pub(super) billed_tokens: u64,
    pub(super) billed_cost_micro_usd: u64,
    pub(super) detail: String,
}

/// Outcome of looking up an explicit `(session, request_id)` in [`BilledFailureReceiptTable`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum BilledFailureLookup {
    /// Detailed receipt is still retained with exact confirmed provider-measured spend.
    Exact(BilledFailureReceipt),
    /// Coordinate falls at or below a compacted non-redispatch ceiling; exact spend is unavailable
    /// and the coordinate may never have been billed, so redispatch is refused without fabricating
    /// billing totals.
    Compacted { compacted_through: RequestId },
}

#[derive(Debug)]
pub(super) struct BilledFailureReceiptTable {
    entries: BTreeMap<(SessionId, RequestId), BilledFailureReceipt>,
    order: std::collections::VecDeque<(SessionId, RequestId)>,
    /// Compact non-redispatch markers retained when detailed receipts are evicted from `entries`
    /// (at most one monotonic `u64` request-ID ceiling per session, bounded by `max_sessions`).
    compact_blocked_through: BTreeMap<SessionId, u64>,
    /// Reference-counted in-flight explicit ordinary dispatches holding session admission capacity
    /// so concurrent post-dispatch failures cannot exceed `max_sessions`.
    pending_sessions: BTreeMap<SessionId, usize>,
    /// Monotonic retired-session floor synchronized from durable partition retirement and explicit
    /// unsettled retirement so late post-dispatch failures never restore retired sessions.
    retired_floor: Option<SessionId>,
    max_entries: usize,
    max_sessions: usize,
}

impl BilledFailureReceiptTable {
    fn new(max_entries: usize, max_sessions: usize) -> Self {
        Self {
            entries: BTreeMap::new(),
            order: std::collections::VecDeque::new(),
            compact_blocked_through: BTreeMap::new(),
            pending_sessions: BTreeMap::new(),
            retired_floor: None,
            max_entries: max_entries.max(1),
            max_sessions: max_sessions.max(1),
        }
    }

    pub(super) fn retired_floor(&self) -> Option<SessionId> {
        self.retired_floor
    }

    pub(super) fn lookup(&self, key: &(SessionId, RequestId)) -> Option<BilledFailureLookup> {
        if let Some(receipt) = self.entries.get(key) {
            return Some(BilledFailureLookup::Exact(receipt.clone()));
        }
        if let Some(&bound) = self.compact_blocked_through.get(&key.0)
            && key.1.get() <= bound
        {
            return Some(BilledFailureLookup::Compacted {
                compacted_through: RequestId(bound),
            });
        }
        None
    }

    fn contains_retained_session(&self, session: SessionId) -> bool {
        self.compact_blocked_through.contains_key(&session)
            || self
                .entries
                .range((session, RequestId(0))..=(session, RequestId(u64::MAX)))
                .next()
                .is_some()
    }

    fn contains_session_or_pending(&self, session: SessionId) -> bool {
        self.pending_sessions.contains_key(&session) || self.contains_retained_session(session)
    }

    pub(super) fn reserved_and_retained_session_count(&self) -> usize {
        let mut sessions = BTreeSet::new();
        for &(s, _) in self.entries.keys() {
            sessions.insert(s);
        }
        for &s in self.compact_blocked_through.keys() {
            sessions.insert(s);
        }
        for &s in self.pending_sessions.keys() {
            sessions.insert(s);
        }
        sessions.len()
    }

    /// Atomically reserves a receipt-session capacity slot for an in-flight explicit ordinary
    /// dispatch on `session`, counting retained and pending sessions together against
    /// `max_sessions`.
    pub(super) fn try_reserve_session(&mut self, session: SessionId) -> Result<(), (usize, usize)> {
        if !self.contains_session_or_pending(session) {
            let active = self.reserved_and_retained_session_count();
            if active >= self.max_sessions {
                return Err((active, self.max_sessions));
            }
        }
        *self.pending_sessions.entry(session).or_insert(0) += 1;
        Ok(())
    }

    /// Releases one pending explicit-dispatch reservation for `session`.
    pub(super) fn release_pending_session(&mut self, session: SessionId) {
        if let Some(count) = self.pending_sessions.get_mut(&session) {
            if *count <= 1 {
                self.pending_sessions.remove(&session);
            } else {
                *count -= 1;
            }
        }
    }

    /// Returns `true` if any request ID in the inclusive range `[first, last]` on `session`
    /// overlaps a retained detailed or compacted billed-failure receipt.
    pub(super) fn has_conflict_in_range(
        &self,
        session: SessionId,
        first: RequestId,
        last: RequestId,
    ) -> bool {
        if self
            .compact_blocked_through
            .get(&session)
            .is_some_and(|&bound| first.get() <= bound)
        {
            return true;
        }
        self.entries
            .range((session, first)..=(session, last))
            .next()
            .is_some()
    }

    /// Returns the smallest request ID `>= candidate` on `session` such that the entire contiguous
    /// range `[start, start + count - 1]` is free of retained detailed and compacted receipts.
    pub(super) fn next_unblocked_range_start(
        &self,
        session: SessionId,
        candidate: RequestId,
        count: u32,
    ) -> Result<RequestId, loopem::AutopilotError> {
        if count == 0 {
            return Err(loopem::AutopilotError::InvalidConfig);
        }
        let span = u64::from(count - 1);
        let mut start = candidate.get();
        if let Some(&bound) = self.compact_blocked_through.get(&session)
            && start <= bound
        {
            start = bound
                .checked_add(1)
                .ok_or(loopem::AutopilotError::RequestIdExhausted { session })?;
        }
        loop {
            let end = start
                .checked_add(span)
                .ok_or(loopem::AutopilotError::RequestIdExhausted { session })?;
            if let Some((&(_, conflict_id), _)) = self
                .entries
                .range((session, RequestId(start))..=(session, RequestId(end)))
                .next_back()
            {
                start = conflict_id
                    .get()
                    .checked_add(1)
                    .ok_or(loopem::AutopilotError::RequestIdExhausted { session })?;
            } else {
                return Ok(RequestId(start));
            }
        }
    }

    /// Returns the smallest request ID `>= candidate` on `session` that is not blocked by a
    /// retained detailed or compacted billed-failure receipt, preventing automatic allocation from
    /// colliding with explicit failed coordinates without exhausting the session on `u64::MAX`.
    pub(super) fn next_unblocked_id(
        &self,
        session: SessionId,
        candidate: RequestId,
    ) -> Result<RequestId, loopem::AutopilotError> {
        self.next_unblocked_range_start(session, candidate, 1)
    }

    pub(super) fn insert(&mut self, key: (SessionId, RequestId), receipt: BilledFailureReceipt) {
        if self
            .retired_floor
            .is_some_and(|floor| key.0.get() <= floor.get())
        {
            // Session is already retired below the authoritative monotonic floor; future
            // admissions for this session fail with SessionBelowDedupFloor, so a late failure
            // must never re-occupy a bounded receipt slot.
            return;
        }
        if let Some(existing) = self.entries.get_mut(&key) {
            *existing = receipt;
            return;
        }
        debug_assert!(
            self.contains_session_or_pending(key.0)
                || self.reserved_and_retained_session_count() < self.max_sessions,
            "receipt insert must not exceed max_sessions"
        );
        if !self.contains_session_or_pending(key.0)
            && self.reserved_and_retained_session_count() >= self.max_sessions
        {
            return;
        }
        while self.entries.len() >= self.max_entries {
            if let Some(oldest) = self.order.pop_front() {
                self.entries.remove(&oldest);
                // Preserve non-redispatch protection in O(1) space per session when evicting a
                // detailed receipt so retrying the oldest failed coordinate never redispatches.
                self.compact_blocked_through
                    .entry(oldest.0)
                    .and_modify(|bound| *bound = (*bound).max(oldest.1.get()))
                    .or_insert(oldest.1.get());
            } else {
                break;
            }
        }
        self.entries.insert(key, receipt);
        self.order.push_back(key);
    }

    pub(super) fn remove(&mut self, key: &(SessionId, RequestId)) {
        if self.entries.remove(key).is_some() {
            self.order.retain(|k| k != key);
        }
    }

    pub(super) fn prune_through(&mut self, floor: SessionId) {
        let next_floor = match self.retired_floor {
            Some(prev) if prev.get() >= floor.get() => prev,
            _ => floor,
        };
        self.retired_floor = Some(next_floor);
        self.entries.retain(|(s, _), _| s.get() > next_floor.get());
        self.order.retain(|(s, _)| s.get() > next_floor.get());
        self.compact_blocked_through
            .retain(|s, _| s.get() > next_floor.get());
    }
}

/// Thread-safe modular service pipeline backing the `lupum` `axum` gateway.
#[derive(Clone)]
pub struct ServicePipeline {
    config: GatewayConfig,
    incarnation_id: u128,
    partition_lock: Arc<Mutex<PartitionCore>>,
    storage: Arc<dyn AsyncPartitionStorage>,
    file_wal: Option<FilePartitionStorage>,
    leader_epoch: Arc<AtomicU64>,
    policy_synced: Arc<AtomicBool>,
    /// Outermost lock serializing policy mutations and fenced sidecar syncs (`policy_tx_lock -> policy -> policy_history`).
    policy_tx_lock: Arc<std::sync::Mutex<()>>,
    policy: Arc<RwLock<RoutingPolicy>>,
    policy_history: Arc<RwLock<Vec<PolicyHistoryRecord>>>,
    providers: ProviderRegistry,
    verifiers: VerifierRegistry,
    tools: Arc<RwLock<ToolRegistry>>,
    plugins: Arc<RwLock<PluginRegistry>>,
    host_scoped_calls: Arc<crate::lupum_plugin::registry::ScopedCallBudgetTable>,
    plugin_generations: Arc<crate::lupum_plugin::registry::PluginGenerationMap>,
    plugin_concurrency_sem: Arc<Semaphore>,
    circuits: Arc<RwLock<RouteCircuitTracker>>,
    wolfgang: Option<WolfgangInspector>,
    polis_ledger: Arc<RwLock<PolisLedger>>,
    ethos_ledger: Arc<RwLock<EthosAuditLedger>>,
    plethos_store: Arc<RwLock<PlethosObjectStore>>,
    r2_client: Option<Arc<R2Client>>,
    r2_sync: Arc<r2_sync::R2Sync>,
    /// Owned exclusively by live `ServicePipeline` clones so queued R2 workers stop once the last
    /// pipeline drops, even if another worker temporarily holds `plethos_store`.
    r2_gateway: Arc<()>,
    kalos_telemetry: Arc<RwLock<KalosTelemetry>>,
    atlantic_coordinator: Arc<RwLock<AtlanticCoordinator>>,
    fabric_router: Arc<RwLock<FabricRouter>>,
    parliament_chamber: Arc<RwLock<ParliamentChamber>>,
    search_engine: Arc<RwLock<SearchEngine>>,
    attest_signing_key: Option<Vec<u8>>,
    api_bearer_token: Option<String>,
    finance_analyses_count: Arc<AtomicU64>,
    ci_audits_count: Arc<AtomicU64>,
    attestations_count: Arc<AtomicU64>,
    tabular_analyses_count: Arc<AtomicU64>,
    slo_evaluations_count: Arc<AtomicU64>,
    chaos_drills_count: Arc<AtomicU64>,
    helena_notifications: Arc<RwLock<HelenaNotificationEngine>>,
    next_auto_session_id: Arc<AtomicU64>,
    active_autopilots: Arc<RwLock<BTreeMap<SessionId, Arc<AtomicBool>>>>,
    pending_billing_kernels: Arc<RwLock<BTreeMap<SessionId, PendingBillingSession>>>,
    billing_capacity_sem: Arc<Semaphore>,
    campaigns: CampaignBook,
    optimizer: PolicyOptimizer,
    episode_store: Arc<RwLock<EpisodeStore>>,
    request_allocator: Arc<RwLock<SessionRequestAllocator>>,
    in_flight_requests: Arc<RwLock<BTreeSet<(SessionId, RequestId)>>>,
    billed_failure_receipts: Arc<RwLock<BilledFailureReceiptTable>>,
    next_subscriber_id: Arc<AtomicU64>,
    pending_unregister_subscribers: Arc<std::sync::Mutex<Vec<SubscriberId>>>,
    total_episodes: Arc<AtomicU64>,
    total_passes: Arc<AtomicU64>,
    total_spoor_flow_denials: Arc<AtomicU64>,
    pending_pass_ranges: Arc<RwLock<Vec<(u64, u64)>>>,
    monotonic_tick: Arc<AtomicU64>,
    telemetry_tx: broadcast::Sender<PipelineEvent>,
}

fn validate_initial_policy(policy: &RoutingPolicy) -> Result<(), PipelineError> {
    if policy.version.get() == 0 {
        return Err(PipelineError::InvalidInput(
            "initial routing policy version must be >= 1".into(),
        ));
    }
    Ok(())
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
        storage: MemoryPartitionStorage,
        initial_policy: RoutingPolicy,
        providers: ProviderRegistry,
        verifiers: VerifierRegistry,
    ) -> Result<Self, PipelineError> {
        let plugin_registry = plugins::build_plugin_registry(&config)?;
        Self::open_memory_with_plugins(
            config,
            storage,
            initial_policy,
            providers,
            verifiers,
            plugin_registry,
        )
    }

    pub(crate) fn open_memory_with_plugins(
        config: GatewayConfig,
        mut storage: MemoryPartitionStorage,
        initial_policy: RoutingPolicy,
        providers: ProviderRegistry,
        verifiers: VerifierRegistry,
        plugin_registry: PluginRegistry,
    ) -> Result<Self, PipelineError> {
        validate_initial_policy(&initial_policy)?;
        let core = recover_and_fence_sync(&config, &mut storage, None)?;
        let initial_hw = loup::PartitionStorage::lease_high_water_tick(&storage);
        let records = read_rehydration_window(&storage, config.max_retained_episodes)?;
        let async_storage: Arc<dyn AsyncPartitionStorage> = Arc::new(storage);
        let pipeline = Self::from_core(
            config,
            core,
            async_storage,
            None,
            initial_policy,
            providers,
            verifiers,
            plugin_registry,
        )?;
        pipeline.sync_tick_floor(initial_hw);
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
        validate_initial_policy(&initial_policy)?;
        let plugin_registry = plugins::build_plugin_registry(&config)?;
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
                let tail_records = recovery::read_range_complete_async(
                    storage.as_ref(),
                    ckpt.committed_offset,
                    tail_offset,
                )
                .await?;
                ckpt.replay_tail(
                    durable_epoch,
                    retention_floor,
                    &tail_records,
                    config.partition.dedup_window_capacity,
                    config.partition.max_dedup_sessions,
                )?
            } else {
                let records = recovery::read_range_complete_async(
                    storage.as_ref(),
                    retention_floor,
                    tail_offset,
                )
                .await?;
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
        let durable_hw = storage.lease_high_water_tick().await?;
        let records =
            read_rehydration_window_async(storage.as_ref(), config.max_retained_episodes).await?;
        let file_wal = storage.file_wal();
        let pipeline = if file_wal.is_some() {
            tokio::task::spawn_blocking(move || {
                Self::from_core(
                    config,
                    core,
                    storage,
                    file_wal,
                    initial_policy,
                    providers,
                    verifiers,
                    plugin_registry,
                )
            })
            .await
            .map_err(|_| PipelineError::Internal("pipeline open blocking task failed".into()))??
        } else {
            Self::from_core(
                config,
                core,
                storage,
                None,
                initial_policy,
                providers,
                verifiers,
                plugin_registry,
            )?
        };
        pipeline.sync_tick_floor(durable_hw);
        pipeline.rehydrate_episodes(&records);
        Ok(pipeline)
    }

    /// Synchronously opens a service pipeline backed by a local [`FilePartitionStorage`] WAL,
    /// recovering durable state, fencing leadership to `durable_epoch + 1`, and rehydrating the
    /// episode cache and any durable promoted routing policy history.
    pub fn open_file_wal(
        config: GatewayConfig,
        wal: FilePartitionStorage,
        initial_policy: RoutingPolicy,
        providers: ProviderRegistry,
        verifiers: VerifierRegistry,
    ) -> Result<Self, PipelineError> {
        let plugin_registry = plugins::build_plugin_registry(&config)?;
        Self::open_file_wal_with_plugins(
            config,
            wal,
            initial_policy,
            providers,
            verifiers,
            plugin_registry,
        )
    }

    pub(crate) fn open_file_wal_with_plugins(
        config: GatewayConfig,
        mut wal: FilePartitionStorage,
        initial_policy: RoutingPolicy,
        providers: ProviderRegistry,
        verifiers: VerifierRegistry,
        plugin_registry: PluginRegistry,
    ) -> Result<Self, PipelineError> {
        validate_initial_policy(&initial_policy)?;
        let compacted_session_floor = wal.compacted_session_floor();
        let core = recover_and_fence_sync(&config, &mut wal, compacted_session_floor)?;
        let initial_hw = loup::PartitionStorage::lease_high_water_tick(&wal);
        let records = read_rehydration_window(&wal, config.max_retained_episodes)?;
        let wal_handle = wal.clone();
        let storage: Arc<dyn AsyncPartitionStorage> = Arc::new(wal);
        let pipeline = Self::from_core(
            config,
            core,
            storage,
            Some(wal_handle),
            initial_policy,
            providers,
            verifiers,
            plugin_registry,
        )?;
        pipeline.sync_tick_floor(initial_hw);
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
        validate_initial_policy(&initial_policy)?;
        let plugin_registry = plugins::build_plugin_registry(&config)?;
        let incarnation = config
            .core_incarnation
            .unwrap_or_else(mint_core_incarnation);
        let core = PartitionCore::recover(config.partition, incarnation, snapshot)?;
        Self::from_core(
            config,
            core,
            storage,
            None,
            initial_policy,
            providers,
            verifiers,
            plugin_registry,
        )
    }

    /// Executes durable two-phase epoch fencing and tail/CAS reconciliation against storage,
    /// advancing leadership to a strictly greater epoch and synchronizing allocator high-water
    /// marks, committed offset counters, and verified-pass totals from the reconciled partition.
    pub async fn fence_leadership(&self) -> Result<Epoch, PipelineError> {
        let mut core = self.partition_lock.lock().await;
        let (installed, snapshot) = self
            .fence_and_record_reconciled_range_locked(&mut core)
            .await?;
        self.account_pending_pass_gaps(snapshot.retention_floor.get())
            .await?;
        Ok(installed)
    }

    #[allow(clippy::too_many_arguments)]
    fn from_core(
        mut config: GatewayConfig,
        core: PartitionCore,
        storage: Arc<dyn AsyncPartitionStorage>,
        file_wal: Option<FilePartitionStorage>,
        initial_policy: RoutingPolicy,
        providers: ProviderRegistry,
        mut verifiers: VerifierRegistry,
        plugin_registry: PluginRegistry,
    ) -> Result<Self, PipelineError> {
        validate_initial_policy(&initial_policy)?;
        // Register all built-in Marcellus design RLVR verifiers as opt-in hooks so they never
        // slow down unrelated turns while always remaining callable by name.
        for challenge in builtin_challenges() {
            if let Ok(vid) =
                ValidatedName::new(format!("marcellus-design-{}", challenge.challenge_id))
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
        let plugin_concurrency_limit =
            plugins::validate_plugin_concurrency_limit(config.max_concurrent_plugin_calls)?;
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
        let attest_signing_key = config
            .attest_signing_key
            .clone()
            .filter(|k| !k.is_empty())
            .or_else(|| {
                std::env::var("LUPUM_ATTEST_KEY")
                    .ok()
                    .filter(|s| !s.trim().is_empty())
                    .map(String::into_bytes)
            });
        let api_bearer_token = config
            .api_bearer_token
            .clone()
            .filter(|t| !t.trim().is_empty())
            .or_else(|| {
                std::env::var("LUPUM_API_TOKEN")
                    .ok()
                    .filter(|s| !s.trim().is_empty())
            });
        let file_wal = file_wal.or_else(|| storage.file_wal());
        let initial_leader_epoch = if matches!(core.ownership(), loup::EpochOwnership::Active) {
            core.epoch().get()
        } else {
            0
        };
        let (active_policy, policy_history, initial_policy_synced) = if let Some(ref wal) = file_wal
        {
            if initial_leader_epoch == 0 {
                // Constructed via `from_recovery_snapshot` in `Fenced` state: defer durable
                // sidecar synchronization until `fence_leadership()` installs a leader epoch
                // and keep `policy_synced = false` so no stale mutation or dispatch proceeds.
                (initial_policy, Vec::new(), false)
            } else {
                let expected_epoch = Epoch(initial_leader_epoch);
                let (pol, hist) = wal.with_fenced_dir(
                    expected_epoch,
                    |dir| -> Result<(RoutingPolicy, Vec<PolicyHistoryRecord>), PipelineError> {
                        let loaded = load_policy_history(dir).map_err(PipelineError::Internal)?;
                        if let Some(last) = loaded.last() {
                            if let Ok(restored) = routing_policy_from_record(last)
                                && restored.version >= initial_policy.version
                                && restored
                                    .targets
                                    .iter()
                                    .all(|t| providers.get(t.provider.as_str()).is_some())
                            {
                                recovery::ensure_policy_head_synced(dir, last)
                                    .map_err(PipelineError::Internal)?;
                                Ok((restored, loaded))
                            } else {
                                let mut history = loaded;
                                let mut base = initial_policy;
                                let next_ver = match history.last() {
                                    Some(h) => h
                                        .version
                                        .max(base.version.get())
                                        .checked_add(1)
                                        .ok_or_else(|| {
                                            PipelineError::InvalidInput(
                                                "routing policy version exhausted (u64::MAX)"
                                                    .into(),
                                            )
                                        })?,
                                    None => base.version.get(),
                                };
                                base.version = PolicyVersion(next_ver);
                                let prev_hash = history
                                    .last()
                                    .map_or(POLICY_HISTORY_GENESIS_SHA256, |h| {
                                        h.entry_sha256.as_str()
                                    })
                                    .to_owned();
                                let rec = build_policy_history_record(
                                    &base,
                                    initial_offset.get(),
                                    "config_rebaseline",
                                    &prev_hash,
                                );
                                history.push(rec);
                                persist_policy_history(dir, &history)
                                    .map_err(|e| PipelineError::Internal(e.into_message()))?;
                                Ok((base, history))
                            }
                        } else {
                            let first = build_policy_history_record(
                                &initial_policy,
                                initial_offset.get(),
                                "initial",
                                POLICY_HISTORY_GENESIS_SHA256,
                            );
                            let history = vec![first];
                            persist_policy_history(dir, &history)
                                .map_err(|e| PipelineError::Internal(e.into_message()))?;
                            Ok((initial_policy, history))
                        }
                    },
                )??;
                (pol, hist, true)
            }
        } else {
            let first = build_policy_history_record(
                &initial_policy,
                initial_offset.get(),
                "initial",
                POLICY_HISTORY_GENESIS_SHA256,
            );
            (initial_policy, vec![first], true)
        };

        let (telemetry_tx, _) = broadcast::channel(config.telemetry_channel_capacity.max(16));
        let circuit_cfg = config.circuit_breaker;
        let billing_capacity_limit = config
            .partition
            .max_dedup_sessions
            .clamp(1, MAX_PENDING_BILLING_SESSIONS);
        let initial_snapshot = core.recovery_snapshot();
        let pipeline = Self {
            config,
            incarnation_id: mint_pipeline_incarnation_id(),
            partition_lock: Arc::new(Mutex::new(core)),
            storage,
            file_wal,
            leader_epoch: Arc::new(AtomicU64::new(initial_leader_epoch)),
            policy_synced: Arc::new(AtomicBool::new(initial_policy_synced)),
            policy_tx_lock: Arc::new(std::sync::Mutex::new(())),
            policy: Arc::new(RwLock::new(active_policy)),
            policy_history: Arc::new(RwLock::new(policy_history)),
            providers,
            verifiers,
            tools: Arc::new(RwLock::new(ToolRegistry::new())),
            host_scoped_calls: plugin_registry.host_scoped_calls(),
            plugin_generations: plugin_registry.registration_generations(),
            plugins: Arc::new(RwLock::new(plugin_registry)),
            plugin_concurrency_sem: Arc::new(Semaphore::new(plugin_concurrency_limit)),
            circuits: Arc::new(RwLock::new(RouteCircuitTracker::new(circuit_cfg))),
            wolfgang,
            polis_ledger: Arc::new(RwLock::new(polis_ledger)),
            ethos_ledger: Arc::new(RwLock::new(ethos_ledger)),
            plethos_store: Arc::new(RwLock::new(plethos_store)),
            r2_client,
            r2_sync: Arc::default(),
            r2_gateway: Arc::new(()),
            kalos_telemetry: Arc::new(RwLock::new(KalosTelemetry::default())),
            atlantic_coordinator: Arc::new(RwLock::new(AtlanticCoordinator::default())),
            fabric_router: Arc::new(RwLock::new(FabricRouter::default())),
            parliament_chamber: Arc::new(RwLock::new(ParliamentChamber::default())),
            search_engine: Arc::new(RwLock::new(SearchEngine::with_builtin_corpus())),
            attest_signing_key,
            api_bearer_token,
            finance_analyses_count: Arc::new(AtomicU64::new(0)),
            ci_audits_count: Arc::new(AtomicU64::new(0)),
            attestations_count: Arc::new(AtomicU64::new(0)),
            tabular_analyses_count: Arc::new(AtomicU64::new(0)),
            slo_evaluations_count: Arc::new(AtomicU64::new(0)),
            chaos_drills_count: Arc::new(AtomicU64::new(0)),
            helena_notifications: Arc::new(RwLock::new(HelenaNotificationEngine::default())),
            next_auto_session_id: Arc::new(AtomicU64::new(0x5345_5300_0000_0001)),
            active_autopilots: Arc::new(RwLock::new(BTreeMap::new())),
            pending_billing_kernels: Arc::new(RwLock::new(BTreeMap::new())),
            billing_capacity_sem: Arc::new(Semaphore::new(billing_capacity_limit)),
            campaigns: CampaignBook::default(),
            optimizer,
            episode_store: Arc::new(RwLock::new(EpisodeStore::default())),
            request_allocator: Arc::new(RwLock::new(SessionRequestAllocator::new(partition_id))),
            in_flight_requests: Arc::new(RwLock::new(BTreeSet::new())),
            billed_failure_receipts: Arc::new(RwLock::new(BilledFailureReceiptTable::new(
                billing_capacity_limit.saturating_mul(16).clamp(64, 4_096),
                billing_capacity_limit,
            ))),
            next_subscriber_id: Arc::new(AtomicU64::new(1)),
            pending_unregister_subscribers: Arc::new(std::sync::Mutex::new(Vec::new())),
            total_episodes: Arc::new(AtomicU64::new(initial_offset.get())),
            total_passes: Arc::new(AtomicU64::new(0)),
            total_spoor_flow_denials: Arc::new(AtomicU64::new(0)),
            pending_pass_ranges: Arc::new(RwLock::new(Vec::new())),
            monotonic_tick: Arc::new(AtomicU64::new(1)),
            telemetry_tx,
        };
        // Seed allocator high-water marks directly from durable partition dedup windows
        // (including evicted floors and exhausted IDs) independently of the bounded
        // episode-body rehydration window.
        pipeline.sync_allocator_from_partition_snapshot(&initial_snapshot);
        Ok(pipeline)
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

    pub(super) fn drain_pending_subscribers_locked(&self, core: &mut PartitionCore) {
        let pending = {
            let mut q = self
                .pending_unregister_subscribers
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            if q.is_empty() {
                return;
            }
            std::mem::take(&mut *q)
        };
        for stale in pending {
            let _ = core.unregister_subscriber(stale);
        }
    }

    async fn drain_pending_stream_subscribers(&self) {
        let mut core = self.partition_lock.lock().await;
        self.drain_pending_subscribers_locked(&mut core);
    }

    /// Registers a live stream subscriber in [`PartitionCore`] at the current tail offset,
    /// returning its assigned [`SubscriberId`] and live event receiver.
    pub async fn register_stream_subscriber(
        &self,
    ) -> Result<(SubscriberId, broadcast::Receiver<PipelineEvent>), PipelineError> {
        let id = SubscriberId(self.next_subscriber_id.fetch_add(1, Ordering::Relaxed));
        let mut core = self.partition_lock.lock().await;
        self.drain_pending_subscribers_locked(&mut core);
        let tail = core.committed_offset();
        core.register_subscriber(id, tail)?;
        Ok((id, self.telemetry_tx.subscribe()))
    }

    /// Unregisters a stream subscriber from [`PartitionCore`] (idempotent on disconnect).
    pub async fn unregister_stream_subscriber(&self, id: SubscriberId) {
        let mut core = self.partition_lock.lock().await;
        self.drain_pending_subscribers_locked(&mut core);
        let _ = core.unregister_subscriber(id);
    }

    /// Synchronously unregisters `id` if the partition lock is uncontended, or records it on
    /// this pipeline so the next admission or metrics read drains it even if dropped outside a
    /// Tokio runtime or after its HTTP router has been discarded.
    pub fn queue_unregister_stream_subscriber(&self, id: SubscriberId) {
        if let Ok(mut core) = self.partition_lock.try_lock() {
            self.drain_pending_subscribers_locked(&mut core);
            let _ = core.unregister_subscriber(id);
            return;
        }
        self.pending_unregister_subscribers
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push(id);
        if let Ok(handle) = tokio::runtime::Handle::try_current() {
            let pipeline = self.clone();
            handle.spawn(async move {
                pipeline.drain_pending_stream_subscribers().await;
            });
        }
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

    /// Ensures future [`Self::next_tick`] calls start strictly above `high_water` so restarted
    /// or newly fenced leaders never encounter `StorageError::TickRegression`.
    pub(super) fn sync_tick_floor(&self, high_water: Tick) {
        let min_next = high_water.get().saturating_add(1).max(1);
        self.monotonic_tick.fetch_max(min_next, Ordering::Relaxed);
    }

    /// Bounded per-send / shutdown timeout for HTTP SSE streaming responses derived from the
    /// effective admissible routing policy's provider stream timeouts (clamped to at least 50 ms).
    pub(crate) fn streaming_delivery_timeout(
        &self,
        effective_policy: Option<&RoutingPolicy>,
        route_hint: Option<&ValidatedName>,
    ) -> std::time::Duration {
        let live_guard;
        let policy = match effective_policy {
            Some(p) => p,
            None => {
                live_guard = self.policy.read().expect("policy lock");
                &*live_guard
            }
        };
        let hinted = route_hint.and_then(|hint| {
            policy
                .targets
                .iter()
                .filter(|t| t.enabled && t.weight > 0 && (&t.route_id == hint || &t.model == hint))
                .filter_map(|t| self.providers.get(t.provider.as_str()))
                .map(|p| p.stream_timeout())
                .max()
        });
        let timeout = hinted.unwrap_or_else(|| {
            policy
                .targets
                .iter()
                .filter(|t| t.enabled && t.weight > 0)
                .filter_map(|t| self.providers.get(t.provider.as_str()))
                .map(|p| p.stream_timeout())
                .max()
                .unwrap_or(std::time::Duration::from_secs(30))
        });
        timeout.max(std::time::Duration::from_millis(50))
    }

    /// Returns the configured `wolfgang` cybersecurity inspector, if enabled.
    pub fn wolfgang_inspector(&self) -> Option<&WolfgangInspector> {
        self.wolfgang.as_ref()
    }

    /// Returns a cloned snapshot of the active [`RoutingPolicy`] for read-only diagnostics.
    pub fn routing_policy_snapshot(&self) -> RoutingPolicy {
        self.policy.read().expect("policy lock").clone()
    }

    /// Configured HTTP API bearer token, if authentication middleware is enabled.
    pub fn api_bearer_token(&self) -> Option<&str> {
        self.api_bearer_token.as_deref()
    }

    /// Returns `true` when an attestation signing key is configured (via config or `LUPUM_ATTEST_KEY`).
    pub fn attestation_configured(&self) -> bool {
        self.attest_signing_key.is_some()
    }

    /// Returns the hash-chained history of active routing policies recorded since initialization.
    pub fn policy_history(&self) -> Vec<PolicyHistoryRecord> {
        self.policy_history
            .read()
            .expect("policy history lock")
            .clone()
    }

    /// Requests cooperative cancellation of an actively running autopilot session, or
    /// explicitly cancels and releases a reconciled `Ready` session awaiting continuation.
    ///
    /// Returns `true` if `session` was signaled or cancelled.
    pub fn cancel_autopilot(&self, session: SessionId) -> bool {
        // Lock order `pending_billing_kernels` -> `active_autopilots` matches finish/drop handoff
        // in `drive_autopilot_kernel` and `AutopilotKernelGuard::drop`, ensuring an acknowledged
        // cancellation can never be lost between active flag retirement and pending publication.
        let mut pending = self
            .pending_billing_kernels
            .write()
            .expect("pending billing kernels lock");
        {
            let guard = self
                .active_autopilots
                .read()
                .expect("active autopilots lock");
            if let Some(flag) = guard.get(&session) {
                flag.store(true, Ordering::Release);
                return true;
            }
        }
        if let Some(entry) = pending.get_mut(&session) {
            if matches!(entry.kernel.state(), loopem::AutopilotState::Ready)
                && entry.kernel.is_billing_settled()
            {
                let _ = entry.kernel.cancel();
                let released = entry
                    .kernel
                    .release_from(
                        &mut self
                            .request_allocator
                            .write()
                            .expect("request allocator lock"),
                    )
                    .is_ok();
                if released {
                    pending.remove(&session);
                    return true;
                }
            } else if matches!(
                entry.kernel.state(),
                loopem::AutopilotState::AwaitingBillingSettlement {
                    cancelled: false,
                    ..
                } | loopem::AutopilotState::Halted(loopem::HaltReason::IndeterminateSpend {
                    cancelled: false,
                    ..
                })
            ) && entry.kernel.cancel().is_ok()
            {
                entry.selected_verifiers.clear();
                return true;
            }
        }
        false
    }

    /// Returns the list of currently executing autopilot session IDs.
    pub fn active_autopilot_sessions(&self) -> Vec<u64> {
        self.active_autopilots
            .read()
            .expect("active autopilots lock")
            .keys()
            .map(|s| s.get())
            .collect()
    }

    /// Registers a custom [`ToolHandler`] callable by [`Self::run_agent`] and advertised by `GET /v1/tools`.
    pub fn register_tool(&self, handler: Arc<dyn ToolHandler>) {
        self.tools.write().expect("tools lock").register(handler);
    }

    /// Lists all built-in and custom registered tools with their JSON Schema definitions.
    pub fn list_tools(&self) -> Vec<ToolDescriptor> {
        self.tools.read().expect("tools lock").list_descriptors()
    }

    /// Lists all available built-in and custom tool descriptors paired atomically with their
    /// `wolves::spoor` profiles.
    ///
    /// Captures custom handler `Arc`s under a single read lock and releases the guard BEFORE
    /// invoking `definition()` or `spoor_profile()`, so reentrant callbacks (for example calling
    /// `register_tool` inside `spoor_profile`) cannot deadlock.
    pub(crate) fn list_tools_with_spoor(&self) -> Vec<(ToolDescriptor, crate::ToolSpoorProfile)> {
        let custom_handlers = {
            let guard = self.tools.read().expect("tools lock");
            guard.snapshot_handlers()
        };
        let mut by_name: BTreeMap<String, (ToolDescriptor, crate::ToolSpoorProfile)> =
            BTreeMap::new();
        for def in crate::tools::builtin_tool_definitions() {
            let profile = crate::tools::builtin_tool_spoor_profile(&def.name);
            by_name.insert(
                def.name.clone(),
                (
                    ToolDescriptor {
                        name: def.name,
                        description: def.description.unwrap_or_default(),
                        parameters: def.parameters,
                        builtin: true,
                    },
                    profile,
                ),
            );
        }
        for (name, handler) in custom_handlers {
            let def = handler.definition();
            let profile = handler.spoor_profile();
            by_name.insert(
                name,
                (
                    ToolDescriptor {
                        name: def.name,
                        description: def.description.unwrap_or_default(),
                        parameters: def.parameters,
                        builtin: false,
                    },
                    profile,
                ),
            );
        }
        by_name.into_values().collect()
    }

    /// Looks up a custom registered [`ToolHandler`] by exact name.
    pub(crate) fn get_custom_tool(&self, name: &str) -> Option<Arc<dyn ToolHandler>> {
        self.tools.read().expect("tools lock").get(name).cloned()
    }

    /// Allocates and reserves a monotonic request identifier for `session` from the shared
    /// session-aware request allocator (preventing collisions between HTTP and Rust callers).
    pub fn next_compat_request_id(&self, session: SessionId) -> Result<RequestId, PipelineError> {
        self.allocate_committed_single_request_id(session)
    }
}

#[cfg(test)]
mod sec1b_pipeline_tests {
    use super::*;

    #[tokio::test]
    async fn contended_drop_outside_tokio_enqueues_and_drains_on_next_admission_and_metrics() {
        let mut cfg = GatewayConfig::default();
        cfg.partition.max_subscribers = 1;
        let pipeline = ServicePipeline::with_local_defaults(cfg).unwrap();
        let (sub_id, _rx) = pipeline.register_stream_subscriber().await.unwrap();

        // Hold partition_lock so try_lock() fails and forces the pending_unregister_subscribers
        // queue path from a thread outside any Tokio runtime.
        let lock_guard = pipeline.partition_lock.lock().await;
        let pipe_for_thread = pipeline.clone();
        std::thread::spawn(move || {
            pipe_for_thread.queue_unregister_stream_subscriber(sub_id);
        })
        .join()
        .unwrap();
        assert_eq!(
            pipeline
                .pending_unregister_subscribers
                .lock()
                .unwrap()
                .as_slice(),
            &[sub_id]
        );
        drop(lock_guard);

        // Next admission drains the queued ID directly at max_subscribers=1 (no prior metrics call).
        let (sub_id_2, _rx_2) = pipeline.register_stream_subscriber().await.unwrap();
        assert_ne!(sub_id_2, sub_id);

        // Contended drop again, then verify metrics_snapshot also drains cleanly to 0.
        let lock_guard_2 = pipeline.partition_lock.lock().await;
        let pipe_for_thread_2 = pipeline.clone();
        std::thread::spawn(move || {
            pipe_for_thread_2.queue_unregister_stream_subscriber(sub_id_2);
        })
        .join()
        .unwrap();
        drop(lock_guard_2);
        let snap = pipeline.metrics_snapshot().await;
        assert_eq!(snap.partition.subscriber_count, 0);
    }
}
