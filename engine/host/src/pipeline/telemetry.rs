//! Episode query/analytics snapshots, WAL log inspection, compaction, metrics, and episode rehydration.

use std::collections::BTreeMap;
use std::sync::atomic::Ordering;
use std::time::Instant;

use loopem::AutopilotError;
use loup::{
    CommandId, CompactionCompletion, DedupDecision, DurableLogRecord, EpisodeRecord, Epoch,
    EpochOwnership, InflightAppendState, LeaseToken, Offset, PartitionCore, PartitionError,
    PipelineStage, RequestId, SessionId, StorageCommand, StorageError, Tick, ValidatedName,
};
use lupo::OptimizerConfig;

use super::circuit::{
    AnalyticsBreakdownRow, AnalyticsSnapshot, CircuitHealthSummary, CircuitState,
    summarize_latencies,
};
use super::core::{extract_cached_tool_calls, resolve_route_or_model_in_policy};
use super::{
    EpisodeInsertOutcome, EpisodeQuery, EpisodeQueryPage, EpisodeRehydration,
    GatewayMetricsSnapshot, PipelineError, PipelineEvent, RoutedOutcome, ServicePipeline,
};
use crate::episode_frame::{self, CommittedEpisode, FrameDecodeError};
use crate::verifier::VerifierDescriptor;

/// Committed episode paired atomically with its optional `wolves::spoor` provenance.
pub type EpisodeWithSpoor = (
    EpisodeRecord,
    Option<crate::episode_frame::EpisodeSpoorProvenance>,
);

/// Paginated episode query snapshot with atomic per-episode `wolves::spoor` provenance.
#[derive(Clone, Debug)]
pub struct EpisodeWithSpoorPage {
    /// Matching retained episodes paired atomically with their committed spoor provenance.
    pub episodes: Vec<EpisodeWithSpoor>,
    /// Total retained episodes matching the query before pagination.
    pub total_matched: usize,
    /// Cursor (`episode_id`) for requesting the next page when more results exist: pass as
    /// `after_episode_id` for forward pagination (`query.after_episode_id.is_some()`), or as
    /// `before_episode_id` for backward newest-window pagination (`query.after_episode_id.is_none()`).
    pub next_cursor: Option<u64>,
}

impl ServicePipeline {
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

    /// Atomically returns up to `limit` most recent RLVR episodes (ordered oldest-to-newest)
    /// paired with their committed `wolves::spoor` provenance under a single read lock.
    pub fn list_episodes_with_spoor(&self, limit: usize) -> Vec<EpisodeWithSpoor> {
        let guard = self.episode_store.read().expect("episode store lock");
        let len = guard.episodes.len();
        let skip = len.saturating_sub(limit);
        guard
            .episodes
            .iter()
            .skip(skip)
            .map(|e| (e.record.clone(), e.spoor.clone()))
            .collect()
    }

    /// Resolves a route hint matching either a configured `route_id` or `model` name.
    ///
    /// Empty strings, `"auto"`, and `"default"` (case-insensitive) resolve to `None` so the
    /// active [`loup::RoutingPolicy`] performs weighted selection with fallbacks.
    pub fn resolve_route_or_model(
        &self,
        hint: &str,
    ) -> Result<Option<ValidatedName>, PipelineError> {
        let policy = self.policy.read().expect("policy lock");
        resolve_route_or_model_in_policy(&policy, hint)
    }

    /// Returns descriptors for all registered default and opt-in RLVR verifiers.
    pub fn list_verifiers(&self) -> Vec<VerifierDescriptor> {
        self.verifiers.list_descriptors()
    }

    /// Returns the active `lupo` optimizer configuration.
    pub fn optimizer_config(&self) -> OptimizerConfig {
        self.config.optimizer
    }

    /// Looks up one retained [`EpisodeRecord`] by exact `episode_id`.
    pub fn get_episode(&self, episode_id: u64) -> Option<EpisodeRecord> {
        self.get_episode_with_spoor(episode_id).map(|(ep, _)| ep)
    }

    /// Atomically snapshots one retained [`EpisodeRecord`] together with its committed
    /// `wolves::spoor` provenance under a single episode-store read lock.
    pub fn get_episode_with_spoor(&self, episode_id: u64) -> Option<EpisodeWithSpoor> {
        self.episode_store
            .read()
            .expect("episode store lock")
            .episodes
            .iter()
            .find(|e| e.record.episode_id.get() == episode_id)
            .map(|e| (e.record.clone(), e.spoor.clone()))
    }

    /// Queries retained episodes with rich filtering and cursor pagination.
    pub fn query_episodes(&self, query: &EpisodeQuery) -> EpisodeQueryPage {
        let page = self.query_episodes_with_spoor(query);
        EpisodeQueryPage {
            episodes: page.episodes.into_iter().map(|(ep, _)| ep).collect(),
            total_matched: page.total_matched,
            next_cursor: page.next_cursor,
        }
    }

    /// Atomically queries retained episodes paired with their committed `wolves::spoor`
    /// provenance under a single episode-store read lock.
    pub fn query_episodes_with_spoor(&self, query: &EpisodeQuery) -> EpisodeWithSpoorPage {
        let store = self.episode_store.read().expect("episode store lock");
        let matched: Vec<EpisodeWithSpoor> = store
            .episodes
            .iter()
            .filter(|entry| {
                let ep = &entry.record;
                if let Some(after) = query.after_episode_id
                    && ep.episode_id.get() <= after
                {
                    return false;
                }
                if let Some(before) = query.before_episode_id
                    && ep.episode_id.get() >= before
                {
                    return false;
                }
                if let Some(sid) = query.session_id
                    && ep.session.get() != sid
                {
                    return false;
                }
                if let Some(ref tg) = query.task_group
                    && ep.task_group.as_ref().map(ValidatedName::as_str) != Some(tg.as_str())
                {
                    return false;
                }
                if let Some(ref rid) = query.route_id
                    && ep.route_id.as_str() != rid.as_str()
                {
                    return false;
                }
                if let Some(ref prov) = query.provider
                    && ep.response.provider.as_str() != prov.as_str()
                {
                    return false;
                }
                if let Some(ref model) = query.model
                    && ep.response.model.as_str() != model.as_str()
                {
                    return false;
                }
                if let Some(pass) = query.verified_pass
                    && ep.all_verifiers_passed() != pass
                {
                    return false;
                }
                if let Some(min_score) = query.min_score_bps
                    && ep.mean_score_bps() < min_score
                {
                    return false;
                }
                if let Some(pv) = query.policy_version
                    && ep.policy_version.get() != pv
                {
                    return false;
                }
                true
            })
            .map(|entry| (entry.record.clone(), entry.spoor.clone()))
            .collect();
        let total_matched = matched.len();
        let limit = query.limit.unwrap_or(100).clamp(1, 4_096);
        let (episodes, has_more) = if query.after_episode_id.is_some() {
            let has_more = matched.len() > limit;
            (
                matched.into_iter().take(limit).collect::<Vec<_>>(),
                has_more,
            )
        } else {
            let skip = matched.len().saturating_sub(limit);
            let has_more = skip > 0;
            (matched.into_iter().skip(skip).collect::<Vec<_>>(), has_more)
        };
        let next_cursor = if has_more {
            if query.after_episode_id.is_some() {
                episodes.last().map(|(e, _)| e.episode_id.get())
            } else {
                episodes.first().map(|(e, _)| e.episode_id.get())
            }
        } else {
            None
        };
        EpisodeWithSpoorPage {
            episodes,
            total_matched,
            next_cursor,
        }
    }

    /// Computes live cost, token, RLVR pass-rate, latency, and circuit-health analytics
    /// across retained episodes (optionally filtered by `task_group` and/or `session_id`).
    pub fn analytics_snapshot(
        &self,
        task_group: Option<&str>,
        session_id: Option<u64>,
    ) -> AnalyticsSnapshot {
        let (policy_version, targets) = {
            let guard = self.policy.read().expect("policy lock");
            (guard.version.get(), guard.targets.clone())
        };
        let store = self.episode_store.read().expect("episode store lock");

        #[derive(Default)]
        struct Acc {
            episodes: u64,
            verified_passes: u64,
            score_sum: i128,
            prompt_tokens: u64,
            completion_tokens: u64,
            cached_prompt_tokens: u64,
            total_cost_micro_usd: u64,
            latencies_us: Vec<u64>,
        }
        impl Acc {
            fn push(&mut self, ep: &EpisodeRecord) {
                self.episodes = self.episodes.saturating_add(1);
                if ep.all_verifiers_passed() {
                    self.verified_passes = self.verified_passes.saturating_add(1);
                }
                self.score_sum += i128::from(ep.mean_score_bps());
                self.prompt_tokens = self
                    .prompt_tokens
                    .saturating_add(ep.response.usage.prompt_tokens);
                self.completion_tokens = self
                    .completion_tokens
                    .saturating_add(ep.response.usage.completion_tokens);
                self.cached_prompt_tokens = self
                    .cached_prompt_tokens
                    .saturating_add(ep.response.usage.cached_tokens);
                self.total_cost_micro_usd =
                    self.total_cost_micro_usd.saturating_add(ep.cost_micro_usd);
                let exec_us = ep
                    .stages
                    .iter()
                    .find(|s| s.stage == PipelineStage::Execute)
                    .map_or_else(
                        || ep.stages.iter().map(|s| s.elapsed_us).sum(),
                        |s| s.elapsed_us,
                    );
                self.latencies_us.push(exec_us);
            }
            fn into_row(self, key: String) -> AnalyticsBreakdownRow {
                let pass_rate_bps = if self.episodes > 0 {
                    ((u128::from(self.verified_passes) * 10_000) / u128::from(self.episodes)) as u32
                } else {
                    0
                };
                let mean_score_bps = if self.episodes > 0 {
                    (self.score_sum / i128::from(self.episodes)) as i32
                } else {
                    0
                };
                let mean_cost_micro_usd = self
                    .total_cost_micro_usd
                    .checked_div(self.episodes)
                    .unwrap_or(0);
                let (p50_latency_us, p95_latency_us, mean_latency_us) =
                    summarize_latencies(&self.latencies_us);
                AnalyticsBreakdownRow {
                    key,
                    episodes: self.episodes,
                    verified_passes: self.verified_passes,
                    pass_rate_bps,
                    mean_score_bps,
                    prompt_tokens: self.prompt_tokens,
                    completion_tokens: self.completion_tokens,
                    cached_prompt_tokens: self.cached_prompt_tokens,
                    total_cost_micro_usd: self.total_cost_micro_usd,
                    mean_cost_micro_usd,
                    p50_latency_us,
                    p95_latency_us,
                    mean_latency_us,
                }
            }
        }

        let mut overall = Acc::default();
        let mut by_route: BTreeMap<String, Acc> = BTreeMap::new();
        let mut by_provider: BTreeMap<String, Acc> = BTreeMap::new();
        let mut by_task_group: BTreeMap<String, Acc> = BTreeMap::new();

        for committed in &store.episodes {
            let ep = &committed.record;
            if let Some(tg) = task_group
                && ep.task_group.as_ref().map(|v| v.as_str()) != Some(tg)
            {
                continue;
            }
            if let Some(sid) = session_id
                && ep.session.get() != sid
            {
                continue;
            }
            overall.push(ep);
            by_route
                .entry(ep.route_id.as_str().to_owned())
                .or_default()
                .push(ep);
            by_provider
                .entry(ep.response.provider.as_str().to_owned())
                .or_default()
                .push(ep);
            let tg_key = ep
                .task_group
                .as_ref()
                .map_or_else(|| "<ungrouped>".to_owned(), |v| v.as_str().to_owned());
            by_task_group.entry(tg_key).or_default().push(ep);
        }

        let pass_rate_bps = if overall.episodes > 0 {
            ((u128::from(overall.verified_passes) * 10_000) / u128::from(overall.episodes)) as u32
        } else {
            0
        };
        let mean_score_bps = if overall.episodes > 0 {
            (overall.score_sum / i128::from(overall.episodes)) as i32
        } else {
            0
        };
        let (p50_latency_us, p95_latency_us, mean_latency_us) =
            summarize_latencies(&overall.latencies_us);
        let total_tokens = overall
            .prompt_tokens
            .saturating_add(overall.completion_tokens);
        let total_cost_usd = format!(
            "{}.{:06}",
            overall.total_cost_micro_usd / 1_000_000,
            overall.total_cost_micro_usd % 1_000_000
        );

        let circuits = self.circuits.read().expect("circuits lock");
        let now = Instant::now();
        let mut closed_routes = 0usize;
        let mut open_routes = 0usize;
        let mut half_open_routes = 0usize;
        let mut route_circuits = Vec::with_capacity(targets.len());
        for t in &targets {
            let status = circuits.status_of(t.route_id.as_str(), now);
            match status.state {
                CircuitState::Closed => closed_routes += 1,
                CircuitState::Open => open_routes += 1,
                CircuitState::HalfOpen => half_open_routes += 1,
            }
            route_circuits.push(status);
        }

        AnalyticsSnapshot {
            policy_version,
            task_group_filter: task_group.map(ToOwned::to_owned),
            session_id_filter: session_id,
            total_episodes: overall.episodes,
            verified_passes: overall.verified_passes,
            pass_rate_bps,
            mean_score_bps,
            prompt_tokens: overall.prompt_tokens,
            completion_tokens: overall.completion_tokens,
            cached_prompt_tokens: overall.cached_prompt_tokens,
            total_tokens,
            total_cost_micro_usd: overall.total_cost_micro_usd,
            total_cost_usd,
            p50_latency_us,
            p95_latency_us,
            mean_latency_us,
            by_route: by_route.into_iter().map(|(k, v)| v.into_row(k)).collect(),
            by_provider: by_provider
                .into_iter()
                .map(|(k, v)| v.into_row(k))
                .collect(),
            by_task_group: by_task_group
                .into_iter()
                .map(|(k, v)| v.into_row(k))
                .collect(),
            circuit_health: CircuitHealthSummary {
                total_routes: targets.len(),
                closed_routes,
                open_routes,
                half_open_routes,
                routes: route_circuits,
            },
        }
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
        // Account for any pending verified-pass recovery ranges intersecting `up_to_offset`
        // BEFORE beginning compaction so compaction can never discard uncounted passing episodes.
        let has_overlapping_pending = {
            let ranges = self
                .pending_pass_ranges
                .read()
                .expect("pending pass ranges lock");
            ranges
                .iter()
                .any(|(start, _end)| *start < up_to_offset.get())
        };
        if has_overlapping_pending {
            self.account_pending_pass_gaps(core.retention_floor().get())
                .await?;
        }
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
        // Guard the pending compaction reservation across BOTH `compact_below` and
        // `retention_floor` awaits: if this future is cancelled while waiting on `wal.lock`,
        // dropping the guard settles the reservation as `Indeterminate` so `fence_leadership`
        // can recover the partition instead of stranding `PartitionCore` in `Pending`.
        struct CompactionCancelGuard<'a> {
            core: Option<&'a mut PartitionCore>,
            command_id: CommandId,
        }
        impl Drop for CompactionCancelGuard<'_> {
            fn drop(&mut self) {
                if let Some(core) = self.core.take() {
                    let _ = core.complete_compaction(CompactionCompletion::Indeterminate {
                        command_id: self.command_id,
                    });
                }
            }
        }
        let mut cancel_guard = CompactionCancelGuard {
            core: Some(&mut *core),
            command_id,
        };
        match self
            .storage
            .compact_below(expected_epoch, reserved_cutoff, checkpoint)
            .await
        {
            Ok(reclaimed) => match self.storage.retention_floor().await {
                Ok(new_floor) => {
                    let core = cancel_guard.core.take().expect("compaction guard active");
                    let _ = core.complete_compaction(CompactionCompletion::Compacted {
                        command_id,
                        new_floor,
                    })?;
                    if let Some(retired) = core.retired_session_floor() {
                        let mut alloc = self
                            .request_allocator
                            .write()
                            .expect("request allocator lock");
                        alloc.prune_retired_sessions(retired);
                        self.billed_failure_receipts
                            .write()
                            .expect("billed failure receipts lock")
                            .prune_through(retired);
                    }
                    Ok(reclaimed)
                }
                Err(err) => {
                    // Leaving `cancel_guard` armed settles compaction as `Indeterminate` on drop.
                    drop(cancel_guard);
                    Err(PipelineError::Storage(err))
                }
            },
            Err(StorageError::StaleEpoch { durable, .. }) => {
                let core = cancel_guard.core.take().expect("compaction guard active");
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
                drop(cancel_guard);
                Err(PipelineError::Storage(StorageError::IoFailure))
            }
            Err(err) => {
                let core = cancel_guard.core.take().expect("compaction guard active");
                let _ = core.complete_compaction(CompactionCompletion::Failed { command_id });
                Err(PipelineError::Storage(err))
            }
        }
    }

    /// Captures a live monitoring snapshot of partition state, routes, and episode counters.
    pub async fn metrics_snapshot(&self) -> GatewayMetricsSnapshot {
        let partition = {
            let mut core = self.partition_lock.lock().await;
            self.drain_pending_subscribers_locked(&mut core);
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
            total_spoor_flow_denials: self.total_spoor_flow_denials.load(Ordering::Relaxed),
            current_tick: Tick(self.monotonic_tick.load(Ordering::Relaxed)),
        }
    }

    /// Records a `wolves::spoor` information-flow denial counter increment and broadcasts a
    /// redacted, bounded [`PipelineEvent::SpoorFlowDenied`] telemetry event.
    pub(crate) fn record_spoor_flow_denial(
        &self,
        surface: &'static str,
        session_id: Option<u64>,
        spoor_trail: crate::tools::AgentSpoorSnapshot,
        detail: &str,
    ) {
        self.total_spoor_flow_denials
            .fetch_add(1, Ordering::Relaxed);
        let sanitized = sanitize_spoor_event_detail(self.wolfgang.as_ref(), detail);
        let _ = self.telemetry_tx.send(PipelineEvent::SpoorFlowDenied {
            surface: surface.to_owned(),
            session_id,
            spoor_trail,
            detail: sanitized,
        });
    }

    pub(super) async fn check_dedup_outcome(
        &self,
        key: (SessionId, RequestId),
        min_run_offset: Option<Offset>,
        is_provisional: bool,
        required_lease: Option<LeaseToken>,
    ) -> Result<Option<RoutedOutcome>, PipelineError> {
        let snapshot_admission = |core: &PartitionCore| {
            let synced = self.policy_synced.load(Ordering::Acquire);
            let still_active = if is_provisional {
                self.request_allocator
                    .read()
                    .expect("request allocator lock")
                    .is_provisional_single(key.0, key.1)
            } else {
                true
            };
            (
                core.check_dedup(key.0, key.1),
                core.ownership(),
                core.inflight(),
                core.epoch(),
                still_active,
                synced,
            )
        };
        let (
            mut decision,
            mut ownership,
            mut inflight,
            mut core_epoch,
            mut provisional_still_active,
            mut policy_synced,
            mut active_lease,
            mut durable_high_water_tick,
        ) = {
            let core = self.partition_lock.lock().await;
            let snap = snapshot_admission(&core);
            let (active, durable_hw) = if required_lease.is_some() {
                self.storage.active_lease_and_high_water().await?
            } else {
                (None, Tick(0))
            };
            (
                snap.0, snap.1, snap.2, snap.3, snap.4, snap.5, active, durable_hw,
            )
        };
        let validate_required_lease = |epoch: Epoch,
                                       durable_active: Option<LeaseToken>,
                                       durable_hw: Tick|
         -> Result<(), PipelineError> {
            if let Some(req_lease) = required_lease {
                if req_lease.epoch != epoch {
                    return Err(PipelineError::Storage(StorageError::StaleEpoch {
                        presented: req_lease.epoch,
                        durable: epoch,
                    }));
                }
                self.sync_tick_floor(durable_hw);
                let now_tick = Tick(
                    self.monotonic_tick
                        .load(Ordering::Acquire)
                        .max(durable_hw.get()),
                );
                if durable_active != Some(req_lease) || !req_lease.is_valid_at(epoch, now_tick) {
                    return Err(PipelineError::Storage(StorageError::LeaseRejected));
                }
            }
            Ok(())
        };
        if matches!(decision, DedupDecision::Fresh) {
            if !policy_synced {
                return Err(PipelineError::Internal(
                    "routing policy is out of sync with durable policy history; recover leadership before dispatching"
                        .into(),
                ));
            }
            validate_required_lease(core_epoch, active_lease, durable_high_water_tick)?;
        }
        // When backed by a shared FilePartitionStorage WAL, validate the core's installed epoch
        // against on-disk `epoch.meta` on Tokio's blocking pool BEFORE admitting fresh billable
        // provider work, then REVALIDATE `(epoch, policy_synced, ownership, dedup, provisional,
        // active_lease, durable_high_water_tick)` under `partition_lock` so concurrent policy-sync
        // failures, recoveries, or peer-observed lease expiries/revocations cannot race past
        // admission.
        if let Some(wal) = self.file_wal.clone() {
            const MAX_ADMISSION_REVALIDATIONS: usize = 4;
            let mut revalidated = false;
            for _ in 0..MAX_ADMISSION_REVALIDATIONS {
                if !matches!(decision, DedupDecision::Fresh)
                    || !matches!(ownership, EpochOwnership::Active)
                    || (is_provisional && !provisional_still_active)
                {
                    revalidated = true;
                    break;
                }
                if !policy_synced {
                    return Err(PipelineError::Internal(
                        "routing policy is out of sync with durable policy history; recover leadership before dispatching"
                            .into(),
                    ));
                }
                validate_required_lease(core_epoch, active_lease, durable_high_water_tick)?;
                let checked_epoch = core_epoch;
                let wal_clone = wal.clone();
                let verify_res = tokio::task::spawn_blocking(move || {
                    wal_clone.verify_active_epoch(checked_epoch)
                })
                .await
                .map_err(|_| {
                    PipelineError::Internal("WAL epoch check blocking task failed".into())
                })?;
                let (
                    next_decision,
                    next_ownership,
                    next_inflight,
                    next_epoch,
                    next_still_active,
                    next_synced,
                    next_active_lease,
                    next_durable_hw,
                ) = {
                    let core = self.partition_lock.lock().await;
                    if let Err(err) = verify_res {
                        if matches!(err, StorageError::StaleEpoch { .. })
                            && core.epoch() == checked_epoch
                            && self.leader_epoch.load(Ordering::Acquire) == checked_epoch.get()
                        {
                            self.policy_synced.store(false, Ordering::Release);
                        }
                        return Err(PipelineError::Storage(err));
                    }
                    let snap = snapshot_admission(&core);
                    let (active, durable_hw) = if required_lease.is_some() {
                        self.storage.active_lease_and_high_water().await?
                    } else {
                        (None, Tick(0))
                    };
                    (
                        snap.0, snap.1, snap.2, snap.3, snap.4, snap.5, active, durable_hw,
                    )
                };
                decision = next_decision;
                ownership = next_ownership;
                inflight = next_inflight;
                core_epoch = next_epoch;
                provisional_still_active = next_still_active;
                policy_synced = next_synced;
                active_lease = next_active_lease;
                durable_high_water_tick = next_durable_hw;
                if matches!(decision, DedupDecision::Fresh) {
                    if !policy_synced {
                        return Err(PipelineError::Internal(
                            "routing policy is out of sync with durable policy history; recover leadership before dispatching"
                                .into(),
                        ));
                    }
                    validate_required_lease(core_epoch, active_lease, durable_high_water_tick)?;
                }
                if core_epoch == checked_epoch {
                    revalidated = true;
                    break;
                }
            }
            if !revalidated {
                return Err(PipelineError::Internal(
                    "leadership epoch changed repeatedly during admission verification; retry request"
                        .into(),
                ));
            }
        }
        // A provisionally allocated automatic request ID MUST remain fresh and active against
        // the reconciled partition; if concurrent recovery discovered a durable record for `key`
        // and promoted it via `mark_used`, reject instead of replaying an unrelated cached response.
        // Permanent dedup-floor rejections (`SessionRetired` / `EvictedWindowTooOld`) are preserved
        // verbatim below so they are never masked as retryable `DuplicateInFlight`.
        if is_provisional
            && (matches!(decision, DedupDecision::Duplicate { .. })
                || (matches!(decision, DedupDecision::Fresh) && !provisional_still_active))
        {
            return Err(PipelineError::DuplicateInFlight {
                session: key.0,
                request_id: key.1,
            });
        }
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
                if let Some(cached_entry) = self
                    .episode_store
                    .read()
                    .expect("episode store lock")
                    .by_key
                    .get(&key)
                    .cloned()
                {
                    let (cached_calls, cached_finish) =
                        extract_cached_tool_calls(&cached_entry.record.response.content);
                    let synthetic = !cached_calls.is_empty()
                        && cached_entry
                            .record
                            .response
                            .content
                            .trim_start()
                            .starts_with("{\"tool_calls\":");
                    return Ok(Some(RoutedOutcome {
                        deduplicated: true,
                        episode: cached_entry.record,
                        tool_calls: cached_calls,
                        finish_reason: cached_finish,
                        usage_measured: cached_entry.usage_measured,
                        spoor_trail: crate::tools::AgentSpoorSnapshot::from_spoor(
                            wolves::Spoor::PRISTINE,
                        ),
                        spoor_rises: 0,
                        raw_assistant_spoor: wolves::Spoor::PRISTINE,
                        raw_completion_spoor: wolves::Spoor::PRISTINE,
                        raw_verifier_spoor: wolves::Spoor::PRISTINE,
                        cached_spoor: cached_entry.spoor.clone(),
                        committed_spoor: cached_entry.spoor,
                        assistant_text_is_synthetic_tool_envelope: synthetic,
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
            DedupDecision::Fresh => {
                // Reject fresh provider dispatches while the partition lacks active leadership or
                // carries an unresolved indeterminate append so explicit retries before recovery
                // never duplicate billable provider calls.
                match ownership {
                    EpochOwnership::Active => {}
                    EpochOwnership::FencingPending {
                        command_id,
                        target_epoch,
                    } => {
                        return Err(PipelineError::Partition(PartitionError::FencePending {
                            command_id,
                            target_epoch,
                        }));
                    }
                    EpochOwnership::Fenced { observed_epoch } => {
                        return Err(PipelineError::Partition(PartitionError::LeaderFenced {
                            observed_epoch,
                        }));
                    }
                }
                match inflight {
                    Some(InflightAppendState::Indeterminate(existing)) => {
                        return Err(PipelineError::Partition(
                            PartitionError::AppendOutcomeUnknown {
                                command_id: existing.command_id,
                                offset: existing.offset,
                            },
                        ));
                    }
                    Some(InflightAppendState::Pending(existing)) => {
                        return Err(PipelineError::Partition(
                            PartitionError::AppendAlreadyInflight {
                                inflight_offset: existing.offset,
                            },
                        ));
                    }
                    None => {}
                }
                Ok(None)
            }
        }
    }

    /// Seeds and prunes the request-ID allocator directly from `PartitionCore`'s authoritative
    /// durable dedup windows (`retired_session_floor`, active `entries`, and `max_evicted` floors)
    /// independently of the bounded episode-body cache.
    pub(super) fn sync_allocator_from_partition_snapshot(&self, snapshot: &loup::RecoverySnapshot) {
        let mut allocator = self
            .request_allocator
            .write()
            .expect("request allocator lock");
        if let Some(retired) = snapshot.retired_session_floor {
            allocator.prune_retired_sessions(retired);
            self.billed_failure_receipts
                .write()
                .expect("billed failure receipts lock")
                .prune_through(retired);
        }
        for (&session, window) in &snapshot.dedup_sessions {
            let highest_used = window
                .entries()
                .keys()
                .next_back()
                .copied()
                .into_iter()
                .chain(window.max_evicted())
                .max();
            if let Some(req_id) = highest_used {
                allocator.sync_durable_high_water(session, req_id);
            }
        }
    }

    /// Merges newly visible durable records after online partition recovery in ascending
    /// `log_offset` order without duplicating already-cached episodes or overwriting their
    /// `usage_measured` provenance.
    ///
    /// `total_episodes` and `total_passes` are accounted independently from the authoritative
    /// reconciled partition offset and pending recovery gaps so cache capacity never truncates
    /// metrics accounting.
    pub(super) fn merge_recovered_episodes(
        &self,
        records: &[DurableLogRecord],
        retired_session_floor: Option<SessionId>,
    ) {
        let mut store = self.episode_store.write().expect("episode store lock");
        let mut allocator = self
            .request_allocator
            .write()
            .expect("request allocator lock");
        if let Some(floor) = retired_session_floor {
            allocator.prune_retired_sessions(floor);
            self.billed_failure_receipts
                .write()
                .expect("billed failure receipts lock")
                .prune_through(floor);
        }
        for record in records {
            if let Ok(committed) = episode_frame::decode_frame(record) {
                if retired_session_floor.is_none_or(|f| committed.record.session.get() > f.get()) {
                    allocator.sync_durable_high_water(
                        committed.record.session,
                        committed.record.request_id,
                    );
                }
                let _ = store.merge_recovered(committed, self.config.max_retained_episodes);
            }
        }
    }

    /// Rebuilds the episode cache from retained committed `records` (ascending offsets), keeping
    /// at most `max_retained_episodes` of the newest rehydratable episodes.
    ///
    /// Mirrors [`Self::record_episode`]'s cache and allocator effects without re-broadcasting
    /// telemetry or recounting metrics, which already cover pre-restart commits.
    pub(super) fn rehydrate_episodes(&self, records: &[DurableLogRecord]) -> EpisodeRehydration {
        let mut outcome = EpisodeRehydration::default();
        let mut store = self.episode_store.write().expect("episode store lock");
        let mut allocator = self
            .request_allocator
            .write()
            .expect("request allocator lock");
        for record in records {
            match episode_frame::decode_frame(record) {
                Ok(committed) => {
                    allocator.sync_durable_high_water(
                        committed.record.session,
                        committed.record.request_id,
                    );
                    // Rehydrated WAL frames do not persist provider usage-certainty provenance;
                    // mark conservatively as unmeasured on replay.
                    store.insert_or_upgrade(committed, false, self.config.max_retained_episodes);
                }
                Err(FrameDecodeError::Legacy | FrameDecodeError::BodyElided) => {
                    outcome.skipped += 1;
                }
                Err(err) => {
                    tracing::warn!(
                        target: "lupum::pipeline::telemetry",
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
            target: "lupum::pipeline::telemetry",
            restored = outcome.restored,
            skipped = outcome.skipped,
            "rehydrated episode cache from retained log records"
        );
        outcome
    }

    pub(super) fn record_episode(
        &self,
        committed: CommittedEpisode,
        usage_measured: bool,
        retired_session_floor: Option<SessionId>,
    ) {
        let episode = &committed.record;
        let verified_pass = episode.all_verifiers_passed();
        let (spoor_trail, spoor_rises) = committed
            .spoor
            .as_ref()
            .map_or((None, None), |s| (Some(s.trail.clone()), Some(s.rises)));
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
            spoor_trail,
            spoor_rises,
        };
        let session = episode.session;
        let request_id = episode.request_id;
        let log_offset_next = episode.log_offset.get().saturating_add(1);
        // Maintain consistent lock order (`episode_store` then `request_allocator`) with
        // `merge_recovered_episodes` and keep `total_episodes` aligned to committed offsets.
        let outcome = {
            let mut store = self.episode_store.write().expect("episode store lock");
            let outcome = store.insert_or_upgrade(
                committed,
                usage_measured,
                self.config.max_retained_episodes,
            );
            let mut alloc = self
                .request_allocator
                .write()
                .expect("request allocator lock");
            let _ = alloc.mark_used(session, request_id);
            if let Some(floor) = retired_session_floor {
                alloc.prune_retired_sessions(floor);
                self.billed_failure_receipts
                    .write()
                    .expect("billed failure receipts lock")
                    .prune_through(floor);
            }
            outcome
        };
        self.total_episodes
            .fetch_max(log_offset_next, Ordering::Relaxed);
        if matches!(outcome, EpisodeInsertOutcome::Inserted) {
            if verified_pass {
                self.total_passes.fetch_add(1, Ordering::Relaxed);
            }
            let _ = self.telemetry_tx.send(event);
        }
    }
}

const MAX_SPOOR_EVENT_DETAIL_CHARS: usize = 256;

fn sanitize_spoor_event_detail(
    inspector: Option<&crate::wolfgang::WolfgangInspector>,
    raw: &str,
) -> String {
    let mut sanitized = raw.to_owned();
    if let Some(inspector) = inspector {
        inspector.mask_ingress_text(&mut sanitized);
        let _ = inspector.sanitize_response_text(&mut sanitized);
    }
    let masker = crate::wolfgang::baseline_secret_masker();
    masker.mask_ingress_text(&mut sanitized);
    let _ = masker.sanitize_response_text(&mut sanitized);
    let clean: String = sanitized
        .chars()
        .map(|c| if c.is_control() { ' ' } else { c })
        .collect();
    if clean.chars().count() > MAX_SPOOR_EVENT_DETAIL_CHARS {
        let truncated: String = clean.chars().take(MAX_SPOOR_EVENT_DETAIL_CHARS).collect();
        format!("{truncated}...")
    } else {
        clean
    }
}

#[cfg(test)]
mod spoor_telemetry_tests {
    use super::*;

    #[test]
    fn sanitize_spoor_event_detail_masks_secrets_strips_controls_and_bounds_length() {
        let raw = format!(
            "blocked\n\x1b[31msecret=sk-live-1234567890abcdefghijklmno {}",
            "x".repeat(400)
        );
        let out = sanitize_spoor_event_detail(None, &raw);
        assert!(!out.contains("sk-live-1234567890abcdefghijklmno"));
        assert!(!out.chars().any(char::is_control));
        assert!(out.ends_with("..."));
        assert_eq!(out.chars().count(), MAX_SPOOR_EVENT_DETAIL_CHARS + 3);
    }
}
