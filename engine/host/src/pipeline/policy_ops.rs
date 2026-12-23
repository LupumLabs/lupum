//! Routing policy mutations, optimizer evaluation, rollback, circuit tracking, and RLVR rollouts.

use std::borrow::Cow;
use std::cmp::Reverse;
use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

use loup::{
    ChatRequest, EpisodeRecord, Epoch, PolicyVersion, RequestId, RouteTarget, RoutingPolicy,
    SessionId, StorageError, ValidatedName,
};
use lupo::{CohortObservation, PromotionGate, evaluate_episode_groups};
use tokio::sync::Semaphore;
use tokio::task::JoinSet;

use super::circuit::RouteCircuitStatus;
use super::core::{
    BatchStopGuard, PanickedWorkerLog, SpoorPolicyPreflight, TurnDispatchProgress,
    WorkerPanicGuard, compile_inline_verifiers, record_spoor_rise,
};
use super::recovery::{
    POLICY_HISTORY_GENESIS_SHA256, PolicyHistoryPersistError, build_policy_history_record,
    load_policy_history, persist_policy_history, routing_policy_from_record,
};
use super::{
    OptimizerEvaluation, PipelineError, PipelineEvent, PolicyConflictStage, PolicyHistoryRecord,
    RolloutCohortReport, RolloutCohortRequest, RoutePatch, RouteTelemetryView, ServicePipeline,
};
use crate::episode_frame::CommittedEpisode;
use crate::helena::NotificationEventKind;
use crate::provider::{CompletionOptions, RouteAttemptTelemetry};

impl ServicePipeline {
    /// Evaluates retained episodes with `lupo` and optionally promotes an approved policy update.
    /// Evaluates retained episodes against a captured `RoutingPolicy` snapshot without
    /// mutating the live policy or re-checking live optimistic-concurrency guards.
    pub(super) fn evaluate_optimizer_on_snapshot(
        &self,
        snapshot: &RoutingPolicy,
    ) -> Result<OptimizerEvaluation, PipelineError> {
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
        let proposal = self
            .optimizer
            .propose_update_with_cohorts(snapshot, &observations)?;
        Ok(OptimizerEvaluation {
            groups,
            proposal,
            applied: false,
            active_policy_version: snapshot.version,
        })
    }

    /// Evaluates retained episodes via `lupo` and optionally promotes the routing policy.
    pub fn evaluate_optimizer(&self, apply: bool) -> Result<OptimizerEvaluation, PipelineError> {
        self.evaluate_optimizer_checked(apply, None)
    }

    /// Evaluates retained episodes via `lupo` and optionally promotes the routing policy,
    /// enforcing an optional optimistic concurrency check against `expected_policy_version`
    /// atomically under the policy write lock.
    pub fn evaluate_optimizer_checked(
        &self,
        apply: bool,
        expected_policy_version: Option<u64>,
    ) -> Result<OptimizerEvaluation, PipelineError> {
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

        let _tx_guard = if apply {
            let guard = self.policy_tx_lock.lock().expect("policy tx lock");
            if !self.policy_synced.load(Ordering::Acquire) {
                return Err(PipelineError::Internal(
                    "routing policy is out of sync with durable policy history; recover leadership before mutating"
                        .into(),
                ));
            }
            Some(guard)
        } else {
            None
        };
        let current_policy = self.policy.read().expect("policy lock").clone();
        let current_version = current_policy.version.get();
        if let Some(expected) = expected_policy_version
            && expected != current_version
        {
            return Err(PipelineError::PolicyVersionConflict {
                expected,
                current: current_version,
                stage: PolicyConflictStage::Preflight,
                episodes_committed: 0,
            });
        }
        let proposal = self
            .optimizer
            .propose_update_with_cohorts(&current_policy, &observations)?;
        let mut applied = false;
        let mut active_policy_version = current_policy.version;
        if apply && proposal.gate == PromotionGate::Approved {
            let from_version = current_policy.version.get();
            if from_version.checked_add(1).is_none() {
                return Err(PipelineError::InvalidInput(
                    "routing policy version exhausted (u64::MAX)".into(),
                ));
            }
            let updated = self.optimizer.apply_proposal(&current_policy, &proposal)?;
            let to_version = updated.version.get();
            if to_version <= from_version {
                return Err(PipelineError::InvalidInput(
                    "routing policy version exhausted (u64::MAX)".into(),
                ));
            }
            let tx = _tx_guard
                .as_ref()
                .expect("policy tx lock held when apply=true");
            self.publish_policy_version_locked(tx, from_version, updated, "lupo_promotion")?;
            active_policy_version = PolicyVersion(to_version);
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
        Ok(OptimizerEvaluation {
            groups,
            proposal,
            applied,
            active_policy_version,
        })
    }

    /// Async wrapper for [`Self::evaluate_optimizer_checked`] that runs the complete blocking
    /// policy lock and durable WAL sidecar publication on Tokio's blocking pool.
    pub async fn evaluate_optimizer_checked_async(
        &self,
        apply: bool,
        expected_policy_version: Option<u64>,
    ) -> Result<OptimizerEvaluation, PipelineError> {
        if !apply {
            return self.evaluate_optimizer_checked(false, expected_policy_version);
        }
        let pipe = self.clone();
        tokio::task::spawn_blocking(move || {
            pipe.evaluate_optimizer_checked(true, expected_policy_version)
        })
        .await
        .map_err(|_| PipelineError::Internal("optimizer promotion blocking task failed".into()))?
    }

    /// Rolls the active [`RoutingPolicy`] back to the exact route targets of `target_version`,
    /// assigning a strictly greater monotonic [`PolicyVersion`] (`current + 1`) and persisting
    /// the new hash-chained [`PolicyHistoryRecord`] durably when backed by `FilePartitionStorage`.
    pub fn rollback_policy(
        &self,
        target_version: u64,
    ) -> Result<PolicyHistoryRecord, PipelineError> {
        self.rollback_policy_checked(target_version, None)
    }

    /// Rolls back the active routing policy to `target_version`, enforcing an optional
    /// optimistic concurrency guard against `expected_policy_version` under the policy write lock.
    pub fn rollback_policy_checked(
        &self,
        target_version: u64,
        expected_policy_version: Option<u64>,
    ) -> Result<PolicyHistoryRecord, PipelineError> {
        let tx = self.policy_tx_lock.lock().expect("policy tx lock");
        if !self.policy_synced.load(Ordering::Acquire) {
            return Err(PipelineError::Internal(
                "routing policy is out of sync with durable policy history; recover leadership before mutating"
                    .into(),
            ));
        }
        let (current_version, target_record) = {
            let policy_guard = self.policy.read().expect("policy lock");
            let current_version = policy_guard.version.get();
            if let Some(expected) = expected_policy_version
                && expected != current_version
            {
                return Err(PipelineError::PolicyVersionConflict {
                    expected,
                    current: current_version,
                    stage: PolicyConflictStage::Preflight,
                    episodes_committed: 0,
                });
            }
            let history = self.policy_history.read().expect("policy history lock");
            let target_record = history
                .iter()
                .find(|r| r.version == target_version)
                .cloned()
                .ok_or_else(|| {
                    PipelineError::NotFound(format!(
                        "policy version v{target_version} not found in policy history"
                    ))
                })?;
            (current_version, target_record)
        };
        let mut restored =
            routing_policy_from_record(&target_record).map_err(PipelineError::Internal)?;
        for target in &restored.targets {
            if self.providers.get(target.provider.as_str()).is_none() {
                return Err(PipelineError::InvalidInput(format!(
                    "cannot rollback to v{target_version}: provider `{}` is no longer registered",
                    target.provider
                )));
            }
        }
        let from_version = current_version;
        let to_version = from_version.checked_add(1).ok_or_else(|| {
            PipelineError::InvalidInput("routing policy version exhausted (u64::MAX)".into())
        })?;
        restored.version = PolicyVersion(to_version);
        let rec = self.publish_policy_version_locked(
            &tx,
            from_version,
            restored,
            format!("rollback_to_v{target_version}"),
        )?;
        let _ = self.telemetry_tx.send(PipelineEvent::PolicyPromoted {
            from_version,
            to_version,
            overall_pass_rate_bps: 10_000,
        });
        Ok(rec)
    }

    /// Async wrapper for [`Self::rollback_policy_checked`] that runs the complete blocking
    /// policy transaction off Tokio worker threads.
    pub async fn rollback_policy_checked_async(
        &self,
        target_version: u64,
        expected_policy_version: Option<u64>,
    ) -> Result<PolicyHistoryRecord, PipelineError> {
        let pipe = self.clone();
        tokio::task::spawn_blocking(move || {
            pipe.rollback_policy_checked(target_version, expected_policy_version)
        })
        .await
        .map_err(|_| PipelineError::Internal("policy rollback blocking task failed".into()))?
    }

    /// Returns active routes annotated with live retained episode telemetry.
    pub fn list_routes_with_telemetry(&self) -> Vec<RouteTelemetryView> {
        self.list_routes_with_telemetry_snapshot().1
    }

    /// Atomically captures the active policy version and its exact route targets under one
    /// policy read lock, then annotates those targets with live episode and circuit telemetry.
    pub fn list_routes_with_telemetry_snapshot(&self) -> (u64, Vec<RouteTelemetryView>) {
        let (policy_version, targets) = {
            let guard = self.policy.read().expect("policy lock");
            (guard.version.get(), guard.targets.clone())
        };
        let store = self.episode_store.read().expect("episode store lock");
        let mut stats: BTreeMap<&str, (u64, u64, i128, u128)> = BTreeMap::new();
        for committed in &store.episodes {
            let ep = &committed.record;
            let entry = stats.entry(ep.route_id.as_str()).or_insert((0, 0, 0, 0));
            entry.0 += 1;
            if ep.all_verifiers_passed() {
                entry.1 += 1;
            }
            entry.2 += i128::from(ep.mean_score_bps());
            entry.3 += u128::from(ep.cost_micro_usd);
        }
        let circuits = self.circuits.read().expect("circuits lock");
        let now = Instant::now();
        let routes = targets
            .into_iter()
            .map(|t| {
                let (count, passes, score_sum, cost_sum) = stats
                    .get(t.route_id.as_str())
                    .copied()
                    .unwrap_or((0, 0, 0, 0));
                let pass_rate_bps = if count > 0 {
                    ((u128::from(passes) * 10_000) / u128::from(count)) as u32
                } else {
                    0
                };
                let mean_score_bps = if count > 0 {
                    (score_sum / i128::from(count)) as i32
                } else {
                    0
                };
                let mean_cost_micro_usd = if count > 0 {
                    (cost_sum / u128::from(count)) as u64
                } else {
                    0
                };
                let circuit = circuits.status_of(t.route_id.as_str(), now);
                RouteTelemetryView {
                    route_id: t.route_id.as_str().to_owned(),
                    provider: t.provider.as_str().to_owned(),
                    model: t.model.as_str().to_owned(),
                    max_context_tokens: t.max_context_tokens,
                    cost_in_micro_usd_per_1k: t.cost_in_micro_usd_per_1k,
                    cost_out_micro_usd_per_1k: t.cost_out_micro_usd_per_1k,
                    weight: t.weight,
                    enabled: t.enabled,
                    retained_episodes: count,
                    verified_passes: passes,
                    pass_rate_bps,
                    mean_score_bps,
                    mean_cost_micro_usd,
                    circuit_state: circuit.state,
                    consecutive_failures: circuit.consecutive_failures,
                    p50_latency_us: circuit.p50_latency_us,
                    p95_latency_us: circuit.p95_latency_us,
                    mean_latency_us: circuit.mean_latency_us,
                }
            })
            .collect();
        (policy_version, routes)
    }

    /// Resets a route's adaptive circuit breaker back to [`crate::pipeline::CircuitState::Closed`].
    pub fn reset_route_circuit(&self, route_id: &str) -> Result<RouteCircuitStatus, PipelineError> {
        let exists = self
            .policy
            .read()
            .expect("policy lock")
            .targets
            .iter()
            .any(|t| t.route_id.as_str() == route_id);
        if !exists {
            return Err(PipelineError::NotFound(format!(
                "route `{route_id}` not found in active routing policy"
            )));
        }
        let now = Instant::now();
        let status = self
            .circuits
            .write()
            .expect("circuits lock")
            .reset(route_id, now);
        Ok(status)
    }

    pub(super) fn circuit_filtered_policy_from<'a>(
        &self,
        base: &'a RoutingPolicy,
        filter_open_circuits: bool,
    ) -> Cow<'a, RoutingPolicy> {
        if !filter_open_circuits {
            return Cow::Borrowed(base);
        }
        let circuits = self.circuits.read().expect("circuits lock");
        let now = Instant::now();
        let any_open = base
            .targets
            .iter()
            .any(|t| t.enabled && circuits.is_open(t.route_id.as_str(), now));
        if !any_open {
            return Cow::Borrowed(base);
        }
        let has_healthy_enabled = base
            .targets
            .iter()
            .any(|t| t.enabled && t.weight > 0 && !circuits.is_open(t.route_id.as_str(), now));
        if !has_healthy_enabled {
            // Fail-open when every enabled route has tripped so recovery probing remains possible.
            return Cow::Borrowed(base);
        }
        let mut filtered = base.clone();
        for target in &mut filtered.targets {
            if circuits.is_open(target.route_id.as_str(), now) {
                target.enabled = false;
            }
        }
        Cow::Owned(filtered)
    }

    pub(super) fn record_circuit_attempts(&self, attempts: &[RouteAttemptTelemetry]) {
        if attempts.is_empty() {
            return;
        }
        let now = Instant::now();
        let mut circuits = self.circuits.write().expect("circuits lock");
        for attempt in attempts {
            if attempt.succeeded {
                circuits.record_success(&attempt.route_id, attempt.latency_us);
            } else if attempt.retryable_failure {
                circuits.record_transient_failure(&attempt.route_id, now);
            }
        }
    }

    /// Atomically updates an existing route's weight, availability, context cap, or cost rates,
    /// advancing [`PolicyVersion`] monotonically and persisting the change to `policy.history.jsonl`.
    pub fn update_route(
        &self,
        route_id: &str,
        patch: RoutePatch,
    ) -> Result<PolicyHistoryRecord, PipelineError> {
        let tx = self.policy_tx_lock.lock().expect("policy tx lock");
        if !self.policy_synced.load(Ordering::Acquire) {
            return Err(PipelineError::Internal(
                "routing policy is out of sync with durable policy history; recover leadership before mutating"
                    .into(),
            ));
        }
        let mut candidate = self.policy.read().expect("policy lock").clone();
        let current_version = candidate.version.get();
        if let Some(expected) = patch.expected_policy_version
            && expected != current_version
        {
            return Err(PipelineError::PolicyVersionConflict {
                expected,
                current: current_version,
                stage: PolicyConflictStage::Preflight,
                episodes_committed: 0,
            });
        }
        let Some(target) = candidate
            .targets
            .iter_mut()
            .find(|t| t.route_id.as_str() == route_id)
        else {
            return Err(PipelineError::NotFound(format!(
                "route `{route_id}` not found in active routing policy"
            )));
        };
        if let Some(weight) = patch.weight {
            target.weight = weight;
        }
        if let Some(enabled) = patch.enabled {
            target.enabled = enabled;
        }
        if let Some(max_ctx) = patch.max_context_tokens {
            if max_ctx == 0 {
                return Err(PipelineError::InvalidInput(
                    "max_context_tokens must be >= 1".into(),
                ));
            }
            target.max_context_tokens = max_ctx;
        }
        if let Some(cost_in) = patch.cost_in_micro_usd_per_1k {
            target.cost_in_micro_usd_per_1k = cost_in;
        }
        if let Some(cost_out) = patch.cost_out_micro_usd_per_1k {
            target.cost_out_micro_usd_per_1k = cost_out;
        }
        if !candidate.targets.iter().any(|t| t.enabled && t.weight > 0) {
            return Err(PipelineError::InvalidInput(
                "routing policy must retain at least one enabled route with weight > 0".into(),
            ));
        }
        let from_version = current_version;
        let to_version = from_version.checked_add(1).ok_or_else(|| {
            PipelineError::InvalidInput("routing policy version exhausted (u64::MAX)".into())
        })?;
        candidate.version = PolicyVersion(to_version);
        let reason = patch
            .reason
            .filter(|r| !r.trim().is_empty())
            .unwrap_or_else(|| format!("route_patch:{route_id}"));
        let rec = self.publish_policy_version_locked(&tx, from_version, candidate, reason)?;
        let _ = self.telemetry_tx.send(PipelineEvent::PolicyPromoted {
            from_version,
            to_version,
            overall_pass_rate_bps: 10_000,
        });
        Ok(rec)
    }

    /// Async wrapper for [`Self::update_route`] that runs the complete blocking policy
    /// transaction off Tokio worker threads.
    pub async fn update_route_async(
        &self,
        route_id: String,
        patch: RoutePatch,
    ) -> Result<PolicyHistoryRecord, PipelineError> {
        let pipe = self.clone();
        tokio::task::spawn_blocking(move || pipe.update_route(&route_id, patch))
            .await
            .map_err(|_| PipelineError::Internal("route update blocking task failed".into()))?
    }

    /// Dynamically registers a new [`RouteTarget`] bound to an already-registered provider,
    /// advancing [`PolicyVersion`] monotonically and persisting to `policy.history.jsonl`.
    pub fn add_route(
        &self,
        target: RouteTarget,
        reason: Option<String>,
    ) -> Result<PolicyHistoryRecord, PipelineError> {
        self.add_route_checked(target, reason, None)
    }

    /// Adds a new route target to the active routing policy, enforcing an optional
    /// optimistic concurrency check against `expected_policy_version` under the policy write lock.
    pub fn add_route_checked(
        &self,
        target: RouteTarget,
        reason: Option<String>,
        expected_policy_version: Option<u64>,
    ) -> Result<PolicyHistoryRecord, PipelineError> {
        if self.providers.get(target.provider.as_str()).is_none() {
            return Err(PipelineError::InvalidInput(format!(
                "provider `{}` is not registered",
                target.provider
            )));
        }
        if target.max_context_tokens == 0 {
            return Err(PipelineError::InvalidInput(
                "max_context_tokens must be >= 1".into(),
            ));
        }
        let tx = self.policy_tx_lock.lock().expect("policy tx lock");
        if !self.policy_synced.load(Ordering::Acquire) {
            return Err(PipelineError::Internal(
                "routing policy is out of sync with durable policy history; recover leadership before mutating"
                    .into(),
            ));
        }
        let mut candidate = self.policy.read().expect("policy lock").clone();
        let current_version = candidate.version.get();
        if let Some(expected) = expected_policy_version
            && expected != current_version
        {
            return Err(PipelineError::PolicyVersionConflict {
                expected,
                current: current_version,
                stage: PolicyConflictStage::Preflight,
                episodes_committed: 0,
            });
        }
        if candidate
            .targets
            .iter()
            .any(|t| t.route_id == target.route_id)
        {
            return Err(PipelineError::InvalidInput(format!(
                "route `{}` already exists in active routing policy",
                target.route_id
            )));
        }
        let added_id = target.route_id.as_str().to_owned();
        candidate.targets.push(target);
        let from_version = current_version;
        let to_version = from_version.checked_add(1).ok_or_else(|| {
            PipelineError::InvalidInput("routing policy version exhausted (u64::MAX)".into())
        })?;
        candidate.version = PolicyVersion(to_version);
        let audit_reason = reason
            .filter(|r| !r.trim().is_empty())
            .unwrap_or_else(|| format!("route_add:{added_id}"));
        let rec = self.publish_policy_version_locked(&tx, from_version, candidate, audit_reason)?;
        let _ = self.telemetry_tx.send(PipelineEvent::PolicyPromoted {
            from_version,
            to_version,
            overall_pass_rate_bps: 10_000,
        });
        Ok(rec)
    }

    /// Async wrapper for [`Self::add_route_checked`] that runs the complete blocking policy
    /// transaction off Tokio worker threads.
    pub async fn add_route_checked_async(
        &self,
        target: RouteTarget,
        reason: Option<String>,
        expected_policy_version: Option<u64>,
    ) -> Result<PolicyHistoryRecord, PipelineError> {
        let pipe = self.clone();
        tokio::task::spawn_blocking(move || {
            pipe.add_route_checked(target, reason, expected_policy_version)
        })
        .await
        .map_err(|_| PipelineError::Internal("route addition blocking task failed".into()))?
    }

    /// Runs a bounded concurrent multi-sample RLVR rollout cohort (`samples` in `1..=16`),
    /// verifies every sample against registered + inline verifiers, ranks the winning episode,
    /// computes exact `ExactSum64` GRPO/RLOO advantages, and optionally promotes the routing policy.
    pub async fn run_rollouts(
        &self,
        req: RolloutCohortRequest,
    ) -> Result<RolloutCohortReport, PipelineError> {
        if req.messages.is_empty() {
            return Err(PipelineError::InvalidInput(
                "messages must contain at least one message".into(),
            ));
        }
        if req.samples == 0 || req.samples > 16 {
            return Err(PipelineError::InvalidInput(
                "samples must be in 1..=16".into(),
            ));
        }
        if req.max_output_tokens == 0 {
            return Err(PipelineError::InvalidInput(
                "max_output_tokens must be >= 1".into(),
            ));
        }
        let guarded_policy = Arc::new(self.routing_policy_snapshot());
        if let Some(expected) = req.expected_policy_version {
            let current = guarded_policy.version.get();
            if current != expected {
                return Err(PipelineError::PolicyVersionConflict {
                    expected,
                    current,
                    stage: PolicyConflictStage::Preflight,
                    episodes_committed: 0,
                });
            }
        }
        let compiled_inline = Arc::new(compile_inline_verifiers(&req.inline_verifiers)?);
        let mut resolved_routes = Vec::with_capacity(req.routes.len());
        for hint in &req.routes {
            resolved_routes.push(Self::normalize_route_hint(hint)?);
        }
        let session = req.session.unwrap_or_else(|| self.allocate_session_id());
        let task_group = match req.task_group {
            Some(tg) => tg,
            None => ValidatedName::new(format!("rollout-{}", session.get()))
                .map_err(|e| PipelineError::InvalidInput(e.to_string()))?,
        };
        let default_opts = CompletionOptions::default();
        let input_spoor = self.classify_turn_inputs(
            req.spoor_floor,
            &req.messages,
            Some(&task_group),
            &default_opts,
        )?;
        let mut cohort_trail = input_spoor.trail;
        let mut cohort_rises = input_spoor.rises;
        let effective_policy = if resolved_routes.is_empty() {
            match self.spoor_preflight_policy_on(
                Some(guarded_policy.as_ref()),
                cohort_trail.current(),
                None,
                input_spoor.require_local_for_confidential,
            ) {
                SpoorPolicyPreflight::Unrestricted => Arc::clone(&guarded_policy),
                SpoorPolicyPreflight::Filtered(filtered) => Arc::new(filtered),
                SpoorPolicyPreflight::DeniedBySpoor => {
                    return Err(self.spoor_denied_and_record(
                        "rollouts",
                        Some(session.get()),
                        cohort_trail.current(),
                        None,
                    ));
                }
            }
        } else {
            let mut filtered_snapshot: Option<Arc<RoutingPolicy>> = None;
            let active_hint_count = (req.samples as usize).min(resolved_routes.len());
            for hint in resolved_routes.iter().take(active_hint_count) {
                match self.spoor_preflight_policy_on(
                    Some(guarded_policy.as_ref()),
                    cohort_trail.current(),
                    hint.as_ref(),
                    input_spoor.require_local_for_confidential,
                ) {
                    SpoorPolicyPreflight::Unrestricted => {}
                    SpoorPolicyPreflight::Filtered(filtered) => {
                        if filtered_snapshot.is_none() {
                            filtered_snapshot = Some(Arc::new(filtered));
                        }
                    }
                    SpoorPolicyPreflight::DeniedBySpoor => {
                        return Err(self.spoor_denied_and_record(
                            "rollouts",
                            Some(session.get()),
                            cohort_trail.current(),
                            hint.as_ref(),
                        ));
                    }
                }
            }
            filtered_snapshot.unwrap_or_else(|| Arc::clone(&guarded_policy))
        };
        let initial_cohort_spoor = (cohort_trail.current(), cohort_rises);
        let prompt_bound = RoutingPolicy::byte_level_token_upper_bound(&req.messages, 16, 16);
        let concurrency = req.concurrency.clamp(1, 8).min(req.samples as usize);
        let semaphore = Arc::new(Semaphore::new(concurrency));
        let selected_verifiers = Arc::new(req.selected_verifiers);
        let stop_flag = Arc::new(AtomicBool::new(false));
        let started_count = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let any_dispatched_failed = Arc::new(AtomicBool::new(false));

        // Preallocate all bounded rollout request leases before spawning any worker so an
        // allocator overflow fails cleanly before any billable provider call starts.
        let mut request_leases = Vec::with_capacity(req.samples as usize);
        for _ in 0..req.samples {
            request_leases.push(self.allocate_single_lease(session)?);
        }
        let mut lease_iter = request_leases.into_iter();

        type RolloutWorkerErr = (SessionId, RequestId, TurnDispatchProgress, PipelineError);
        type RolloutWorkerOk = (
            u32,
            EpisodeRecord,
            Option<crate::episode_frame::EpisodeSpoorProvenance>,
            wolves::Spoor,
            wolves::Spoor,
        );
        let panicked_workers: PanickedWorkerLog = Arc::new(std::sync::Mutex::new(Vec::new()));
        let mut join_set: JoinSet<Result<Option<RolloutWorkerOk>, RolloutWorkerErr>> =
            JoinSet::new();
        for idx in 0..req.samples {
            let route_hint = if resolved_routes.is_empty() {
                None
            } else {
                resolved_routes[(idx as usize) % resolved_routes.len()].clone()
            };
            let request_lease = lease_iter.next().expect("preallocated rollout lease");
            let request_id = request_lease.id();
            let chat_req = ChatRequest {
                session,
                request_id,
                route_hint,
                messages: req.messages.clone(),
                max_output_tokens: req.max_output_tokens,
                max_cost_micro_usd: req.max_cost_micro_usd,
                routing_seed: req.base_seed.wrapping_add(u64::from(idx)),
                task_group: Some(task_group.clone()),
                prompt_tokens_upper_bound: prompt_bound,
            };
            let pipe = self.clone();
            let sem = Arc::clone(&semaphore);
            let verifiers = Arc::clone(&selected_verifiers);
            let inline = Arc::clone(&compiled_inline);
            let snapshot_policy = Arc::clone(&effective_policy);
            let stop = Arc::clone(&stop_flag);
            let started = Arc::clone(&started_count);
            let dispatched_failed = Arc::clone(&any_dispatched_failed);
            let panic_log = Arc::clone(&panicked_workers);
            join_set.spawn(async move {
                let req_lease = request_lease;
                let _permit = sem.acquire_owned().await.map_err(|_| {
                    (
                        session,
                        request_id,
                        TurnDispatchProgress::PreDispatch,
                        PipelineError::Internal("rollout semaphore closed".into()),
                    )
                })?;
                if stop.load(Ordering::Acquire) {
                    return Ok(None);
                }
                // Declared AFTER `_permit` so on any error or panic `stop_guard` sets
                // `stop = true` BEFORE `_permit` drops and wakes queued workers.
                let mut stop_guard = BatchStopGuard::new(Arc::clone(&stop));
                started.fetch_add(1, Ordering::AcqRel);
                let rollout_opts = CompletionOptions::default();
                let worker_progress =
                    Arc::new(std::sync::Mutex::new(TurnDispatchProgress::PreDispatch));
                let mut panic_guard = WorkerPanicGuard::new(
                    session,
                    request_id,
                    Arc::clone(&worker_progress),
                    panic_log,
                    Arc::clone(&dispatched_failed),
                );
                let res = pipe
                    .execute_message_with_lease_tracked(
                        chat_req,
                        &verifiers,
                        &inline,
                        &rollout_opts,
                        None,
                        None,
                        None,
                        None,
                        Some(snapshot_policy.as_ref()),
                        None,
                        Some(worker_progress.as_ref()),
                        None,
                        Some(&req_lease),
                        Some(initial_cohort_spoor),
                    )
                    .await;
                panic_guard.disarm();
                let (outcome, _) = match res {
                    Ok(ok) => ok,
                    Err(err) => {
                        let captured = worker_progress
                            .lock()
                            .map(|g| *g)
                            .unwrap_or(TurnDispatchProgress::DispatchedIndeterminate);
                        if !matches!(captured, TurnDispatchProgress::PreDispatch) {
                            dispatched_failed.store(true, Ordering::Release);
                        }
                        return Err((session, request_id, captured, err));
                    }
                };
                let (assistant_spoor, verifier_spoor) =
                    pipe.outcome_completion_and_verifier_spoor(&outcome);
                stop_guard.disarm();
                Ok(Some((
                    idx,
                    outcome.episode,
                    outcome.committed_spoor,
                    assistant_spoor,
                    verifier_spoor,
                )))
            });
        }

        let mut indexed = Vec::with_capacity(req.samples as usize);
        let mut first_err: Option<PipelineError> = None;
        let mut any_billing_uncertain = false;
        let mut billed_attempts = Vec::new();
        let mut unsettled_attempts = Vec::new();
        let mut additional_billing_failures_omitted = 0usize;
        while let Some(joined) = join_set.join_next().await {
            match joined {
                Ok(Ok(Some(item))) => indexed.push(item),
                Ok(Ok(None)) => {}
                Ok(Err((w_session, w_req_id, w_progress, err))) => {
                    stop_flag.store(true, Ordering::Release);
                    if err.may_have_incurred_billing()
                        || !matches!(w_progress, TurnDispatchProgress::PreDispatch)
                    {
                        any_billing_uncertain = true;
                    }
                    PipelineError::record_worker_billing_evidence(
                        w_session,
                        w_req_id,
                        w_progress,
                        &err,
                        &mut billed_attempts,
                        &mut unsettled_attempts,
                        &mut additional_billing_failures_omitted,
                    );
                    if first_err.is_none() {
                        first_err = Some(err);
                    }
                }
                Err(e) => {
                    stop_flag.store(true, Ordering::Release);
                    any_billing_uncertain = true;
                    if first_err.is_none() {
                        first_err = Some(PipelineError::Internal(format!(
                            "rollout task panicked: {e}"
                        )));
                    }
                }
            }
        }
        for (p_session, p_req_id, p_progress) in panicked_workers
            .lock()
            .map(|mut g| std::mem::take(&mut *g))
            .unwrap_or_default()
        {
            let panic_err = PipelineError::Internal("rollout task panicked".into());
            PipelineError::record_worker_billing_evidence(
                p_session,
                p_req_id,
                p_progress,
                &panic_err,
                &mut billed_attempts,
                &mut unsettled_attempts,
                &mut additional_billing_failures_omitted,
            );
        }
        if let Some(err) = first_err {
            let committed = indexed.len();
            let sibling_started = started_count.load(Ordering::Acquire) > 1;
            let provider_dispatched = any_dispatched_failed.load(Ordering::Acquire);
            let total_receipts = billed_attempts.len()
                + unsettled_attempts.len()
                + additional_billing_failures_omitted;
            let single_terminal_billing = err.is_single_attempt_terminal_billing_error()
                && committed == 0
                && !sibling_started
                && total_receipts <= 1;
            if !single_terminal_billing
                && (committed > 0
                    || provider_dispatched
                    || !billed_attempts.is_empty()
                    || !unsettled_attempts.is_empty()
                    || (sibling_started && any_billing_uncertain))
            {
                return Err(PipelineError::BatchPartialFailure {
                    episodes_committed: committed,
                    sibling_dispatches_started: sibling_started,
                    billed_attempts,
                    unsettled_attempts,
                    additional_billing_failures_omitted,
                    cause: Box::new(err),
                });
            }
            return Err(err);
        }
        indexed.sort_by_key(|(idx, _, _, _, _)| *idx);
        let mut episodes = Vec::with_capacity(indexed.len());
        let mut episode_spoor = Vec::with_capacity(indexed.len());
        {
            let mut raiser = cohort_trail.raiser();
            for (_, ep, committed_spoor, assistant_spoor, verifier_spoor) in indexed {
                record_spoor_rise(&mut raiser, assistant_spoor, &mut cohort_rises);
                record_spoor_rise(&mut raiser, verifier_spoor, &mut cohort_rises);
                episodes.push(ep);
                episode_spoor.push(committed_spoor);
            }
        }
        let best_idx = episodes
            .iter()
            .enumerate()
            .max_by_key(|(_, ep)| {
                (
                    ep.all_verifiers_passed(),
                    ep.mean_score_bps(),
                    Reverse(ep.cost_micro_usd),
                    Reverse(ep.episode_id.get()),
                )
            })
            .map(|(i, _)| i)
            .ok_or_else(|| {
                PipelineError::Internal("rollout cohort produced zero episodes".into())
            })?;
        let best_episode = episodes[best_idx].clone();
        let best_episode_spoor = episode_spoor[best_idx].clone();

        let group_advantages = evaluate_episode_groups(&episodes)?
            .into_iter()
            .find(|g| g.task_group == task_group);
        let optimizer_evaluation = if req.auto_promote {
            let eval = self
                .evaluate_optimizer_checked_async(true, req.expected_policy_version)
                .await
                .map_err(|err| match err {
                    PipelineError::PolicyVersionConflict {
                        expected, current, ..
                    } => PipelineError::PolicyVersionConflict {
                        expected,
                        current,
                        stage: PolicyConflictStage::PostExecutionPromotion,
                        episodes_committed: episodes.len(),
                    },
                    other => PipelineError::batch_partial_from_cause(episodes.len(), false, other),
                })?;
            Some(eval)
        } else {
            // Non-promoting rollouts already validated `expected_policy_version` at admission and
            // executed deterministically against `guarded_policy`; return the completed report.
            None
        };

        Ok(RolloutCohortReport {
            task_group: task_group.as_str().to_owned(),
            session,
            best_episode,
            best_episode_spoor,
            episodes,
            episode_spoor,
            group_advantages,
            optimizer_evaluation,
            spoor_trail: crate::tools::AgentSpoorSnapshot::from_spoor(cohort_trail.current()),
            spoor_rises: cohort_rises,
        })
    }

    fn publish_policy_version_locked(
        &self,
        _tx_guard: &std::sync::MutexGuard<'_, ()>,
        expected_prev_version: u64,
        candidate: RoutingPolicy,
        reason: impl Into<String>,
    ) -> Result<PolicyHistoryRecord, PipelineError> {
        if !self.policy_synced.load(Ordering::Acquire) {
            return Err(PipelineError::Internal(
                "routing policy is out of sync with durable policy history; recover leadership before mutating"
                    .into(),
            ));
        }
        let expected_next = expected_prev_version.checked_add(1).ok_or_else(|| {
            PipelineError::InvalidInput("routing policy version exhausted (u64::MAX)".into())
        })?;
        if candidate.version.get() != expected_next {
            return Err(PipelineError::PolicyVersionConflict {
                expected: expected_prev_version,
                current: self.policy.read().expect("policy lock").version.get(),
                stage: PolicyConflictStage::Preflight,
                episodes_committed: 0,
            });
        }
        let committed_offset = self.total_episodes.load(Ordering::Relaxed);
        let reason = reason.into();
        let (prev_version, prev_sha) = {
            let p_guard = self.policy.read().expect("policy lock");
            let current_ver = p_guard.version.get();
            if current_ver != expected_prev_version {
                return Err(PipelineError::PolicyVersionConflict {
                    expected: expected_prev_version,
                    current: current_ver,
                    stage: PolicyConflictStage::Preflight,
                    episodes_committed: 0,
                });
            }
            let history = self.policy_history.read().expect("policy history lock");
            let hist_ver = history.last().map_or(0, |r| r.version);
            if hist_ver != expected_prev_version {
                return Err(PipelineError::PolicyVersionConflict {
                    expected: expected_prev_version,
                    current: hist_ver,
                    stage: PolicyConflictStage::Preflight,
                    episodes_committed: 0,
                });
            }
            (
                hist_ver,
                history
                    .last()
                    .map_or(POLICY_HISTORY_GENESIS_SHA256, |r| r.entry_sha256.as_str())
                    .to_owned(),
            )
        };
        let rec = build_policy_history_record(&candidate, committed_offset, reason, &prev_sha);
        if let Some(ref wal) = self.file_wal {
            let expected_epoch = Epoch(self.leader_epoch.load(Ordering::Acquire));
            if expected_epoch.get() == 0 {
                return Err(PipelineError::Storage(StorageError::StaleEpoch {
                    presented: expected_epoch,
                    durable: loup::PartitionStorage::durable_epoch(wal),
                }));
            }
            let next_history = match wal.with_fenced_dir(
                expected_epoch,
                |dir| -> Result<Vec<PolicyHistoryRecord>, PipelineError> {
                    let mut durable = load_policy_history(dir).map_err(PipelineError::Internal)?;
                    match durable.last() {
                        Some(durable_head) => {
                            if durable_head.version != prev_version
                                || durable_head.entry_sha256 != prev_sha
                            {
                                return Err(PipelineError::PolicyVersionConflict {
                                    expected: prev_version,
                                    current: durable_head.version,
                                    stage: PolicyConflictStage::Preflight,
                                    episodes_committed: 0,
                                });
                            }
                        }
                        None if prev_version > 0 => {
                            return Err(PipelineError::Internal(format!(
                                "durable policy.history.jsonl is missing or empty (expected predecessor v{prev_version})"
                            )));
                        }
                        None => {}
                    }
                    durable.push(rec.clone());
                    if let Err(err) = persist_policy_history(dir, &durable) {
                        if matches!(err, PolicyHistoryPersistError::PostRenameDirSync(_)) {
                            // Rename already replaced `policy.history.jsonl` on disk, so durable
                            // state is indeterminate until leadership recovery reconciles it.
                            self.policy_synced.store(false, Ordering::Release);
                        }
                        return Err(PipelineError::Internal(err.into_message()));
                    }
                    Ok(durable)
                },
            ) {
                Ok(res) => res?,
                Err(err) => {
                    if matches!(err, StorageError::StaleEpoch { .. }) {
                        // Another handle fenced the shared WAL; immediately invalidate local
                        // dispatch authority so subsequent requests cannot dispatch stale work.
                        self.policy_synced.store(false, Ordering::Release);
                    }
                    return Err(PipelineError::Storage(err));
                }
            };
            let mut policy_guard = self.policy.write().expect("policy lock");
            let mut history_guard = self.policy_history.write().expect("policy history lock");
            *policy_guard = candidate;
            *history_guard = next_history;
        } else {
            let mut policy_guard = self.policy.write().expect("policy lock");
            let mut history_guard = self.policy_history.write().expect("policy history lock");
            *policy_guard = candidate;
            history_guard.push(rec.clone());
        }
        Ok(rec)
    }
}
