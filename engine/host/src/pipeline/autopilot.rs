//! Closed-loop autopilot execution, billing reconciliation, and lease-guarded resume lifecycle.

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, RwLock};

use loopem::{
    AutopilotCommand, AutopilotError, AutopilotState, DispatchFailure,
    ProvisionalAutopilotReservation, SessionRequestAllocator, SpendBasis, TurnRouteError,
};
use loup::{
    LeaseCompletion, LeaseToken, Offset, PartitionError, RequestId, SessionId, StorageCommand,
    StorageError, ValidatedName,
};
use tokio::sync::OwnedSemaphorePermit;
use wolves::{DataClassification, Integrity, SourceSet, Spoor, Trail};

use super::campaign::{CampaignAsk, CampaignStatus, HostKernel, halted_status};
use super::core::{
    LeaseReleaseGuard, PendingLeaseDropGuard, SpoorPolicyPreflight, TurnDispatchProgress,
    record_spoor_rise, revoke_lease_storage_first,
};
use super::{
    AutopilotReconcileReport, AutopilotReconcileWithResumeReport, AutopilotRunReport,
    AutopilotRunRequest, PendingBillingSession, PendingBillingSessionView, PipelineError,
    PipelineEvent, ReconcileBilledAttempt, ServicePipeline,
};
use crate::helena::NotificationEventKind;
use crate::provider::{CompletionOptions, ProviderError, ToolCall};
use crate::tools::{
    AgentSpoorSnapshot, label_json_value_for_spoor, label_text_for_spoor,
    sanitize_json_value_for_tool_output, spoor_from_security_report,
};
use crate::wolfgang::WolfgangInspector;

const FAIL_CLOSED_SPOOR: Spoor = Spoor::new(
    DataClassification::Restricted,
    Integrity::Untrusted,
    SourceSet::EMPTY,
);

/// Structurally sanitizes a synthetic `{"tool_calls": ...}` envelope before it enters `loopem`
/// retry history, reconciling `raw_arguments` against decoded `arguments`, omitting
/// `raw_arguments` so JSON escape sequences cannot smuggle unmasked PII/secrets, and failing
/// closed with `(Restricted, Untrusted)` whenever representations disagree or sanitization fails.
fn sanitize_synthetic_tool_envelope_for_retry(
    tool_calls: &[ToolCall],
    wolfgang: Option<&WolfgangInspector>,
    spoor_inspector: &WolfgangInspector,
) -> (String, Spoor) {
    let mut sanitized_calls = Vec::with_capacity(tool_calls.len());
    let mask_sensitive = wolfgang.is_some_and(|w| w.config().mask_sensitive);

    for call in tool_calls {
        if !call.raw_arguments.trim().is_empty() {
            match serde_json::from_str::<serde_json::Value>(&call.raw_arguments) {
                Ok(parsed_raw)
                    if parsed_raw == call.arguments
                        && call.raw_arguments.len() <= spoor_inspector.config().max_scan_bytes => {}
                _ => {
                    return ("[redacted-tool-envelope]".to_owned(), FAIL_CLOSED_SPOOR);
                }
            }
        }
        let mut id = call.id.clone();
        let mut name = call.name.clone();
        let args = if mask_sensitive {
            let inspector = wolfgang.expect("mask_sensitive implies wolfgang inspector");
            inspector.mask_ingress_text(&mut id);
            inspector.mask_ingress_text(&mut name);
            match sanitize_json_value_for_tool_output(call.arguments.clone(), inspector) {
                Ok((clean, _)) => clean,
                Err(()) => {
                    return ("[redacted-tool-envelope]".to_owned(), FAIL_CLOSED_SPOOR);
                }
            }
        } else {
            call.arguments.clone()
        };
        sanitized_calls.push(serde_json::json!({
            "id": id,
            "name": name,
            "arguments": args,
        }));
    }

    match serde_json::to_string(&serde_json::json!({ "tool_calls": sanitized_calls })) {
        Ok(rendered) => (rendered, Spoor::PRISTINE),
        Err(_) => ("[redacted-tool-envelope]".to_owned(), FAIL_CLOSED_SPOOR),
    }
}

/// Billing certainty captured when a post-dispatch security guard aborts after an upstream call.
/// Formats a durable, globally unique, non-repeating billing-reconciliation attempt identifier
/// bound to `(incarnation_id, partition, lease.epoch, lease.generation, session, request_id)` so
/// delayed receipts from earlier WAL epochs, earlier lease generations, or other in-memory gateway
/// incarnations can never settle a fresh attempt.
pub(crate) fn format_reconcile_attempt_id(
    incarnation_id: u128,
    partition: loup::PartitionId,
    lease: LeaseToken,
    session: SessionId,
    request_id: RequestId,
) -> String {
    format!(
        "i{incarnation_id:032x}-p{}-e{}-g{}-s{}-r{}",
        partition.get(),
        lease.epoch.get(),
        lease.generation.0,
        session.get(),
        request_id.get()
    )
}

fn populate_pending_attempt_ids(
    attempt_ids: &mut BTreeMap<RequestId, String>,
    incarnation_id: u128,
    partition: loup::PartitionId,
    lease: LeaseToken,
    session: SessionId,
    pending_ids: &[RequestId],
) -> BTreeMap<u64, String> {
    attempt_ids.retain(|req_id, _| pending_ids.contains(req_id));
    for &req_id in pending_ids {
        attempt_ids.entry(req_id).or_insert_with(|| {
            format_reconcile_attempt_id(incarnation_id, partition, lease, session, req_id)
        });
    }
    attempt_ids
        .iter()
        .map(|(req_id, aid)| (req_id.get(), aid.clone()))
        .collect()
}

impl ServicePipeline {
    async fn acquire_autopilot_lease(
        &self,
        session: SessionId,
        max_turns: u32,
    ) -> Result<(LeaseToken, Offset), PipelineError> {
        let mut core = self.partition_lock.lock().await;
        let run_start_offset = core.committed_offset();
        let start_tick = self.next_tick();
        let lease_ticks = u64::from(max_turns).saturating_mul(4).max(8);
        let (lease, cmd) = core.begin_acquire_lease(session, start_tick, lease_ticks)?;
        let StorageCommand::InstallLease {
            command_id,
            expected_epoch,
            lease: cmd_lease,
            now_tick,
        } = cmd
        else {
            unreachable!("begin_acquire_lease always emits InstallLease");
        };
        let pending_lease = PendingLeaseDropGuard {
            core: Some(&mut core),
            command_id,
        };
        let install_res = self
            .storage
            .install_lease(expected_epoch, cmd_lease, now_tick)
            .await;
        let core_ref = pending_lease.disarm();
        let confirmed = match install_res {
            Ok(()) => match core_ref.complete_lease_acquire(LeaseCompletion::Installed {
                command_id,
                lease: cmd_lease,
            })? {
                Some(confirmed) => {
                    debug_assert_eq!(confirmed, lease);
                    confirmed
                }
                None => {
                    return Err(PipelineError::Internal(
                        "lease install settled without token".into(),
                    ));
                }
            },
            Err(StorageError::StaleEpoch { durable, .. }) => {
                let _ = core_ref.complete_lease_acquire(LeaseCompletion::Fenced {
                    command_id,
                    observed_epoch: durable,
                });
                return Err(PipelineError::Storage(StorageError::StaleEpoch {
                    presented: expected_epoch,
                    durable,
                }));
            }
            Err(StorageError::IoFailure) => {
                let _ =
                    core_ref.complete_lease_acquire(LeaseCompletion::Indeterminate { command_id });
                return Err(PipelineError::Storage(StorageError::IoFailure));
            }
            Err(err) => {
                let _ = core_ref.complete_lease_acquire(LeaseCompletion::Failed { command_id });
                return Err(PipelineError::Storage(err));
            }
        };
        Ok((confirmed, run_start_offset))
    }

    /// Drives a `loopem` closed-loop autopilot session end-to-end under a monotonic-tick lease.
    ///
    /// Governed by the session's campaign if [`Self::open_campaign`] opened one.
    pub async fn run_autopilot(
        &self,
        req: AutopilotRunRequest,
    ) -> Result<AutopilotRunReport, PipelineError> {
        self.run_auto_under(req, CampaignAsk::IfOpen)
            .await
            .map(|(report, _)| report)
    }

    pub(crate) async fn run_auto_under(
        &self,
        req: AutopilotRunRequest,
        ask: CampaignAsk,
    ) -> Result<(AutopilotRunReport, Option<CampaignStatus>), PipelineError> {
        self.campaigns.admit(req.session, ask)?;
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
        // Validate explicit route_hint against the live policy BEFORE acquiring any lease or
        // reserving request IDs so repeated invalid hints never grow allocator state or exhaust
        // request IDs.
        if let Some(ref hint) = req.route_hint {
            let policy = self.routing_policy_snapshot();
            let exists = policy
                .targets
                .iter()
                .any(|t| t.route_id == *hint || t.model == *hint);
            if !exists {
                let safe_hint = crate::wolfgang::mask_baseline_secrets(hint.as_str());
                return Err(PipelineError::InvalidInput(format!(
                    "unknown route_hint `{safe_hint}` not found in active routing policy"
                )));
            }
        }
        let spoor_inspector = self.build_spoor_inspector()?;
        let mut spoor_trail = Trail::new(req.spoor_floor.unwrap_or(Spoor::PRISTINE));
        let mut spoor_rises: u32 = 0;
        // Raise the monotonic `wolves::spoor` trail from raw, pre-masking ingress inputs before
        // Wolfgang sanitization runs so redacting a secret in audit mode never downgrades the
        // session's confidentiality label.
        {
            let mut raiser = spoor_trail.raiser();
            if let Some(ref tg) = req.task_group {
                record_spoor_rise(
                    &mut raiser,
                    label_text_for_spoor(tg.as_str(), &spoor_inspector),
                    &mut spoor_rises,
                );
            }
            for vid in &req.selected_verifiers {
                record_spoor_rise(
                    &mut raiser,
                    label_text_for_spoor(vid.as_str(), &spoor_inspector),
                    &mut spoor_rises,
                );
            }
            record_spoor_rise(
                &mut raiser,
                label_text_for_spoor(&req.goal, &spoor_inspector),
                &mut spoor_rises,
            );
        }
        // Inspect and sanitize the initial goal (and validate task_group and selected verifier
        // identifiers) BEFORE constructing AutopilotKernel so:
        // (1) ingress-blocked goals or sensitive-looking metadata identifiers fail fast without
        //     reserving leases/IDs or leaking into outbound ChatRequest metadata, and
        // (2) permitted Wolfgang redactions (audit/masking presets) happen before `loopem`
        //     fingerprints the turn request, keeping `bind_turn_reservation` consistent.
        let sanitized_goal = if let Some(inspector) = &self.wolfgang {
            if let Some(ref tg) = req.task_group {
                let (masked_tg, tg_report) = inspector.inspect_text(tg.as_str());
                if tg_report.blocked {
                    self.record_wolfgang_ingress_block(
                        req.session,
                        None,
                        "wolfgang:autopilot_task_group",
                        &tg_report,
                    );
                    return Err(PipelineError::SecurityBlocked(tg_report));
                }
                if masked_tg != tg.as_str() {
                    return Err(PipelineError::InvalidInput(
                        "task_group contains sensitive content requiring redaction".into(),
                    ));
                }
            }
            for vid in &req.selected_verifiers {
                let (masked_vid, vid_report) = inspector.inspect_text(vid.as_str());
                if vid_report.blocked {
                    self.record_wolfgang_ingress_block(
                        req.session,
                        None,
                        "wolfgang:autopilot_verifier_id",
                        &vid_report,
                    );
                    return Err(PipelineError::SecurityBlocked(vid_report));
                }
                if masked_vid != vid.as_str() {
                    return Err(PipelineError::InvalidInput(
                        "selected verifier identifier contains sensitive content requiring redaction"
                            .into(),
                    ));
                }
            }
            let (masked, report) = inspector.inspect_text(&req.goal);
            if report.blocked {
                self.record_wolfgang_ingress_block(
                    req.session,
                    None,
                    "wolfgang:autopilot_ingress",
                    &report,
                );
                return Err(PipelineError::SecurityBlocked(report));
            }
            masked
        } else {
            req.goal
        };

        // Atomically acquire an admission permit BEFORE the first `.await`; this permit
        // stays owned across active, pending-billing, and resuming states and is released
        // only when the session reservation is completely freed.
        let limit = self.max_pending_billing_sessions();
        let capacity_permit = Arc::clone(&self.billing_capacity_sem)
            .try_acquire_owned()
            .map_err(|_| PipelineError::PendingBillingCapacityReached {
                active: limit,
                limit,
            })?;

        let (lease, lease_guard, reservation, run_start_offset) = {
            let mut core = self.partition_lock.lock().await;
            // Reject retired sessions BEFORE reserving in `request_allocator` so repeated
            // rejected autopilot requests against retired sessions never grow allocator state.
            if let Some(max_retired_session) = core.retired_session_floor()
                && req.session.get() <= max_retired_session.get()
            {
                return Err(PipelineError::Partition(
                    PartitionError::SessionBelowDedupFloor {
                        session: req.session,
                        max_retired_session,
                    },
                ));
            }
            if let Some(max_retired_session) = self
                .request_allocator
                .read()
                .expect("request allocator lock")
                .retired_unsettled_floor()
                && req.session.get() <= max_retired_session.get()
            {
                return Err(PipelineError::Partition(
                    PartitionError::SessionBelowDedupFloor {
                        session: req.session,
                        max_retired_session,
                    },
                ));
            }
            let run_start_offset = core.committed_offset();
            let provisional = {
                // Lock order: `request_allocator` -> `in_flight_requests` (matches external writer
                // admission in `execute_message_with_lease_tracked`), preventing an autopilot run
                // from reserving a session while an external writer for that session is in flight.
                // Hold the range provisionally without advancing `next_available` until durable
                // lease installation succeeds so failed/cancelled admissions never leak entries
                // or exhaust `u64::MAX`.
                let mut alloc = self
                    .request_allocator
                    .write()
                    .expect("request allocator lock");
                if alloc.has_active_reservation(req.session) {
                    return Err(PipelineError::Autopilot(
                        AutopilotError::SessionReservationActive {
                            partition: self.config.partition.partition,
                            session: req.session,
                        },
                    ));
                }
                let active_writers = self.in_flight_requests.read().expect("in-flight lock");
                if active_writers.iter().any(|(s, _)| *s == req.session) {
                    return Err(PipelineError::Autopilot(
                        AutopilotError::SessionReservationActive {
                            partition: self.config.partition.partition,
                            session: req.session,
                        },
                    ));
                }
                self.check_allocator_admission_locked(&alloc, req.session)?;
                // Consult both detailed and compacted billed-failure receipts under the
                // established lock order (`request_allocator` -> `in_flight_requests` ->
                // `billed_failure_receipts`) so autopilot never reserves an explicit failed
                // coordinate or overwrites its receipt.
                let receipts = self
                    .billed_failure_receipts
                    .read()
                    .expect("billed failure receipts lock");
                match req.first_request_id {
                    Some(first) => {
                        if req.config.max_turns == 0 {
                            return Err(PipelineError::Autopilot(AutopilotError::InvalidConfig));
                        }
                        let last = first
                            .get()
                            .checked_add(u64::from(req.config.max_turns - 1))
                            .map(RequestId)
                            .ok_or(PipelineError::Autopilot(AutopilotError::InvalidConfig))?;
                        let alloc_min = alloc.next_available(req.session)?;
                        if first < alloc_min {
                            let min_available = receipts.next_unblocked_range_start(
                                req.session,
                                alloc_min,
                                req.config.max_turns,
                            )?;
                            return Err(PipelineError::Autopilot(
                                AutopilotError::RequestIdOverlap {
                                    session: req.session,
                                    requested: first,
                                    min_available,
                                },
                            ));
                        }
                        if receipts.has_conflict_in_range(req.session, first, last) {
                            let min_available = receipts.next_unblocked_range_start(
                                req.session,
                                first,
                                req.config.max_turns,
                            )?;
                            return Err(PipelineError::Autopilot(
                                AutopilotError::RequestIdOverlap {
                                    session: req.session,
                                    requested: first,
                                    min_available,
                                },
                            ));
                        }
                        alloc.reserve_provisional_at(
                            req.session,
                            first,
                            req.config.max_turns,
                            run_start_offset,
                        )?
                    }
                    None => {
                        let base_first = alloc.next_available(req.session)?;
                        let unblocked_first = receipts.next_unblocked_range_start(
                            req.session,
                            base_first,
                            req.config.max_turns,
                        )?;
                        alloc.reserve_provisional_at(
                            req.session,
                            unblocked_first,
                            req.config.max_turns,
                            run_start_offset,
                        )?
                    }
                }
            };
            // Cancellation-safe guard releases the provisional lock without advancing
            // `next_available` if lease acquisition fails or the future is dropped mid-await.
            let mut res_guard = ProvisionalReservationReleaseGuard {
                request_allocator: Arc::clone(&self.request_allocator),
                provisional: Some(provisional),
            };
            let start_tick = self.next_tick();
            let lease_ticks = u64::from(req.config.max_turns).saturating_mul(4).max(8);
            let (lease, cmd) = core.begin_acquire_lease(req.session, start_tick, lease_ticks)?;
            let StorageCommand::InstallLease {
                command_id,
                expected_epoch,
                lease: cmd_lease,
                now_tick,
            } = cmd
            else {
                unreachable!("begin_acquire_lease always emits InstallLease");
            };
            let pending_lease = PendingLeaseDropGuard {
                core: Some(&mut core),
                command_id,
            };
            let install_res = self
                .storage
                .install_lease(expected_epoch, cmd_lease, now_tick)
                .await;
            let core_ref = pending_lease.disarm();
            let confirmed = match install_res {
                Ok(()) => match core_ref.complete_lease_acquire(LeaseCompletion::Installed {
                    command_id,
                    lease: cmd_lease,
                })? {
                    Some(confirmed) => {
                        debug_assert_eq!(confirmed, lease);
                        confirmed
                    }
                    None => {
                        return Err(PipelineError::Internal(
                            "lease install settled without token".into(),
                        ));
                    }
                },
                Err(StorageError::StaleEpoch { durable, .. }) => {
                    let _ = core_ref.complete_lease_acquire(LeaseCompletion::Fenced {
                        command_id,
                        observed_epoch: durable,
                    });
                    return Err(PipelineError::Storage(StorageError::StaleEpoch {
                        presented: expected_epoch,
                        durable,
                    }));
                }
                Err(StorageError::IoFailure) => {
                    let _ = core_ref
                        .complete_lease_acquire(LeaseCompletion::Indeterminate { command_id });
                    return Err(PipelineError::Storage(StorageError::IoFailure));
                }
                Err(err) => {
                    let _ = core_ref.complete_lease_acquire(LeaseCompletion::Failed { command_id });
                    return Err(PipelineError::Storage(err));
                }
            };
            // Arm lease cleanup immediately after installation is confirmed so any subsequent
            // failure or cancellation (including `SessionRetired` during reservation commit)
            // releases both partition core and durable storage leases promptly.
            let mut lease_guard = LeaseReleaseGuard {
                partition_lock: Arc::clone(&self.partition_lock),
                storage: Arc::clone(&self.storage),
                lease: confirmed,
                armed: true,
            };
            let provisional = res_guard
                .provisional
                .take()
                .expect("provisional reservation still owned");
            let commit_res = self
                .request_allocator
                .write()
                .expect("request allocator lock")
                .commit_provisional_reservation(provisional);
            let reservation = match commit_res {
                Ok(reservation) => reservation,
                Err((err, _)) => {
                    match revoke_lease_storage_first(&mut core, self.storage.as_ref(), confirmed)
                        .await
                    {
                        Ok(()) | Err(StorageError::StaleEpoch { .. }) => {
                            lease_guard.armed = false;
                        }
                        Err(_) => {
                            // Keep `lease_guard` armed and `core.active_lease()` intact so
                            // background cleanup / recovery reconciles the outstanding storage
                            // lease rather than silently discarding a revocation error.
                        }
                    }
                    return Err(err.into());
                }
            };
            (confirmed, lease_guard, reservation, run_start_offset)
        };
        let kernel = match HostKernel::start(
            &self.campaigns,
            ask,
            req.config,
            reservation,
            lease,
            sanitized_goal,
            req.route_hint,
            req.task_group,
        ) {
            Ok(kernel) => kernel,
            Err(refused) => {
                let (err, unused) = *refused;
                let _ = self
                    .request_allocator
                    .write()
                    .expect("request allocator lock")
                    .release_unused(unused);
                return Err(err);
            }
        };
        self.drive_autopilot_kernel(
            req.session,
            lease,
            lease_guard,
            kernel,
            req.selected_verifiers,
            Some(run_start_offset),
            capacity_permit,
            spoor_trail,
            spoor_rises,
            spoor_inspector,
        )
        .await
    }

    /// Resumes a previously reconciled autopilot session whose kernel transitioned back to
    /// [`AutopilotState::Ready`] with remaining retry turns, binding a replacement lease
    /// sized to the kernel's remaining turn allowance while preserving its admission permit.
    pub async fn resume_autopilot(
        &self,
        session: SessionId,
    ) -> Result<AutopilotRunReport, PipelineError> {
        self.resume_auto_under(session)
            .await
            .map(|(report, _)| report)
    }

    pub(crate) async fn resume_auto_under(
        &self,
        session: SessionId,
    ) -> Result<(AutopilotRunReport, Option<CampaignStatus>), PipelineError> {
        let entry = {
            let mut pending = self
                .pending_billing_kernels
                .write()
                .expect("pending billing kernels lock");
            match pending.get(&session) {
                None => {
                    return Err(PipelineError::NotFound(format!(
                        "no retained autopilot session found for session {}",
                        session.get()
                    )));
                }
                Some(e) if !matches!(e.kernel.state(), AutopilotState::Ready) => {
                    return Err(PipelineError::InvalidInput(format!(
                        "session {} is in state {:?} and cannot be resumed (reconcile pending billing first)",
                        session.get(),
                        e.kernel.state()
                    )));
                }
                Some(_) => pending.remove(&session).expect("entry present"),
            }
        };
        self.resume_claimed_autopilot(session, entry)
            .await
            .map_err(|boxed| {
                let (err, accounting) = *boxed;
                match accounting {
                    Some(acc) => wrap_standalone_autopilot_error(session, err, acc),
                    None => err,
                }
            })
    }

    async fn resume_claimed_autopilot(
        &self,
        session: SessionId,
        entry: PendingBillingSession,
    ) -> Result<
        (AutopilotRunReport, Option<CampaignStatus>),
        Box<(PipelineError, Option<FinalKernelAccounting>)>,
    > {
        let lease_turns = entry.kernel.remaining_turns().max(1);
        // Re-insert the Ready session (with its owned capacity permit) if spoor-inspector
        // construction or lease acquisition fails or is cancelled mid-await so no slot is ever
        // double-allocated or lost.
        let mut ready_guard = ReadySessionRestoreGuard {
            session,
            entry: Some(entry),
            pending_billing_kernels: Arc::clone(&self.pending_billing_kernels),
        };
        let spoor_inspector = self
            .build_spoor_inspector()
            .map_err(|err| Box::new((err, None)))?;
        let (lease, resume_start_offset) = self
            .acquire_autopilot_lease(session, lease_turns)
            .await
            .map_err(|err| Box::new((err, None)))?;
        let lease_guard = LeaseReleaseGuard {
            partition_lock: Arc::clone(&self.partition_lock),
            storage: Arc::clone(&self.storage),
            lease,
            armed: true,
        };
        let mut entry = ready_guard.entry.take().expect("ready entry owned");
        if let Err(err) = entry.kernel.update_lease(lease) {
            ready_guard.entry = Some(entry);
            return Err(Box::new((err.into(), None)));
        }
        self.drive_autopilot_kernel_tracked(
            session,
            lease,
            lease_guard,
            entry.kernel,
            entry.selected_verifiers,
            entry.attempt_ids,
            Some(resume_start_offset),
            entry.capacity_permit,
            entry.spoor_trail,
            entry.spoor_rises,
            spoor_inspector,
        )
        .await
        .map_err(|boxed| {
            let (err, accounting) = *boxed;
            Box::new((err, Some(accounting)))
        })
    }

    /// Returns a bounded snapshot of all currently retained unsettled or resumable autopilot
    /// billing sessions so operators can discover and recover disconnected runs.
    pub fn list_pending_billing_sessions(&self) -> Vec<PendingBillingSessionView> {
        let pending = self
            .pending_billing_kernels
            .read()
            .expect("pending billing kernels lock");
        pending
            .iter()
            .map(|(session, entry)| {
                let (state, status) = match entry.kernel.state() {
                    AutopilotState::Ready => ("ready", "ready".to_owned()),
                    AutopilotState::Completed { final_episode } => {
                        ("completed", format!("completed:{final_episode}"))
                    }
                    AutopilotState::AwaitingBillingSettlement {
                        candidate_episode: Some(ep),
                        pending_attempts,
                        cancelled,
                    } => (
                        "awaiting_billing_settlement",
                        format!(
                            "pending_billing:{ep}:pending={pending_attempts}:cancelled={cancelled}"
                        ),
                    ),
                    AutopilotState::AwaitingBillingSettlement {
                        candidate_episode: None,
                        pending_attempts,
                        cancelled,
                    } => (
                        "awaiting_billing_settlement",
                        format!(
                            "pending_billing:retry:pending={pending_attempts}:cancelled={cancelled}"
                        ),
                    ),
                    AutopilotState::Halted(reason) => (
                        "halted",
                        entry
                            .kernel
                            .refusal()
                            .map_or_else(|| format!("halted:{reason:?}"), halted_status),
                    ),
                    other => ("other", format!("{other:?}")),
                };
                let resumable = entry.kernel.is_billing_settled()
                    && matches!(entry.kernel.state(), AutopilotState::Ready);
                let pending_ids: Vec<u64> = entry
                    .kernel
                    .pending_billing_request_ids()
                    .into_iter()
                    .map(|r| r.get())
                    .collect();
                let pending_ids_str: Vec<String> = pending_ids.iter().map(u64::to_string).collect();
                let total_tokens_exact = entry.kernel.total_tokens_exact();
                let total_cost_micro_usd_exact = entry.kernel.total_cost_micro_usd_exact();
                PendingBillingSessionView {
                    session_id: session.get(),
                    session_id_str: session.get().to_string(),
                    state,
                    status,
                    pending_billing_request_ids: pending_ids,
                    pending_billing_request_ids_str: pending_ids_str,
                    pending_billing_attempt_ids: entry
                        .attempt_ids
                        .iter()
                        .map(|(r, aid)| (r.get(), aid.clone()))
                        .collect(),
                    resumable,
                    turns_executed: entry.kernel.turns_executed(),
                    total_tokens: entry.kernel.total_tokens(),
                    total_tokens_str: total_tokens_exact.to_string(),
                    total_tokens_exact,
                    total_cost_micro_usd: entry.kernel.total_cost_micro_usd(),
                    total_cost_micro_usd_str: total_cost_micro_usd_exact.to_string(),
                    total_cost_micro_usd_exact,
                    spoor_trail: AgentSpoorSnapshot::from_spoor(entry.spoor_trail.current()),
                    spoor_rises: entry.spoor_rises,
                }
            })
            .collect()
    }

    #[allow(clippy::too_many_arguments)]
    async fn drive_autopilot_kernel(
        &self,
        session: SessionId,
        lease: LeaseToken,
        lease_guard: LeaseReleaseGuard,
        kernel: HostKernel,
        selected_verifiers: Vec<ValidatedName>,
        run_start_offset: Option<Offset>,
        capacity_permit: OwnedSemaphorePermit,
        spoor_trail: Trail,
        spoor_rises: u32,
        spoor_inspector: WolfgangInspector,
    ) -> Result<(AutopilotRunReport, Option<CampaignStatus>), PipelineError> {
        self.drive_autopilot_kernel_tracked(
            session,
            lease,
            lease_guard,
            kernel,
            selected_verifiers,
            BTreeMap::new(),
            run_start_offset,
            capacity_permit,
            spoor_trail,
            spoor_rises,
            spoor_inspector,
        )
        .await
        .map_err(|boxed| {
            let (err, accounting) = *boxed;
            wrap_standalone_autopilot_error(session, err, accounting)
        })
    }

    #[allow(clippy::too_many_arguments)]
    async fn drive_autopilot_kernel_tracked(
        &self,
        session: SessionId,
        lease: LeaseToken,
        mut lease_guard: LeaseReleaseGuard,
        kernel: HostKernel,
        selected_verifiers: Vec<ValidatedName>,
        prior_attempt_ids: BTreeMap<RequestId, String>,
        run_start_offset: Option<Offset>,
        capacity_permit: OwnedSemaphorePermit,
        spoor_trail: Trail,
        spoor_rises: u32,
        spoor_inspector: WolfgangInspector,
    ) -> Result<
        (AutopilotRunReport, Option<CampaignStatus>),
        Box<(PipelineError, FinalKernelAccounting)>,
    > {
        let cancel_flag = Arc::new(AtomicBool::new(false));
        {
            let mut active = self
                .active_autopilots
                .write()
                .expect("active autopilots lock");
            active.insert(session, Arc::clone(&cancel_flag));
        }
        let mut cancel_guard = AutopilotCancelGuard {
            map: Arc::clone(&self.active_autopilots),
            session,
            flag: Arc::clone(&cancel_flag),
        };
        let turn_progress = Arc::new(std::sync::Mutex::new(TurnDispatchProgress::PreDispatch));
        let turn_spoor = Arc::new(std::sync::Mutex::new(Spoor::PRISTINE));
        // Cancellation-safe guard owns the kernel, its admission permit, and live turn-spoor
        // observation slot across every `.await` point so aborting this future either releases an
        // undispatched reservation, settles confirmed measured provider spend, or retains
        // genuinely uncertain attempts without ever downgrading the accumulated spoor trail.
        let mut kernel_guard = AutopilotKernelGuard {
            incarnation_id: self.incarnation_id,
            partition: self.config.partition.partition,
            lease,
            session,
            kernel: Some(kernel),
            selected_verifiers: selected_verifiers.clone(),
            attempt_ids: prior_attempt_ids,
            capacity_permit: Some(capacity_permit),
            spoor_trail: Some(spoor_trail),
            spoor_rises,
            request_allocator: Arc::clone(&self.request_allocator),
            pending_billing_kernels: Arc::clone(&self.pending_billing_kernels),
            active_autopilots: Arc::clone(&self.active_autopilots),
            cancel_flag: Arc::clone(&cancel_flag),
            turn_progress: Arc::clone(&turn_progress),
            turn_spoor: Arc::clone(&turn_spoor),
        };

        let mut final_reply = None;
        let mut halt_detail: Option<String> = None;
        let mut security_report: Option<crate::wolfgang::SecurityReport> = None;
        let mut spoor_flow_denied = false;
        let run_res: Result<(), PipelineError> = async {
            loop {
                if cancel_flag.load(Ordering::Acquire) {
                    let kernel = kernel_guard.kernel_mut();
                    let terminal = kernel.cancel()?;
                    let status = kernel.describe(&terminal);
                    let _ = self.telemetry_tx.send(PipelineEvent::AutopilotFinished {
                        session_id: session.get(),
                        turns_executed: kernel.turns_executed(),
                        status,
                    });
                    break;
                }
                let (live_epoch, active_lease, tick) = {
                    let core = self.partition_lock.lock().await;
                    let durable_active = self.storage.active_lease().await?;
                    let tick = self.next_tick();
                    (core.epoch(), durable_active, tick)
                };
                let cmd = kernel_guard
                    .kernel_mut()
                    .next_command(live_epoch, active_lease, tick)?;
                match cmd {
                    AutopilotCommand::DispatchTurn {
                        partition,
                        lease: turn_lease,
                        remaining_token_budget,
                        request,
                        ..
                    } => {
                        let req_id = request.request_id;
                        let filtered_policy = match self.spoor_preflight_policy(
                            kernel_guard.spoor_current(),
                            request.route_hint.as_ref(),
                        ) {
                            SpoorPolicyPreflight::Unrestricted => None,
                            SpoorPolicyPreflight::Filtered(policy) => Some(policy),
                            SpoorPolicyPreflight::DeniedBySpoor => {
                                let denied_spoor = kernel_guard.spoor_current();
                                let spoor_conf = denied_spoor.confidentiality();
                                let kernel = kernel_guard.kernel_mut();
                                if cancel_flag.load(Ordering::Acquire) {
                                    let _ = kernel.cancel();
                                }
                                let terminal = kernel.observe_dispatch_failure(
                                    partition,
                                    session,
                                    req_id,
                                    DispatchFailure::NoSpend { retryable: false },
                                )?;
                                if !matches!(
                                    kernel.state(),
                                    AutopilotState::Halted(loopem::HaltReason::Cancelled)
                                ) {
                                    spoor_flow_denied = true;
                                    let detail = format!(
                                        "spoor_flow_denied: trail confidentiality {spoor_conf:?} cannot egress to external providers without an admissible local route"
                                    );
                                    self.record_spoor_flow_denial(
                                        "autopilot",
                                        Some(session.get()),
                                        crate::tools::AgentSpoorSnapshot::from_spoor(denied_spoor),
                                        &detail,
                                    );
                                    halt_detail = Some(detail);
                                }
                                if let Some(terminal) = terminal {
                                    let status = kernel.describe(&terminal);
                                    let _ = self.telemetry_tx.send(
                                        PipelineEvent::AutopilotFinished {
                                            session_id: session.get(),
                                            turns_executed: kernel.turns_executed(),
                                            status,
                                        },
                                    );
                                }
                                break;
                            }
                        };
                        let turn_opts = CompletionOptions::default();
                        if let Ok(mut pg) = turn_progress.lock() {
                            *pg = TurnDispatchProgress::PreDispatch;
                        }
                        if let Ok(mut sp) = turn_spoor.lock() {
                            *sp = Spoor::PRISTINE;
                        }
                        let initial_turn_spoor = {
                            let (t, r) = kernel_guard.spoor_mut();
                            (t.current(), *r)
                        };
                        let dispatch_res = self
                            .execute_message_with_lease_tracked(
                                request,
                                &selected_verifiers,
                                &[],
                                &turn_opts,
                                None,
                                Some(turn_lease),
                                Some(remaining_token_budget),
                                run_start_offset,
                                filtered_policy.as_ref(),
                                Some(cancel_flag.as_ref()),
                                Some(turn_progress.as_ref()),
                                Some(turn_spoor.as_ref()),
                                None,
                                Some(initial_turn_spoor),
                            )
                            .await;
                        let captured_progress = turn_progress
                            .lock()
                            .map(|g| *g)
                            .unwrap_or(TurnDispatchProgress::DispatchedIndeterminate);
                        // First thing after the turn, so that no exit below can skip the write.
                        kernel_guard
                            .kernel_mut()
                            .settle_turn(&dispatch_res, captured_progress);
                        let captured_spoor =
                            turn_spoor.lock().map(|g| *g).unwrap_or(FAIL_CLOSED_SPOOR);
                        if captured_spoor != Spoor::PRISTINE {
                            let (trail_ref, rises_ref) = kernel_guard.spoor_mut();
                            let mut raiser = trail_ref.raiser();
                            record_spoor_rise(&mut raiser, captured_spoor, rises_ref);
                        }
                        // Apply pending cooperative cancellation BEFORE observing any failed
                        // dispatch so `loopem` records `cancelled = true` (e.g. inside
                        // `IndeterminateSpend`) while preserving exact spend accounting.
                        if dispatch_res.is_err() && cancel_flag.load(Ordering::Acquire) {
                            let _ = kernel_guard.kernel_mut().cancel();
                        }
                        match dispatch_res {
                            Ok((outcome, turn_reservation)) => {
                                let kernel = kernel_guard.kernel_mut();
                                // Never accept a deduplicated cached episode or missing reservation
                                // into an autopilot turn: every turn must bind its own spend
                                // reservation minted from this kernel's fingerprinted request.
                                let Some(res) = turn_reservation else {
                                    let _ = kernel.observe_dispatch_failure(
                                        partition,
                                        session,
                                        req_id,
                                        DispatchFailure::NoSpend { retryable: false },
                                    );
                                    return Err(PipelineError::Autopilot(
                                        AutopilotError::StaleEpisodeReplay {
                                            episode_offset: outcome.episode.log_offset,
                                            min_expected_offset: run_start_offset
                                                .unwrap_or(Offset(0)),
                                        },
                                    ));
                                };
                                if outcome.deduplicated {
                                    let _ = kernel.observe_dispatch_failure(
                                        partition,
                                        session,
                                        req_id,
                                        DispatchFailure::NoSpend { retryable: false },
                                    );
                                    return Err(PipelineError::Autopilot(
                                        AutopilotError::StaleEpisodeReplay {
                                            episode_offset: outcome.episode.log_offset,
                                            min_expected_offset: run_start_offset
                                                .unwrap_or(Offset(0)),
                                        },
                                    ));
                                }
                                final_reply = Some(outcome.episode.response.content.clone());
                                // Raise the monotonic `wolves::spoor` trail from raw provider
                                // output, any structured tool calls, and raw verifier feedback
                                // BEFORE `mask_ingress_text` runs so redacted secrets still
                                // restrict subsequent turns and post-resume retries.
                                {
                                    let (trail_ref, rises_ref) = kernel_guard.spoor_mut();
                                    let mut raiser = trail_ref.raiser();
                                    record_spoor_rise(
                                        &mut raiser,
                                        outcome.raw_assistant_spoor,
                                        rises_ref,
                                    );
                                    record_spoor_rise(
                                        &mut raiser,
                                        outcome.raw_verifier_spoor,
                                        rises_ref,
                                    );
                                    if !outcome.episode.response.content.is_empty() {
                                        record_spoor_rise(
                                            &mut raiser,
                                            label_text_for_spoor(
                                                &outcome.episode.response.content,
                                                &spoor_inspector,
                                            ),
                                            rises_ref,
                                        );
                                    }
                                    for call in &outcome.tool_calls {
                                        record_spoor_rise(
                                            &mut raiser,
                                            label_text_for_spoor(&call.id, &spoor_inspector),
                                            rises_ref,
                                        );
                                        record_spoor_rise(
                                            &mut raiser,
                                            label_text_for_spoor(&call.name, &spoor_inspector),
                                            rises_ref,
                                        );
                                        record_spoor_rise(
                                            &mut raiser,
                                            label_text_for_spoor(
                                                &call.raw_arguments,
                                                &spoor_inspector,
                                            ),
                                            rises_ref,
                                        );
                                        record_spoor_rise(
                                            &mut raiser,
                                            label_json_value_for_spoor(
                                                &call.arguments,
                                                &spoor_inspector,
                                            ),
                                            rises_ref,
                                        );
                                    }
                                    for sig in &outcome.episode.verifiers {
                                        record_spoor_rise(
                                            &mut raiser,
                                            label_text_for_spoor(
                                                sig.verifier_id.as_str(),
                                                &spoor_inspector,
                                            ),
                                            rises_ref,
                                        );
                                        if !sig.detail.is_empty() {
                                            record_spoor_rise(
                                                &mut raiser,
                                                label_text_for_spoor(&sig.detail, &spoor_inspector),
                                                rises_ref,
                                            );
                                        }
                                    }
                                }
                                let kernel = kernel_guard.kernel_mut();
                                if let Err(err) = kernel.bind_turn_reservation(res) {
                                    let failure = progress_to_dispatch_failure(captured_progress);
                                    let indeterminate =
                                        matches!(failure, DispatchFailure::IndeterminateSpend);
                                    let _ = kernel.observe_dispatch_failure(
                                        partition, session, req_id, failure,
                                    );
                                    if indeterminate || !kernel.is_billing_settled() {
                                        return Err(PipelineError::UnsettledDispatch {
                                            session,
                                            request_id: req_id,
                                            attempt_id: format_reconcile_attempt_id(
                                                self.incarnation_id,
                                                partition,
                                                lease,
                                                session,
                                                req_id,
                                            ),
                                            detail: err.to_string(),
                                        });
                                    }
                                    return Err(err.into());
                                }
                                // Recheck cooperative cancellation AFTER dispatch/verification
                                // returns and BEFORE `observe_episode` so cancellation arriving
                                // during the final verifier still transitions through `Cancelling`
                                // (`cancelled = true`) while accurately accounting billing.
                                if cancel_flag.load(Ordering::Acquire) {
                                    let _ = kernel.cancel();
                                }
                                let spend_basis = if outcome.usage_measured {
                                    SpendBasis::Measured
                                } else {
                                    SpendBasis::Estimated
                                };
                                // Apply configured ingress sensitive-data masking to retry history
                                // inputs (`response.content`, `verifiers[].verifier_id`, and
                                // `verifiers[].detail`) before `observe_episode` so the next
                                // turn's `loopem` request fingerprint matches ingress masking even
                                // when `mask_responses = false`. For synthetic tool envelopes,
                                // sanitize decoded JSON arguments structurally and omit
                                // `raw_arguments` so JSON escape sequences cannot bypass masking.
                                let mut episode_for_kernel = outcome.episode.clone();
                                if outcome.assistant_text_is_synthetic_tool_envelope {
                                    let (sanitized_envelope, envelope_spoor) =
                                        sanitize_synthetic_tool_envelope_for_retry(
                                            &outcome.tool_calls,
                                            self.wolfgang.as_ref(),
                                            &spoor_inspector,
                                        );
                                    if envelope_spoor != Spoor::PRISTINE {
                                        let (trail_ref, rises_ref) = kernel_guard.spoor_mut();
                                        let mut raiser = trail_ref.raiser();
                                        record_spoor_rise(&mut raiser, envelope_spoor, rises_ref);
                                    }
                                    episode_for_kernel.response.content = sanitized_envelope.clone();
                                    if self
                                        .wolfgang
                                        .as_ref()
                                        .is_some_and(|w| w.config().mask_sensitive || w.config().mask_responses)
                                        || envelope_spoor != Spoor::PRISTINE
                                    {
                                        final_reply = Some(sanitized_envelope);
                                    }
                                } else if let Some(inspector) = &self.wolfgang {
                                    inspector.mask_ingress_text(
                                        &mut episode_for_kernel.response.content,
                                    );
                                }
                                if let Some(inspector) = &self.wolfgang {
                                    for sig in &mut episode_for_kernel.verifiers {
                                        let mut vid_text = sig.verifier_id.as_str().to_owned();
                                        inspector.mask_ingress_text(&mut vid_text);
                                        if vid_text != sig.verifier_id.as_str() {
                                            sig.verifier_id =
                                                ValidatedName::new("redacted-verifier")
                                                    .expect("static valid verifier name");
                                        }
                                        inspector.mask_ingress_text(&mut sig.detail);
                                    }
                                }
                                let kernel = kernel_guard.kernel_mut();
                                match kernel.observe_episode(&episode_for_kernel, spend_basis) {
                                    Ok(Some(terminal)) => {
                                        let status = kernel.describe(&terminal);
                                        let _ = self.telemetry_tx.send(
                                            PipelineEvent::AutopilotFinished {
                                                session_id: session.get(),
                                                turns_executed: kernel.turns_executed(),
                                                status,
                                            },
                                        );
                                        break;
                                    }
                                    Ok(None) => {}
                                    Err(err) => {
                                        let failure =
                                            progress_to_dispatch_failure(captured_progress);
                                        let indeterminate =
                                            matches!(failure, DispatchFailure::IndeterminateSpend);
                                        let _ = kernel.observe_dispatch_failure(
                                            partition, session, req_id, failure,
                                        );
                                        if indeterminate || !kernel.is_billing_settled() {
                                            return Err(PipelineError::UnsettledDispatch {
                                                session,
                                                request_id: req_id,
                                                attempt_id: format_reconcile_attempt_id(
                                                    self.incarnation_id,
                                                    partition,
                                                    lease,
                                                    session,
                                                    req_id,
                                                ),
                                                detail: err.to_string(),
                                            });
                                        }
                                        return Err(err.into());
                                    }
                                }
                            }
                            Err(PipelineError::Cancelled { .. }) => {
                                let kernel = kernel_guard.kernel_mut();
                                let _ = kernel.cancel();
                                let failure = progress_to_dispatch_failure(captured_progress);
                                if let Some(terminal) = kernel
                                    .observe_dispatch_failure(partition, session, req_id, failure)?
                                {
                                    let status = kernel.describe(&terminal);
                                    let _ =
                                        self.telemetry_tx.send(PipelineEvent::AutopilotFinished {
                                            session_id: session.get(),
                                            turns_executed: kernel.turns_executed(),
                                            status,
                                        });
                                }
                                break;
                            }
                            Err(PipelineError::TurnRouting(
                                TurnRouteError::TokenBudgetExhausted,
                            )) => {
                                let kernel = kernel_guard.kernel_mut();
                                if let Some(terminal) = kernel.observe_dispatch_failure(
                                    partition,
                                    session,
                                    req_id,
                                    DispatchFailure::TokenBudgetExhausted,
                                )? {
                                    let status = kernel.describe(&terminal);
                                    let _ =
                                        self.telemetry_tx.send(PipelineEvent::AutopilotFinished {
                                            session_id: session.get(),
                                            turns_executed: kernel.turns_executed(),
                                            status,
                                        });
                                    break;
                                }
                            }
                            Err(
                                err @ (PipelineError::Routing(_)
                                | PipelineError::TurnRouting(_)
                                | PipelineError::BudgetExceeded(_)
                                | PipelineError::PeakWorkRefused { .. }
                                | PipelineError::Provider(
                                    ProviderError::UnknownProvider(_)
                                    | ProviderError::PreDispatchConnect { .. },
                                )),
                            ) => {
                                halt_detail = Some(crate::wolfgang::bound_redacted_diagnostic(
                                    &err.to_string(),
                                    512,
                                ));
                                let kernel = kernel_guard.kernel_mut();
                                let failure = progress_to_dispatch_failure(captured_progress);
                                if let Some(terminal) = kernel
                                    .observe_dispatch_failure(partition, session, req_id, failure)?
                                {
                                    let status = kernel.describe(&terminal);
                                    let _ =
                                        self.telemetry_tx.send(PipelineEvent::AutopilotFinished {
                                            session_id: session.get(),
                                            turns_executed: kernel.turns_executed(),
                                            status,
                                        });
                                    break;
                                }
                            }
                            Err(PipelineError::Provider(_)) => {
                                let kernel = kernel_guard.kernel_mut();
                                if let Some(terminal) = kernel.observe_dispatch_failure(
                                    partition,
                                    session,
                                    req_id,
                                    DispatchFailure::IndeterminateSpend,
                                )? {
                                    let status = kernel.describe(&terminal);
                                    let _ =
                                        self.telemetry_tx.send(PipelineEvent::AutopilotFinished {
                                            session_id: session.get(),
                                            turns_executed: kernel.turns_executed(),
                                            status,
                                        });
                                    break;
                                }
                            }
                            Err(
                                PipelineError::SecurityBlocked(report)
                                | PipelineError::PostDispatchSecurityBlocked { report, .. },
                            ) => {
                                {
                                    let (trail_ref, rises_ref) = kernel_guard.spoor_mut();
                                    let mut raiser = trail_ref.raiser();
                                    record_spoor_rise(
                                        &mut raiser,
                                        spoor_from_security_report(&report),
                                        rises_ref,
                                    );
                                }
                                let kernel = kernel_guard.kernel_mut();
                                if !matches!(captured_progress, TurnDispatchProgress::PreDispatch) {
                                    halt_detail = Some(format!(
                                        "security_policy_blocked: {}",
                                        report.redacted_summary()
                                    ));
                                    security_report = Some(report.clone());
                                    let failure = progress_to_dispatch_failure(captured_progress);
                                    if let Some(terminal) = kernel.observe_dispatch_failure(
                                        partition, session, req_id, failure,
                                    )? {
                                        let status = kernel.describe(&terminal);
                                        let _ = self.telemetry_tx.send(
                                            PipelineEvent::AutopilotFinished {
                                                session_id: session.get(),
                                                turns_executed: kernel.turns_executed(),
                                                status,
                                            },
                                        );
                                        break;
                                    }
                                    let (billed_tokens, billed_cost_micro_usd) =
                                        match captured_progress {
                                            TurnDispatchProgress::Measured {
                                                tokens,
                                                cost_micro_usd,
                                            } => (Some(tokens), Some(cost_micro_usd)),
                                            _ => (None, None),
                                        };
                                    return Err(PipelineError::PostDispatchSecurityBlocked {
                                        session,
                                        request_id: req_id,
                                        billed_tokens,
                                        billed_cost_micro_usd,
                                        report,
                                    });
                                }
                                if kernel.turns_executed() > 0 {
                                    halt_detail = Some(format!(
                                        "security_policy_blocked: {}",
                                        report.redacted_summary()
                                    ));
                                    security_report = Some(report);
                                    if let Some(terminal) = kernel.observe_dispatch_failure(
                                        partition,
                                        session,
                                        req_id,
                                        DispatchFailure::NoSpend { retryable: false },
                                    )? {
                                        let status = kernel.describe(&terminal);
                                        let _ = self.telemetry_tx.send(
                                            PipelineEvent::AutopilotFinished {
                                                session_id: session.get(),
                                                turns_executed: kernel.turns_executed(),
                                                status,
                                            },
                                        );
                                        break;
                                    }
                                    continue;
                                }
                                let _ = kernel.observe_dispatch_failure(
                                    partition,
                                    session,
                                    req_id,
                                    DispatchFailure::NoSpend { retryable: false },
                                );
                                return Err(PipelineError::SecurityBlocked(report));
                            }
                            Err(
                                err @ (PipelineError::InvalidInput(_)
                                | PipelineError::GovernanceRefused(_)),
                            ) => {
                                let kernel = kernel_guard.kernel_mut();
                                if kernel.turns_executed() > 0 {
                                    halt_detail = Some(err.to_string());
                                    if let Some(terminal) = kernel.observe_dispatch_failure(
                                        partition,
                                        session,
                                        req_id,
                                        DispatchFailure::NoSpend { retryable: false },
                                    )? {
                                        let status = kernel.describe(&terminal);
                                        let _ = self.telemetry_tx.send(
                                            PipelineEvent::AutopilotFinished {
                                                session_id: session.get(),
                                                turns_executed: kernel.turns_executed(),
                                                status,
                                            },
                                        );
                                        break;
                                    }
                                    continue;
                                }
                                let _ = kernel.observe_dispatch_failure(
                                    partition,
                                    session,
                                    req_id,
                                    DispatchFailure::NoSpend { retryable: false },
                                );
                                return Err(err);
                            }
                            Err(err) => {
                                // Settle EVERY remaining dispatch failure (such as storage append
                                // errors) using the exact captured billing provenance so measured
                                // completions settle cleanly and unsettled failures report exact
                                // reconciliation coordinates `(session, request_id)`.
                                let kernel = kernel_guard.kernel_mut();
                                let failure = progress_to_dispatch_failure(captured_progress);
                                let indeterminate =
                                    matches!(failure, DispatchFailure::IndeterminateSpend);
                                let _ = kernel
                                    .observe_dispatch_failure(partition, session, req_id, failure);
                                if indeterminate || !kernel.is_billing_settled() {
                                    return Err(PipelineError::UnsettledDispatch {
                                        session,
                                        request_id: req_id,
                                        attempt_id: format_reconcile_attempt_id(
                                            self.incarnation_id,
                                            partition,
                                            lease,
                                            session,
                                            req_id,
                                        ),
                                        detail: err.to_string(),
                                    });
                                }
                                if let TurnDispatchProgress::Measured {
                                    tokens,
                                    cost_micro_usd,
                                } = captured_progress
                                {
                                    return Err(PipelineError::BilledDispatchFailed {
                                        session,
                                        request_id: req_id,
                                        billed_tokens: tokens,
                                        billed_cost_micro_usd: cost_micro_usd,
                                        session_total_tokens_exact: kernel.total_tokens_exact(),
                                        session_total_cost_micro_usd_exact: kernel
                                            .total_cost_micro_usd_exact(),
                                        detail: err.to_string(),
                                    });
                                }
                                return Err(err);
                            }
                        }
                    }
                    terminal @ (AutopilotCommand::Finish { .. }
                    | AutopilotCommand::BillingSettlementPending { .. }
                    | AutopilotCommand::BillingCancelPending { .. }
                    | AutopilotCommand::Halt { .. }
                    | AutopilotCommand::CancelPending { .. }) => {
                        let kernel = kernel_guard.kernel_mut();
                        let status = kernel.describe(&terminal);
                        let _ = self.telemetry_tx.send(PipelineEvent::AutopilotFinished {
                            session_id: session.get(),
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

        let (mut kernel, capacity_permit, mut attempt_ids, spoor_trail, spoor_rises) =
            kernel_guard.take_owned();
        let spoor_trail_snapshot = AgentSpoorSnapshot::from_spoor(spoor_trail.current());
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
                        session,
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
        // Atomically coordinate final cancellation check, active registration retirement, and
        // pending-kernel publication under `pending_billing_kernels` -> `active_autopilots` lock
        // order (matching `cancel_autopilot`) so an acknowledged cancellation can never be lost
        // across the handoff into `pending_billing_kernels`.
        let campaign;
        let (
            terminal_state,
            turns_executed,
            had_dispatch_or_append,
            total_tokens,
            total_tokens_exact,
            measured_tokens,
            measured_tokens_exact,
            total_cost_micro_usd,
            total_cost_micro_usd_exact,
            measured_cost_micro_usd,
            measured_cost_micro_usd_exact,
            unresolved_spend_request,
            episode_ids,
            billing_settled,
            pending_billing_request_ids,
            pending_billing_attempt_ids,
            session_released,
        ) = {
            let mut pending = self
                .pending_billing_kernels
                .write()
                .expect("pending billing kernels lock");
            cancel_guard.retire();
            if cancel_flag.load(Ordering::Acquire) {
                let _ = kernel.cancel();
            }
            campaign = kernel.campaign();
            let terminal_state = kernel.state();
            let turns_executed = kernel.turns_executed();
            let had_dispatch_or_append = kernel.had_dispatch_or_append();
            let total_tokens = kernel.total_tokens();
            let total_tokens_exact = kernel.total_tokens_exact();
            let measured_tokens = kernel.measured_tokens();
            let measured_tokens_exact = kernel.measured_tokens_exact();
            let total_cost_micro_usd = kernel.total_cost_micro_usd();
            let total_cost_micro_usd_exact = kernel.total_cost_micro_usd_exact();
            let measured_cost_micro_usd = kernel.measured_cost_micro_usd();
            let measured_cost_micro_usd_exact = kernel.measured_cost_micro_usd_exact();
            let unresolved_spend_request = kernel.unresolved_spend_attempt().map(|(_, _, r)| r);
            let episode_ids = kernel.episode_ids().to_vec();
            let billing_settled = kernel.is_billing_settled();
            let pending_billing_request_ids = kernel.pending_billing_request_ids();
            let pending_billing_attempt_ids = populate_pending_attempt_ids(
                &mut attempt_ids,
                self.incarnation_id,
                self.config.partition.partition,
                lease,
                session,
                &pending_billing_request_ids,
            );
            let session_released = kernel.is_terminal() && billing_settled;
            if session_released {
                drop(pending);
                let mut allocator = self
                    .request_allocator
                    .write()
                    .expect("request allocator lock");
                let _ = kernel.release_from(&mut allocator);
                drop(allocator);
                drop(capacity_permit);
            } else {
                let retain_verifiers = matches!(
                    terminal_state,
                    AutopilotState::Ready
                        | AutopilotState::AwaitingBillingSettlement {
                            candidate_episode: None,
                            cancelled: false,
                            ..
                        }
                );
                kernel.shrink_for_billing_retention();
                pending.insert(
                    session,
                    PendingBillingSession {
                        kernel,
                        selected_verifiers: if retain_verifiers {
                            selected_verifiers
                        } else {
                            Vec::new()
                        },
                        attempt_ids,
                        capacity_permit,
                        spoor_trail,
                        spoor_rises,
                    },
                );
                drop(pending);
            }
            (
                terminal_state,
                turns_executed,
                had_dispatch_or_append,
                total_tokens,
                total_tokens_exact,
                measured_tokens,
                measured_tokens_exact,
                total_cost_micro_usd,
                total_cost_micro_usd_exact,
                measured_cost_micro_usd,
                measured_cost_micro_usd_exact,
                unresolved_spend_request,
                episode_ids,
                billing_settled,
                pending_billing_request_ids,
                pending_billing_attempt_ids,
                session_released,
            )
        };
        {
            let mut core = self.partition_lock.lock().await;
            if matches!(
                revoke_lease_storage_first(&mut core, self.storage.as_ref(), lease).await,
                Ok(()) | Err(StorageError::StaleEpoch { .. })
            ) {
                lease_guard.armed = false;
            }
        }
        if let Err(err) = run_res {
            return Err(Box::new((
                err,
                FinalKernelAccounting {
                    state: terminal_state,
                    campaign,
                    turns_executed,
                    had_dispatch_or_append,
                    episode_ids,
                    billing_settled,
                    session_released,
                    total_tokens,
                    total_tokens_exact,
                    total_cost_micro_usd,
                    total_cost_micro_usd_exact,
                    pending_billing_request_ids,
                    pending_billing_attempt_ids,
                },
            )));
        }

        if let Some(detail) = campaign.as_ref().and_then(CampaignStatus::halt_detail) {
            halt_detail = Some(detail);
        }
        if !matches!(terminal_state, AutopilotState::Completed { .. }) {
            let _ = self.emit_acoustic_notification(
                NotificationEventKind::UserInteractionNeeded,
                "loopem:autopilot",
                format!(
                    "Autopilot session {} stopped in state `{terminal_state:?}` and needs user interaction",
                    session.get()
                ),
                None,
            );
        }

        let report = AutopilotRunReport {
            session,
            state: terminal_state,
            turns_executed,
            total_tokens,
            total_tokens_exact,
            measured_tokens,
            measured_tokens_exact,
            total_cost_micro_usd,
            total_cost_micro_usd_exact,
            measured_cost_micro_usd,
            measured_cost_micro_usd_exact,
            billing_settled,
            unresolved_spend_request,
            episode_ids,
            final_reply,
            halt_detail,
            security_report,
            pending_billing_request_ids,
            pending_billing_attempt_ids,
            spoor_trail: spoor_trail_snapshot,
            spoor_rises,
            spoor_flow_denied,
        };
        Ok((report, campaign))
    }

    /// Reconciles final provider-measured tokens (`u128`) and micro-USD cost for an unsettled
    /// autopilot attempt (`AwaitingBillingSettlement` or `Halted(IndeterminateSpend)`), validating
    /// the durable non-repeating `attempt_id` bound to the attempt's WAL fencing epoch and lease
    /// generation so delayed receipts from earlier restarts are rejected.
    ///
    /// - If reconciliation finishes in a terminal state (`Completed` or `Halted(...)`) with all
    ///   billing settled, releases the session reservation immediately (`session_released = true`).
    /// - If reconciliation transitions to [`AutopilotState::Ready`] (failed verification with
    ///   remaining turns under budget), preserves `Ready` truthfully (`resumable = true`) so the
    ///   caller may continue via [`Self::resume_autopilot`] or cancel explicitly via
    ///   [`Self::cancel_autopilot`].
    ///
    /// A campaign halt reads as `Halted(Cancelled)` here. The `status` returned by
    /// [`Self::reconcile_autopilot_spend_with_resume`] names the refusal.
    pub fn reconcile_autopilot_spend(
        &self,
        session: SessionId,
        request_id: RequestId,
        attempt_id: &str,
        measured_tokens: u128,
        measured_cost_micro_usd: u64,
    ) -> Result<AutopilotReconcileReport, PipelineError> {
        let partition = self.config.partition.partition;
        let mut pending = self
            .pending_billing_kernels
            .write()
            .expect("pending billing kernels lock");
        let entry = pending.get_mut(&session).ok_or_else(|| {
            PipelineError::NotFound(format!(
                "no unsettled autopilot billing kernel found for session {}",
                session.get()
            ))
        })?;
        if attempt_id.is_empty()
            || entry.attempt_ids.get(&request_id).map(String::as_str) != Some(attempt_id)
        {
            return Err(PipelineError::StaleReconcileAttempt {
                session,
                request_id,
            });
        }
        if measured_tokens > loopem::MAX_ATTEMPT_MEASURED_TOKENS
            || entry
                .kernel
                .total_tokens_exact()
                .checked_add(measured_tokens)
                .is_none()
            || entry
                .kernel
                .total_cost_micro_usd_exact()
                .checked_add(u128::from(measured_cost_micro_usd))
                .is_none()
        {
            return Err(PipelineError::InvalidInput(format!(
                "measured_tokens ({measured_tokens}) or measured_cost_micro_usd ({measured_cost_micro_usd}) exceeds representable cumulative billing bounds"
            )));
        }
        let state = entry.kernel.reconcile_spend(
            partition,
            session,
            request_id,
            measured_tokens,
            measured_cost_micro_usd,
        )?;
        entry.attempt_ids.remove(&request_id);
        let billing_settled = entry.kernel.is_billing_settled();
        let resumable = billing_settled && matches!(state, AutopilotState::Ready);
        let mut session_released = false;
        if billing_settled && entry.kernel.is_terminal() {
            entry.kernel.release_from(
                &mut self
                    .request_allocator
                    .write()
                    .expect("request allocator lock"),
            )?;
            session_released = true;
        }
        let total_tokens = entry.kernel.total_tokens();
        let total_tokens_exact = entry.kernel.total_tokens_exact();
        let total_cost_micro_usd = entry.kernel.total_cost_micro_usd();
        let total_cost_micro_usd_exact = entry.kernel.total_cost_micro_usd_exact();
        if session_released {
            pending.remove(&session);
        }
        Ok(AutopilotReconcileReport {
            session,
            request_id,
            state,
            billing_settled,
            session_released,
            resumable,
            total_tokens,
            total_tokens_exact,
            total_cost_micro_usd,
            total_cost_micro_usd_exact,
        })
    }

    /// Reconciles provider-measured spend for `(session, request_id, attempt_id)` and, when
    /// `resume` is true and the session transitions to `Ready`, atomically claims the `Ready`
    /// session in the same critical section and resumes execution while preserving the
    /// permanent original settlement receipt alongside the true resulting session state,
    /// cumulative billing totals, and any post-resume billed or unresolved attempt coordinates.
    pub async fn reconcile_autopilot_spend_with_resume(
        &self,
        session: SessionId,
        request_id: RequestId,
        attempt_id: &str,
        measured_tokens: u128,
        measured_cost_micro_usd: u64,
        resume: bool,
    ) -> Result<AutopilotReconcileWithResumeReport, PipelineError> {
        self.reconcile_auto_under(
            session,
            request_id,
            attempt_id,
            measured_tokens,
            measured_cost_micro_usd,
            resume,
        )
        .await
        .map(|(report, _)| report)
    }

    /// The campaign returned belongs to the report's `state`, and to `resumed_run` if there is one.
    pub(crate) async fn reconcile_auto_under(
        &self,
        session: SessionId,
        request_id: RequestId,
        attempt_id: &str,
        measured_tokens: u128,
        measured_cost_micro_usd: u64,
        resume: bool,
    ) -> Result<(AutopilotReconcileWithResumeReport, Option<CampaignStatus>), PipelineError> {
        let partition = self.config.partition.partition;
        // Settle AND atomically claim the `Ready` entry under one `pending_billing_kernels` write
        // lock so a concurrent `resume_autopilot` can never steal ownership in between.
        let (
            settlement,
            campaign,
            pending_ids_after_settle,
            pending_attempt_ids_after_settle,
            claimed_entry,
        ) = {
            let mut pending = self
                .pending_billing_kernels
                .write()
                .expect("pending billing kernels lock");
            let entry = pending.get_mut(&session).ok_or_else(|| {
                PipelineError::NotFound(format!(
                    "no unsettled autopilot billing kernel found for session {}",
                    session.get()
                ))
            })?;
            if attempt_id.is_empty()
                || entry.attempt_ids.get(&request_id).map(String::as_str) != Some(attempt_id)
            {
                return Err(PipelineError::StaleReconcileAttempt {
                    session,
                    request_id,
                });
            }
            if measured_tokens > loopem::MAX_ATTEMPT_MEASURED_TOKENS
                || entry
                    .kernel
                    .total_tokens_exact()
                    .checked_add(measured_tokens)
                    .is_none()
                || entry
                    .kernel
                    .total_cost_micro_usd_exact()
                    .checked_add(u128::from(measured_cost_micro_usd))
                    .is_none()
            {
                return Err(PipelineError::InvalidInput(format!(
                    "measured_tokens ({measured_tokens}) or measured_cost_micro_usd ({measured_cost_micro_usd}) exceeds representable cumulative billing bounds"
                )));
            }
            entry.kernel.reconcile_spend(
                partition,
                session,
                request_id,
                measured_tokens,
                measured_cost_micro_usd,
            )?;
            let campaign = entry.kernel.campaign();
            let state = entry.kernel.state();
            entry.attempt_ids.remove(&request_id);
            let billing_settled = entry.kernel.is_billing_settled();
            let resumable = billing_settled && matches!(state, AutopilotState::Ready);
            let mut session_released = false;
            if billing_settled && entry.kernel.is_terminal() {
                entry.kernel.release_from(
                    &mut self
                        .request_allocator
                        .write()
                        .expect("request allocator lock"),
                )?;
                session_released = true;
            }
            let total_tokens = entry.kernel.total_tokens();
            let total_tokens_exact = entry.kernel.total_tokens_exact();
            let total_cost_micro_usd = entry.kernel.total_cost_micro_usd();
            let total_cost_micro_usd_exact = entry.kernel.total_cost_micro_usd_exact();
            let pending_ids = entry.kernel.pending_billing_request_ids();
            let pending_aids: BTreeMap<u64, String> = entry
                .attempt_ids
                .iter()
                .map(|(r, aid)| (r.get(), aid.clone()))
                .collect();
            let claimed = if session_released {
                pending.remove(&session);
                None
            } else if resume && resumable {
                Some(pending.remove(&session).expect("entry present"))
            } else {
                None
            };
            (
                AutopilotReconcileReport {
                    session,
                    request_id,
                    state,
                    billing_settled,
                    session_released,
                    resumable,
                    total_tokens,
                    total_tokens_exact,
                    total_cost_micro_usd,
                    total_cost_micro_usd_exact,
                },
                campaign,
                pending_ids,
                pending_aids,
                claimed,
            )
        };
        if let Some(entry) = claimed_entry {
            match self.resume_claimed_autopilot(session, entry).await {
                Ok((resumed, campaign)) => {
                    let (state, status) = format_autopilot_state(resumed.state, campaign);
                    let billing_settled = resumed.billing_settled;
                    let released = !matches!(
                        resumed.state,
                        AutopilotState::AwaitingBillingSettlement { .. } | AutopilotState::Ready
                    ) && resumed.pending_billing_request_ids.is_empty();
                    let resumable =
                        billing_settled && matches!(resumed.state, AutopilotState::Ready);
                    let total_tokens = resumed.total_tokens;
                    let total_tokens_exact = resumed.total_tokens_exact;
                    let total_cost_micro_usd = resumed.total_cost_micro_usd;
                    let total_cost_micro_usd_exact = resumed.total_cost_micro_usd_exact;
                    let pending_billing_request_ids = resumed.pending_billing_request_ids.clone();
                    let pending_billing_attempt_ids = resumed.pending_billing_attempt_ids.clone();
                    let unresolved_attempt =
                        pending_billing_request_ids
                            .first()
                            .copied()
                            .and_then(|req_id| {
                                pending_billing_attempt_ids
                                    .get(&req_id.get())
                                    .cloned()
                                    .map(|aid| (session, req_id, aid))
                            });
                    let report = AutopilotReconcileWithResumeReport {
                        settlement,
                        state,
                        status,
                        billing_settled,
                        session_released: released,
                        resumable,
                        total_tokens,
                        total_tokens_exact,
                        total_cost_micro_usd,
                        total_cost_micro_usd_exact,
                        pending_billing_request_ids,
                        pending_billing_attempt_ids,
                        unresolved_attempt,
                        billed_attempt: None,
                        resumed_run: Some(resumed),
                        resume_error: None,
                    };
                    return Ok((report, campaign));
                }
                Err(boxed) => {
                    let (err, final_accounting) = *boxed;
                    let campaign = final_accounting
                        .as_ref()
                        .map_or(campaign, |accounting| accounting.campaign);
                    let resume_error = Some(crate::wolfgang::bound_redacted_diagnostic(
                        &err.to_string(),
                        512,
                    ));
                    match err {
                        PipelineError::BilledDispatchFailed {
                            session: b_sess,
                            request_id: b_req,
                            billed_tokens,
                            billed_cost_micro_usd,
                            session_total_tokens_exact,
                            session_total_cost_micro_usd_exact,
                            ..
                        } => {
                            let (
                                total_tokens,
                                total_tokens_exact,
                                total_cost_micro_usd,
                                total_cost_micro_usd_exact,
                                billing_settled,
                                session_released,
                                pending_billing_request_ids,
                                pending_billing_attempt_ids,
                            ) = match final_accounting {
                                Some(acc) => (
                                    acc.total_tokens,
                                    acc.total_tokens_exact,
                                    acc.total_cost_micro_usd,
                                    acc.total_cost_micro_usd_exact,
                                    acc.billing_settled,
                                    acc.session_released,
                                    acc.pending_billing_request_ids,
                                    acc.pending_billing_attempt_ids,
                                ),
                                None => (
                                    u64::try_from(session_total_tokens_exact).unwrap_or(u64::MAX),
                                    session_total_tokens_exact,
                                    u64::try_from(session_total_cost_micro_usd_exact)
                                        .unwrap_or(u64::MAX),
                                    session_total_cost_micro_usd_exact,
                                    true,
                                    true,
                                    Vec::new(),
                                    BTreeMap::new(),
                                ),
                            };
                            let report = AutopilotReconcileWithResumeReport {
                                settlement,
                                state: "billed_dispatch_failed",
                                status: format!("billed_dispatch_failed:req={}", b_req.get()),
                                billing_settled,
                                session_released,
                                resumable: false,
                                total_tokens,
                                total_tokens_exact,
                                total_cost_micro_usd,
                                total_cost_micro_usd_exact,
                                pending_billing_request_ids,
                                pending_billing_attempt_ids,
                                unresolved_attempt: None,
                                billed_attempt: Some(ReconcileBilledAttempt {
                                    session: b_sess,
                                    request_id: b_req,
                                    billed_tokens,
                                    billed_cost_micro_usd,
                                }),
                                resumed_run: None,
                                resume_error,
                            };
                            return Ok((report, campaign));
                        }
                        PipelineError::UnsettledDispatch {
                            session: u_sess,
                            request_id: u_req,
                            attempt_id: u_aid,
                            ..
                        } => {
                            if let Some(acc) = final_accounting {
                                let (state_str, status_str) =
                                    format_autopilot_state(acc.state, campaign);
                                let resumable_now = acc.billing_settled
                                    && matches!(acc.state, AutopilotState::Ready);
                                let report = AutopilotReconcileWithResumeReport {
                                    settlement,
                                    state: state_str,
                                    status: status_str,
                                    billing_settled: acc.billing_settled,
                                    session_released: acc.session_released,
                                    resumable: resumable_now,
                                    total_tokens: acc.total_tokens,
                                    total_tokens_exact: acc.total_tokens_exact,
                                    total_cost_micro_usd: acc.total_cost_micro_usd,
                                    total_cost_micro_usd_exact: acc.total_cost_micro_usd_exact,
                                    pending_billing_request_ids: acc.pending_billing_request_ids,
                                    pending_billing_attempt_ids: acc.pending_billing_attempt_ids,
                                    unresolved_attempt: Some((u_sess, u_req, u_aid)),
                                    billed_attempt: None,
                                    resumed_run: None,
                                    resume_error,
                                };
                                return Ok((report, campaign));
                            }
                            let mut aids = BTreeMap::new();
                            aids.insert(u_req.get(), u_aid.clone());
                            let report = AutopilotReconcileWithResumeReport {
                                state: "awaiting_billing_settlement",
                                status: format!("pending_billing:req={}", u_req.get()),
                                billing_settled: false,
                                session_released: false,
                                resumable: false,
                                total_tokens: settlement.total_tokens,
                                total_tokens_exact: settlement.total_tokens_exact,
                                total_cost_micro_usd: settlement.total_cost_micro_usd,
                                total_cost_micro_usd_exact: settlement.total_cost_micro_usd_exact,
                                pending_billing_request_ids: vec![u_req],
                                pending_billing_attempt_ids: aids,
                                unresolved_attempt: Some((u_sess, u_req, u_aid)),
                                billed_attempt: None,
                                resumed_run: None,
                                resume_error,
                                settlement,
                            };
                            return Ok((report, campaign));
                        }
                        _ => {
                            if let Some(acc) = final_accounting {
                                let (state_str, status_str) =
                                    format_autopilot_state(acc.state, campaign);
                                let resumable_now = acc.billing_settled
                                    && matches!(acc.state, AutopilotState::Ready);
                                let unresolved_attempt =
                                    acc.pending_billing_request_ids.first().copied().and_then(
                                        |id| {
                                            acc.pending_billing_attempt_ids
                                                .get(&id.get())
                                                .cloned()
                                                .map(|aid| (session, id, aid))
                                        },
                                    );
                                let report = AutopilotReconcileWithResumeReport {
                                    settlement,
                                    state: state_str,
                                    status: status_str,
                                    billing_settled: acc.billing_settled,
                                    session_released: acc.session_released,
                                    resumable: resumable_now,
                                    total_tokens: acc.total_tokens,
                                    total_tokens_exact: acc.total_tokens_exact,
                                    total_cost_micro_usd: acc.total_cost_micro_usd,
                                    total_cost_micro_usd_exact: acc.total_cost_micro_usd_exact,
                                    pending_billing_request_ids: acc.pending_billing_request_ids,
                                    pending_billing_attempt_ids: acc.pending_billing_attempt_ids,
                                    unresolved_attempt,
                                    billed_attempt: None,
                                    resumed_run: None,
                                    resume_error,
                                };
                                return Ok((report, campaign));
                            }
                            // Pre-dispatch failure before `drive_autopilot_kernel_tracked` began:
                            // `ReadySessionRestoreGuard` restored the Ready session cleanly.
                            let (state_str, status_str) =
                                format_autopilot_state(settlement.state, campaign);
                            let report = AutopilotReconcileWithResumeReport {
                                state: state_str,
                                status: status_str,
                                billing_settled: settlement.billing_settled,
                                session_released: false,
                                resumable: settlement.resumable,
                                total_tokens: settlement.total_tokens,
                                total_tokens_exact: settlement.total_tokens_exact,
                                total_cost_micro_usd: settlement.total_cost_micro_usd,
                                total_cost_micro_usd_exact: settlement.total_cost_micro_usd_exact,
                                pending_billing_request_ids: Vec::new(),
                                pending_billing_attempt_ids: BTreeMap::new(),
                                unresolved_attempt: None,
                                billed_attempt: None,
                                resumed_run: None,
                                resume_error,
                                settlement,
                            };
                            return Ok((report, campaign));
                        }
                    }
                }
            }
        }
        let (state, status) = format_autopilot_state(settlement.state, campaign);
        let unresolved_attempt = pending_ids_after_settle.first().copied().and_then(|id| {
            pending_attempt_ids_after_settle
                .get(&id.get())
                .cloned()
                .map(|aid| (session, id, aid))
        });
        let report = AutopilotReconcileWithResumeReport {
            state,
            status,
            billing_settled: settlement.billing_settled,
            session_released: settlement.session_released,
            resumable: settlement.resumable,
            total_tokens: settlement.total_tokens,
            total_tokens_exact: settlement.total_tokens_exact,
            total_cost_micro_usd: settlement.total_cost_micro_usd,
            total_cost_micro_usd_exact: settlement.total_cost_micro_usd_exact,
            pending_billing_request_ids: pending_ids_after_settle,
            pending_billing_attempt_ids: pending_attempt_ids_after_settle,
            unresolved_attempt,
            billed_attempt: None,
            resumed_run: None,
            resume_error: None,
            settlement,
        };
        Ok((report, campaign))
    }
}

struct FinalKernelAccounting {
    state: AutopilotState,
    campaign: Option<CampaignStatus>,
    turns_executed: u32,
    had_dispatch_or_append: bool,
    episode_ids: Vec<loup::EpisodeId>,
    billing_settled: bool,
    session_released: bool,
    total_tokens: u64,
    total_tokens_exact: u128,
    total_cost_micro_usd: u64,
    total_cost_micro_usd_exact: u128,
    pending_billing_request_ids: Vec<RequestId>,
    pending_billing_attempt_ids: BTreeMap<u64, String>,
}

fn wrap_standalone_autopilot_error(
    session: SessionId,
    err: PipelineError,
    accounting: FinalKernelAccounting,
) -> PipelineError {
    if matches!(err, PipelineError::AutopilotPartialFailure { .. }) {
        return err;
    }
    let has_prior_committed_episodes = !accounting.episode_ids.is_empty();
    let is_single_turn_billing_err = matches!(
        err,
        PipelineError::UnsettledDispatch { .. } | PipelineError::BilledDispatchFailed { .. }
    ) && !has_prior_committed_episodes;
    let has_actual_work = accounting.had_dispatch_or_append
        || has_prior_committed_episodes
        || accounting.total_tokens_exact > 0
        || accounting.total_cost_micro_usd_exact > 0
        || !accounting.pending_billing_request_ids.is_empty();
    if is_single_turn_billing_err || !has_actual_work {
        return err;
    }
    PipelineError::AutopilotPartialFailure {
        session,
        turns_executed: accounting.turns_executed,
        episode_ids: accounting.episode_ids,
        billing_settled: accounting.billing_settled,
        session_released: accounting.session_released,
        total_tokens_exact: accounting.total_tokens_exact,
        total_cost_micro_usd_exact: accounting.total_cost_micro_usd_exact,
        pending_billing_attempt_ids: accounting.pending_billing_attempt_ids,
        cause: Box::new(err),
    }
}

fn format_autopilot_state(
    state: AutopilotState,
    campaign: Option<CampaignStatus>,
) -> (&'static str, String) {
    if let Some(refusal) = campaign.and_then(|status| status.refusal) {
        return ("halted", halted_status(refusal));
    }
    match state {
        AutopilotState::Ready => ("ready", "ready".to_owned()),
        AutopilotState::Completed { final_episode } => {
            ("completed", format!("completed:{final_episode}"))
        }
        AutopilotState::AwaitingBillingSettlement {
            candidate_episode: Some(ep),
            pending_attempts,
            cancelled,
        } => (
            "awaiting_billing_settlement",
            format!("pending_billing:{ep}:pending={pending_attempts}:cancelled={cancelled}"),
        ),
        AutopilotState::AwaitingBillingSettlement {
            candidate_episode: None,
            pending_attempts,
            cancelled,
        } => (
            "awaiting_billing_settlement",
            format!("pending_billing:retry:pending={pending_attempts}:cancelled={cancelled}"),
        ),
        AutopilotState::Halted(reason) => ("halted", format!("halted:{reason:?}")),
        other => ("other", format!("{other:?}")),
    }
}

struct AutopilotCancelGuard {
    map: Arc<RwLock<BTreeMap<SessionId, Arc<AtomicBool>>>>,
    session: SessionId,
    flag: Arc<AtomicBool>,
}

impl AutopilotCancelGuard {
    fn retire(&mut self) {
        if let Ok(mut guard) = self.map.write()
            && guard
                .get(&self.session)
                .is_some_and(|cur| Arc::ptr_eq(cur, &self.flag))
        {
            guard.remove(&self.session);
        }
    }
}

impl Drop for AutopilotCancelGuard {
    fn drop(&mut self) {
        self.retire();
    }
}

fn progress_to_dispatch_failure(progress: TurnDispatchProgress) -> DispatchFailure {
    match progress {
        TurnDispatchProgress::PreDispatch => DispatchFailure::NoSpend { retryable: false },
        TurnDispatchProgress::Measured {
            tokens,
            cost_micro_usd,
        } => DispatchFailure::AccountedSpend {
            tokens,
            cost_micro_usd,
            basis: SpendBasis::Measured,
            retryable: false,
        },
        TurnDispatchProgress::DispatchedIndeterminate => DispatchFailure::IndeterminateSpend,
    }
}

struct ProvisionalReservationReleaseGuard {
    request_allocator: Arc<RwLock<SessionRequestAllocator>>,
    provisional: Option<ProvisionalAutopilotReservation>,
}

impl Drop for ProvisionalReservationReleaseGuard {
    fn drop(&mut self) {
        if let Some(unused) = self.provisional.take()
            && let Ok(mut alloc) = self.request_allocator.write()
        {
            let _ = alloc.cancel_provisional_reservation(unused);
        }
    }
}

struct ReadySessionRestoreGuard {
    session: SessionId,
    entry: Option<PendingBillingSession>,
    pending_billing_kernels: Arc<RwLock<BTreeMap<SessionId, PendingBillingSession>>>,
}

impl Drop for ReadySessionRestoreGuard {
    fn drop(&mut self) {
        if let Some(entry) = self.entry.take()
            && let Ok(mut pending) = self.pending_billing_kernels.write()
        {
            pending.insert(self.session, entry);
        }
    }
}

struct AutopilotKernelGuard {
    incarnation_id: u128,
    partition: loup::PartitionId,
    lease: LeaseToken,
    session: SessionId,
    kernel: Option<HostKernel>,
    selected_verifiers: Vec<ValidatedName>,
    attempt_ids: BTreeMap<RequestId, String>,
    capacity_permit: Option<OwnedSemaphorePermit>,
    spoor_trail: Option<Trail>,
    spoor_rises: u32,
    request_allocator: Arc<RwLock<SessionRequestAllocator>>,
    pending_billing_kernels: Arc<RwLock<BTreeMap<SessionId, PendingBillingSession>>>,
    active_autopilots: Arc<RwLock<BTreeMap<SessionId, Arc<AtomicBool>>>>,
    cancel_flag: Arc<AtomicBool>,
    turn_progress: Arc<std::sync::Mutex<TurnDispatchProgress>>,
    turn_spoor: Arc<std::sync::Mutex<Spoor>>,
}

impl AutopilotKernelGuard {
    fn retire_cancel_flag(&self) {
        if let Ok(mut guard) = self.active_autopilots.write()
            && guard
                .get(&self.session)
                .is_some_and(|cur| Arc::ptr_eq(cur, &self.cancel_flag))
        {
            guard.remove(&self.session);
        }
    }

    fn kernel_mut(&mut self) -> &mut HostKernel {
        self.kernel
            .as_mut()
            .expect("autopilot kernel still owned by guard")
    }

    fn spoor_current(&self) -> Spoor {
        self.spoor_trail
            .as_ref()
            .expect("spoor trail still owned by guard")
            .current()
    }

    fn spoor_mut(&mut self) -> (&mut Trail, &mut u32) {
        (
            self.spoor_trail
                .as_mut()
                .expect("spoor trail still owned by guard"),
            &mut self.spoor_rises,
        )
    }

    fn take_owned(
        mut self,
    ) -> (
        HostKernel,
        OwnedSemaphorePermit,
        BTreeMap<RequestId, String>,
        Trail,
        u32,
    ) {
        let kernel = self
            .kernel
            .take()
            .expect("autopilot kernel still owned by guard");
        let permit = self
            .capacity_permit
            .take()
            .expect("capacity permit still owned by guard");
        let spoor_trail = self
            .spoor_trail
            .take()
            .expect("spoor trail still owned by guard");
        let attempt_ids = std::mem::take(&mut self.attempt_ids);
        (kernel, permit, attempt_ids, spoor_trail, self.spoor_rises)
    }
}

impl Drop for AutopilotKernelGuard {
    fn drop(&mut self) {
        let Some(mut kernel) = self.kernel.take() else {
            return;
        };
        let Some(capacity_permit) = self.capacity_permit.take() else {
            return;
        };
        let Some(mut spoor_trail) = self.spoor_trail.take() else {
            return;
        };
        // Fold any live post-dispatch completion/verifier spoor observed before this drop
        // (for example when aborted mid-verifier or mid-WAL-append) so retained pending
        // sessions never lose a trail rise from an already-received provider completion.
        let live_spoor = self
            .turn_spoor
            .lock()
            .map(|g| *g)
            .unwrap_or(FAIL_CLOSED_SPOOR);
        if live_spoor != Spoor::PRISTINE {
            let mut raiser = spoor_trail.raiser();
            record_spoor_rise(&mut raiser, live_spoor, &mut self.spoor_rises);
        }
        // Acquire `pending_billing_kernels` BEFORE retiring `active_autopilots` and reading
        // `cancel_flag` (matching `cancel_autopilot`) so an acknowledged cancellation cannot race
        // past drop cleanup and be lost before the kernel is published.
        let mut pending_guard = self.pending_billing_kernels.write().ok();
        self.retire_cancel_flag();
        if self.cancel_flag.load(Ordering::Acquire) {
            let _ = kernel.cancel();
        }
        match kernel.state() {
            AutopilotState::Ready => {
                let _ = kernel.cancel();
            }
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
                let progress = self
                    .turn_progress
                    .lock()
                    .map(|g| *g)
                    .unwrap_or(TurnDispatchProgress::DispatchedIndeterminate);
                let failure = progress_to_dispatch_failure(progress);
                let _ =
                    kernel.observe_dispatch_failure(partition, self.session, request_id, failure);
            }
            AutopilotState::AwaitingBillingSettlement { .. }
            | AutopilotState::Completed { .. }
            | AutopilotState::Halted(_) => {}
        }
        if kernel.is_terminal() && kernel.is_billing_settled() {
            drop(pending_guard);
            if let Ok(mut alloc) = self.request_allocator.write() {
                let _ = kernel.release_from(&mut alloc);
            }
            drop(capacity_permit);
        } else {
            let retain_verifiers = matches!(
                kernel.state(),
                AutopilotState::Ready
                    | AutopilotState::AwaitingBillingSettlement {
                        candidate_episode: None,
                        cancelled: false,
                        ..
                    }
            );
            kernel.shrink_for_billing_retention();
            let pending_ids = kernel.pending_billing_request_ids();
            let mut attempt_ids = std::mem::take(&mut self.attempt_ids);
            let _ = populate_pending_attempt_ids(
                &mut attempt_ids,
                self.incarnation_id,
                self.partition,
                self.lease,
                self.session,
                &pending_ids,
            );
            if let Some(ref mut pending) = pending_guard {
                pending.insert(
                    self.session,
                    PendingBillingSession {
                        kernel,
                        selected_verifiers: if retain_verifiers {
                            std::mem::take(&mut self.selected_verifiers)
                        } else {
                            Vec::new()
                        },
                        attempt_ids,
                        capacity_permit,
                        spoor_trail,
                        spoor_rises: self.spoor_rises,
                    },
                );
            }
        }
    }
}

pub(super) fn describe_terminal(cmd: &AutopilotCommand) -> String {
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
