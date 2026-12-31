//! Single-turn governed message execution, request-ID allocation, WAL lease/append guards,
//! and indeterminate partition recovery.

use std::collections::BTreeSet;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, RwLock};
use std::time::Instant;

use hce::{FlagCancellation, WorkBudget, WorkMeter};
use loopem::{
    AutopilotError, AutopilotKernel, SessionRequestAllocator, TurnRouteError, TurnSpendReservation,
};
#[cfg(test)]
use loup::Tick;
use loup::{
    ChatRequest, CommandId, DedupDecision, Epoch, LeaseCompletion, ModelMessage, Offset,
    PartitionCore, PartitionError, PipelineStage, PolicyVersion, RecordKind, RecoverySnapshot,
    RequestId, RouteTarget, RoutingError, RoutingPolicy, SessionId, StageTrace, StorageCommand,
    StorageCompletion, StorageError, ValidatedName,
};
use lupe::{AdmitOutcome, ExecutionStep, ExecutorError, LupeExecutor, StepVerdict};
use tokio::sync::{Mutex, mpsc};

#[cfg(test)]
use super::RoutePatch;
use super::recovery::{
    POLICY_HISTORY_GENESIS_SHA256, build_policy_history_record, fence_and_reconcile_async,
    load_policy_history, persist_policy_history, read_rehydration_window_async,
    routing_policy_from_record,
};
use super::{
    MAX_PENDING_BILLING_SESSIONS, PipelineError, PolicyHistoryRecord, RoutedOutcome,
    ServicePipeline,
};
use crate::episode_frame::{self, FrameHeader, PendingEpisode, RequestSummary};
use crate::ethos::{
    DeliberationKind, EthicalPosition, MisalignmentCategory, MisalignmentFinding,
    MisalignmentSeverity, RecordEthosDeedRequest, VirtueRow, audit_decision_text,
};
use crate::helena::NotificationEventKind;
use crate::polis::PolisGovernanceReport;
use crate::provider::{
    CompletionOptions, ProviderError, ResponseFormat, StreamDelta, ToolCall, ToolChoice,
};
use crate::storage::AsyncPartitionStorage;
use crate::verifier::{InlineVerifierSpec, RlvrVerifier};

/// Classified pre-dispatch spoor state for one turn or rollout cohort.
pub(crate) struct TurnInputSpoor {
    pub(crate) trail: wolves::Trail,
    pub(crate) rises: u32,
    /// True when a `Confidential` or higher label came from an input that Wolfgang ingress
    /// sanitization does not mask (such as `spoor_floor`, `task_group`, `options.stop`,
    /// `options.tools`, `options.tool_choice`, `options.response_format`, or a Polis charter
    /// forbidding external egress), so external providers must stay blocked even when
    /// `mask_sensitive` is enabled.
    pub(crate) require_local_for_confidential: bool,
}

/// Outcome of filtering the live [`RoutingPolicy`] against a session's `wolves::spoor` trail.
pub(crate) enum SpoorPolicyPreflight {
    /// Information-flow rules did not restrict any routes; use normal pipeline routing.
    Unrestricted,
    /// Information-flow rules filtered out external routes; use this narrowed policy.
    Filtered(RoutingPolicy),
    /// At least one route matched `route_hint` before filtering, and spoor rules removed every
    /// eligible candidate so the step must halt before provider dispatch.
    DeniedBySpoor,
}

/// Raises `raiser` with `spoor` and saturating-increments `rises` iff the trail actually moved.
pub(crate) fn record_spoor_rise(
    raiser: &mut wolves::Raiser<'_>,
    spoor: wolves::Spoor,
    rises: &mut u32,
) {
    if raiser.raise(spoor).changed() {
        *rises = rises.saturating_add(1);
    }
}

fn spoor_route_matches_hint(target: &RouteTarget, hint: Option<&ValidatedName>) -> bool {
    target.enabled
        && target.weight > 0
        && match hint {
            Some(h) => target.route_id == *h || target.model == *h,
            None => true,
        }
}

/// Builds a redacted [`PipelineError::SpoorFlowDenied`] for a turn or cohort blocked by
/// `wolves::spoor` trust-boundary routing rules.
pub(super) fn spoor_denied_error(
    trail: wolves::Spoor,
    route_hint: Option<&ValidatedName>,
) -> PipelineError {
    let conf = crate::tools::data_classification_str(trail.confidentiality());
    let detail = match route_hint {
        Some(hint) => format!(
            "route hint `{}` has no admissible local provider for {conf} data under wolves::spoor trust-boundary policy",
            hint.as_str(),
        ),
        None => format!(
            "no admissible local provider is enabled for {conf} data under wolves::spoor trust-boundary policy",
        ),
    };
    PipelineError::SpoorFlowDenied {
        trail: crate::tools::AgentSpoorSnapshot::from_spoor(trail),
        detail,
    }
}

impl ServicePipeline {
    pub(crate) fn spoor_denied_and_record(
        &self,
        surface: &'static str,
        session_id: Option<u64>,
        trail: wolves::Spoor,
        route_hint: Option<&ValidatedName>,
    ) -> PipelineError {
        let err = spoor_denied_error(trail, route_hint);
        if let PipelineError::SpoorFlowDenied {
            ref trail,
            ref detail,
        } = err
        {
            self.record_spoor_flow_denial(surface, session_id, trail.clone(), detail);
        }
        err
    }
}

/// Tracks billable dispatch progress for an active turn so both normal error paths,
/// concurrent batch retry classification, and future cancellation (`AutopilotKernelGuard::drop`)
/// settle exact spend without retaining sessions for undispatched or already-measured calls.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TurnDispatchProgress {
    /// No upstream provider attempt has started yet.
    PreDispatch,
    /// Upstream provider was invoked; exact usage is not yet confirmed or was omitted/overflowed.
    DispatchedIndeterminate,
    /// Upstream reported confirmed usage and exact representable micro-USD cost.
    Measured { tokens: u64, cost_micro_usd: u64 },
}

/// RAII lease for an auto-allocated single [`RequestId`] on a session.
///
/// Automatically releases the uncommitted allocation from `SessionRequestAllocator` on drop
/// if the request fails before reaching durable commit, preventing rejected fresh-session
/// traffic from growing allocator state. Committed IDs are promoted to `next_available` by
/// `mark_used`, so dropping after commit is a harmless no-op.
pub struct AllocatedRequestId {
    session: SessionId,
    request_id: RequestId,
    allocator: Arc<RwLock<SessionRequestAllocator>>,
}

impl AllocatedRequestId {
    /// Returns the allocated [`RequestId`].
    pub const fn id(&self) -> RequestId {
        self.request_id
    }
}

impl Drop for AllocatedRequestId {
    fn drop(&mut self) {
        if let Ok(mut alloc) = self.allocator.write() {
            alloc.release_unused_single(self.session, self.request_id);
        }
    }
}

/// RAII guard holding one pending explicit-dispatch receipt-session slot so concurrent
/// explicit post-dispatch failures cannot exceed `BilledFailureReceiptTable::max_sessions`.
struct ReceiptSessionCapacityLease {
    session: SessionId,
    table: Arc<RwLock<super::BilledFailureReceiptTable>>,
}

impl Drop for ReceiptSessionCapacityLease {
    fn drop(&mut self) {
        if let Ok(mut table) = self.table.write() {
            table.release_pending_session(self.session);
        }
    }
}

/// RAII guard installed immediately before billable provider dispatch for an ordinary
/// (non-autopilot) request (whether auto-allocated via [`AllocatedRequestId`] or submitted with
/// an explicit `request_id`). Unless explicitly disarmed on a proven pre-dispatch / non-indeterminate
/// failure or handed off to `PendingAppendDropGuard`, dropping this guard (including on
/// `UnmeasuredDispatchFailed` or task cancellation) promotes `(session, request_id)` via
/// `mark_unsettled_used` so a subsequent automatic allocation on the same session can never reuse
/// coordinates exposed after uncertain spend.
struct DispatchRequestIdGuard<'a> {
    allocator: &'a Arc<RwLock<SessionRequestAllocator>>,
    session: SessionId,
    request_id: RequestId,
    active: bool,
    reclaim_on_drop: bool,
}

impl Drop for DispatchRequestIdGuard<'_> {
    fn drop(&mut self) {
        if self.active
            && !self.reclaim_on_drop
            && let Ok(mut alloc) = self.allocator.write()
        {
            let _ = alloc.mark_unsettled_used(self.session, self.request_id);
        }
    }
}

impl ServicePipeline {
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
        let defaults = CompletionOptions::default();
        let (outcome, _) = self
            .execute_message_with_options_leased_with_spoor(
                request,
                None,
                selected_verifiers,
                &[],
                &defaults,
                None,
                None,
            )
            .await?;
        Ok(outcome)
    }

    /// Executes a routed turn with optional ad-hoc [`InlineVerifierSpec`]s and optional Polis
    /// governance thread enforcement.
    pub async fn execute_message_with_inline(
        &self,
        request: ChatRequest,
        selected_verifiers: &[ValidatedName],
        inline_verifiers: &[InlineVerifierSpec],
        polis_thread_id: Option<u64>,
    ) -> Result<(RoutedOutcome, Option<PolisGovernanceReport>), PipelineError> {
        let defaults = CompletionOptions::default();
        self.execute_message_with_options(
            request,
            selected_verifiers,
            inline_verifiers,
            &defaults,
            polis_thread_id,
        )
        .await
    }

    /// Executes a routed turn using an auto-allocated provisional [`AllocatedRequestId`] lease.
    pub async fn execute_message_leased(
        &self,
        request: ChatRequest,
        provisional_lease: &AllocatedRequestId,
        selected_verifiers: &[ValidatedName],
    ) -> Result<RoutedOutcome, PipelineError> {
        let defaults = CompletionOptions::default();
        let (outcome, _) = self
            .execute_message_with_options_leased(
                request,
                Some(provisional_lease),
                selected_verifiers,
                &[],
                &defaults,
                None,
            )
            .await?;
        Ok(outcome)
    }

    /// Executes a routed turn with full provider [`CompletionOptions`], inline RLVR verifiers,
    /// optional Polis governance, and an optional provisional [`AllocatedRequestId`] ownership proof.
    pub async fn execute_message_with_options_leased(
        &self,
        request: ChatRequest,
        provisional_lease: Option<&AllocatedRequestId>,
        selected_verifiers: &[ValidatedName],
        inline_verifiers: &[InlineVerifierSpec],
        options: &CompletionOptions,
        polis_thread_id: Option<u64>,
    ) -> Result<(RoutedOutcome, Option<PolisGovernanceReport>), PipelineError> {
        self.execute_message_with_options_leased_with_spoor(
            request,
            provisional_lease,
            selected_verifiers,
            inline_verifiers,
            options,
            polis_thread_id,
            None,
        )
        .await
    }

    /// Executes a routed turn with full provider [`CompletionOptions`], inline RLVR verifiers,
    /// optional Polis governance, an optional provisional [`AllocatedRequestId`] ownership proof,
    /// and an optional minimum `wolves::spoor` label floor.
    #[allow(clippy::too_many_arguments)]
    pub async fn execute_message_with_options_leased_with_spoor(
        &self,
        request: ChatRequest,
        provisional_lease: Option<&AllocatedRequestId>,
        selected_verifiers: &[ValidatedName],
        inline_verifiers: &[InlineVerifierSpec],
        options: &CompletionOptions,
        polis_thread_id: Option<u64>,
        spoor_floor: Option<wolves::Spoor>,
    ) -> Result<(RoutedOutcome, Option<PolisGovernanceReport>), PipelineError> {
        self.execute_message_streaming_leased_with_spoor(
            request,
            provisional_lease,
            selected_verifiers,
            inline_verifiers,
            options,
            polis_thread_id,
            spoor_floor,
            None,
        )
        .await
    }

    /// Executes a routed turn with full provider [`CompletionOptions`] (tool calling, structured
    /// JSON outputs, sampling parameters), inline RLVR verifiers, and optional Polis governance.
    pub async fn execute_message_with_options(
        &self,
        request: ChatRequest,
        selected_verifiers: &[ValidatedName],
        inline_verifiers: &[InlineVerifierSpec],
        options: &CompletionOptions,
        polis_thread_id: Option<u64>,
    ) -> Result<(RoutedOutcome, Option<PolisGovernanceReport>), PipelineError> {
        self.execute_message_streaming_leased(
            request,
            None,
            selected_verifiers,
            inline_verifiers,
            options,
            polis_thread_id,
            None,
        )
        .await
    }

    /// Executes a routed turn with optional live token-by-token upstream streaming onto `delta_tx`,
    /// followed by pre-commit RLVR verification, Wolfgang tool-argument gating, and WAL commit.
    pub async fn execute_message_streaming(
        &self,
        request: ChatRequest,
        selected_verifiers: &[ValidatedName],
        inline_verifiers: &[InlineVerifierSpec],
        options: &CompletionOptions,
        polis_thread_id: Option<u64>,
        delta_tx: Option<mpsc::Sender<StreamDelta>>,
    ) -> Result<(RoutedOutcome, Option<PolisGovernanceReport>), PipelineError> {
        self.execute_message_streaming_leased(
            request,
            None,
            selected_verifiers,
            inline_verifiers,
            options,
            polis_thread_id,
            delta_tx,
        )
        .await
    }

    /// Executes a routed turn with optional streaming AND provisional [`AllocatedRequestId`]
    /// ownership proof (rejecting conflicting explicit writers while the lease is active).
    #[allow(clippy::too_many_arguments)]
    pub async fn execute_message_streaming_leased(
        &self,
        request: ChatRequest,
        provisional_lease: Option<&AllocatedRequestId>,
        selected_verifiers: &[ValidatedName],
        inline_verifiers: &[InlineVerifierSpec],
        options: &CompletionOptions,
        polis_thread_id: Option<u64>,
        delta_tx: Option<mpsc::Sender<StreamDelta>>,
    ) -> Result<(RoutedOutcome, Option<PolisGovernanceReport>), PipelineError> {
        self.execute_message_streaming_leased_with_spoor(
            request,
            provisional_lease,
            selected_verifiers,
            inline_verifiers,
            options,
            polis_thread_id,
            None,
            delta_tx,
        )
        .await
    }

    /// Classifies turn inputs and validates Polis + `wolves::spoor` routing admissibility before
    /// provider dispatch (used by HTTP SSE streaming to fail closed with HTTP 403 before opening
    /// a stream), returning any narrowed effective [`RoutingPolicy`] snapshot for downstream
    /// timeout selection.
    pub fn preflight_message_spoor(
        &self,
        spoor_floor: Option<wolves::Spoor>,
        request: &ChatRequest,
        options: &CompletionOptions,
        polis_thread_id: Option<u64>,
    ) -> Result<Option<RoutingPolicy>, PipelineError> {
        options.validate().map_err(PipelineError::InvalidInput)?;
        let mut input_spoor = self.classify_turn_inputs(
            spoor_floor,
            &request.messages,
            request.task_group.as_ref(),
            options,
        )?;
        let governed_policy = if let Some(tid) = polis_thread_id {
            let combined_payload: String = request
                .messages
                .iter()
                .map(|m| m.content.as_str())
                .collect::<Vec<_>>()
                .join("\n");
            let (governance, policy, _verifiers, allow_external_egress) = self
                .enforce_polis_thread_policy(
                    tid,
                    &combined_payload,
                    request.route_hint.as_ref(),
                    request.max_output_tokens,
                    &[],
                )?;
            Self::apply_polis_governance_spoor(
                &mut input_spoor,
                &governance,
                allow_external_egress,
            );
            Some(policy)
        } else {
            None
        };
        let effective_policy = match self.spoor_preflight_policy_on(
            governed_policy.as_ref(),
            input_spoor.trail.current(),
            request.route_hint.as_ref(),
            input_spoor.require_local_for_confidential,
        ) {
            SpoorPolicyPreflight::Unrestricted => governed_policy,
            SpoorPolicyPreflight::Filtered(filtered) => Some(filtered),
            SpoorPolicyPreflight::DeniedBySpoor => {
                return Err(self.spoor_denied_and_record(
                    "messages",
                    Some(request.session.get()),
                    input_spoor.trail.current(),
                    request.route_hint.as_ref(),
                ));
            }
        };
        Ok(effective_policy)
    }

    fn apply_polis_governance_spoor(
        input_spoor: &mut TurnInputSpoor,
        governance: &PolisGovernanceReport,
        allow_external_egress: bool,
    ) {
        let wolves_classification = match governance.classification {
            crate::polis::DataClassification::Public => wolves::DataClassification::Public,
            crate::polis::DataClassification::Internal => wolves::DataClassification::Internal,
            crate::polis::DataClassification::Confidential => {
                wolves::DataClassification::Confidential
            }
            crate::polis::DataClassification::Restricted => wolves::DataClassification::Restricted,
        };
        let polis_label = wolves::Spoor::new(
            wolves_classification,
            wolves::Integrity::Trusted,
            wolves::SourceSet::EMPTY,
        );
        {
            let mut raiser = input_spoor.trail.raiser();
            record_spoor_rise(&mut raiser, polis_label, &mut input_spoor.rises);
        }
        if wolves_classification >= wolves::DataClassification::Confidential
            && !allow_external_egress
        {
            input_spoor.require_local_for_confidential = true;
        }
    }

    /// Executes a routed turn with optional streaming, provisional [`AllocatedRequestId`]
    /// ownership proof, optional Polis governance, and an optional `wolves::spoor` label floor.
    #[allow(clippy::too_many_arguments)]
    pub async fn execute_message_streaming_leased_with_spoor(
        &self,
        request: ChatRequest,
        provisional_lease: Option<&AllocatedRequestId>,
        selected_verifiers: &[ValidatedName],
        inline_verifiers: &[InlineVerifierSpec],
        options: &CompletionOptions,
        polis_thread_id: Option<u64>,
        spoor_floor: Option<wolves::Spoor>,
        delta_tx: Option<mpsc::Sender<StreamDelta>>,
    ) -> Result<(RoutedOutcome, Option<PolisGovernanceReport>), PipelineError> {
        options.validate().map_err(PipelineError::InvalidInput)?;
        let compiled_inline = compile_inline_verifiers(inline_verifiers)?;
        let mut input_spoor = self.classify_turn_inputs(
            spoor_floor,
            &request.messages,
            request.task_group.as_ref(),
            options,
        )?;
        if let Some(tid) = polis_thread_id {
            let combined_payload: String = request
                .messages
                .iter()
                .map(|m| m.content.as_str())
                .collect::<Vec<_>>()
                .join("\n");
            let (governance, governed_policy, merged_verifiers, allow_external_egress) = self
                .enforce_polis_thread_policy(
                    tid,
                    &combined_payload,
                    request.route_hint.as_ref(),
                    request.max_output_tokens,
                    selected_verifiers,
                )?;
            Self::apply_polis_governance_spoor(
                &mut input_spoor,
                &governance,
                allow_external_egress,
            );
            let effective_policy = match self.spoor_preflight_policy_on(
                Some(&governed_policy),
                input_spoor.trail.current(),
                request.route_hint.as_ref(),
                input_spoor.require_local_for_confidential,
            ) {
                SpoorPolicyPreflight::Unrestricted => governed_policy,
                SpoorPolicyPreflight::Filtered(filtered) => filtered,
                SpoorPolicyPreflight::DeniedBySpoor => {
                    return Err(self.spoor_denied_and_record(
                        "messages",
                        Some(request.session.get()),
                        input_spoor.trail.current(),
                        request.route_hint.as_ref(),
                    ));
                }
            };
            let initial_spoor = (input_spoor.trail.current(), input_spoor.rises);
            let (mut outcome, _) = self
                .execute_message_with_lease_tracked(
                    request,
                    &merged_verifiers,
                    &compiled_inline,
                    options,
                    delta_tx,
                    None,
                    None,
                    None,
                    Some(&effective_policy),
                    None,
                    None,
                    None,
                    provisional_lease,
                    Some(initial_spoor),
                )
                .await?;
            self.finalize_turn_spoor(input_spoor.trail, input_spoor.rises, &mut outcome);
            Ok((outcome, Some(governance)))
        } else {
            let spoor_policy = match self.spoor_preflight_policy_on(
                None,
                input_spoor.trail.current(),
                request.route_hint.as_ref(),
                input_spoor.require_local_for_confidential,
            ) {
                SpoorPolicyPreflight::Unrestricted => None,
                SpoorPolicyPreflight::Filtered(filtered) => Some(filtered),
                SpoorPolicyPreflight::DeniedBySpoor => {
                    return Err(self.spoor_denied_and_record(
                        "messages",
                        Some(request.session.get()),
                        input_spoor.trail.current(),
                        request.route_hint.as_ref(),
                    ));
                }
            };
            let initial_spoor = (input_spoor.trail.current(), input_spoor.rises);
            let (mut outcome, _) = self
                .execute_message_with_lease_tracked(
                    request,
                    selected_verifiers,
                    &compiled_inline,
                    options,
                    delta_tx,
                    None,
                    None,
                    None,
                    spoor_policy.as_ref(),
                    None,
                    None,
                    None,
                    provisional_lease,
                    Some(initial_spoor),
                )
                .await?;
            self.finalize_turn_spoor(input_spoor.trail, input_spoor.rises, &mut outcome);
            Ok((outcome, None))
        }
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
        let defaults = CompletionOptions::default();
        let (outcome, governance) = self
            .execute_message_with_options_leased_with_spoor(
                request,
                None,
                selected_verifiers,
                &[],
                &defaults,
                Some(polis_thread_id),
                None,
            )
            .await?;
        let report = governance.ok_or_else(|| {
            PipelineError::Internal("polis governance report missing for governed turn".into())
        })?;
        Ok((outcome, report))
    }

    /// Normalizes an optional caller route or model hint without eagerly collapsing a shared
    /// model name to the first matching `route_id`.
    ///
    /// Preserving model-only hints allows downstream `wolves::spoor` preflight and
    /// `AutopilotKernel::select_turn_route` to select an admissible local route serving the same
    /// model when an earlier external route is filtered out, while retaining explicit route-ID
    /// pinning and `"auto"` / `"default"` handling.
    pub fn normalize_route_hint(hint: &str) -> Result<Option<ValidatedName>, PipelineError> {
        let trimmed = hint.trim();
        if trimmed.is_empty()
            || trimmed.eq_ignore_ascii_case("auto")
            || trimmed.eq_ignore_ascii_case("default")
        {
            return Ok(None);
        }
        ValidatedName::new(trimmed.to_owned())
            .map(Some)
            .map_err(|e| PipelineError::InvalidInput(e.to_string()))
    }

    /// Computes the aggregate pre-masking `wolves::spoor` label over a raw provider completion
    /// (both assistant text and every structured tool call, reconciling `raw_arguments` against
    /// decoded `arguments` fail-closed).
    fn label_completion_for_spoor(&self, content: &str, tool_calls: &[ToolCall]) -> wolves::Spoor {
        let fail_closed = wolves::Spoor::new(
            wolves::DataClassification::Restricted,
            wolves::Integrity::Untrusted,
            wolves::SourceSet::EMPTY,
        );
        if content.is_empty() && tool_calls.is_empty() {
            return wolves::Spoor::PRISTINE;
        }
        let Ok(spoor_insp) = self.build_spoor_inspector() else {
            return fail_closed;
        };
        let mut acc = if content.is_empty() {
            wolves::Spoor::PRISTINE
        } else {
            let mut text_spoor = crate::tools::label_text_for_spoor(content, &spoor_insp);
            // If plain assistant text carries a `{"tool_calls": ...}` envelope that replay will
            // decode into structured tool calls, also scan the JSON-decoded value (bounded by
            // `max_scan_bytes`) so Unicode-escaped secrets cannot evade classification.
            if tool_calls.is_empty() && content.trim_start().starts_with("{\"tool_calls\":") {
                if content.len() > spoor_insp.config().max_scan_bytes {
                    text_spoor = text_spoor.join(fail_closed);
                } else if let Ok(parsed) = serde_json::from_str::<serde_json::Value>(content) {
                    text_spoor = text_spoor.join(crate::tools::label_json_value_for_spoor(
                        &parsed,
                        &spoor_insp,
                    ));
                }
            }
            text_spoor
        };
        for call in tool_calls {
            acc = acc.join(crate::tools::label_text_for_spoor(&call.id, &spoor_insp));
            acc = acc.join(crate::tools::label_text_for_spoor(&call.name, &spoor_insp));
            acc = acc.join(crate::tools::label_json_value_for_spoor(
                &call.arguments,
                &spoor_insp,
            ));
            if !call.raw_arguments.trim().is_empty() {
                // Always classify raw argument text alongside decoded JSON so overwritten
                // duplicate keys cannot hide a credential, and enforce the byte ceiling before
                // parsing so oversized raw JSON is never deserialized.
                acc = acc.join(crate::tools::label_text_for_spoor(
                    &call.raw_arguments,
                    &spoor_insp,
                ));
                if call.raw_arguments.len() > spoor_insp.config().max_scan_bytes {
                    acc = acc.join(fail_closed);
                } else {
                    match serde_json::from_str::<serde_json::Value>(&call.raw_arguments) {
                        Ok(parsed_raw) if parsed_raw == call.arguments => {}
                        Ok(parsed_raw) => {
                            acc = acc.join(crate::tools::label_json_value_for_spoor(
                                &parsed_raw,
                                &spoor_insp,
                            ));
                            acc = acc.join(fail_closed);
                        }
                        Err(_) => {
                            acc = acc.join(fail_closed);
                        }
                    }
                }
            }
        }
        acc
    }

    /// Builds the `wolves::spoor` classification inspector at least as strict as
    /// [`crate::wolfgang::WolfgangConfig::audit_preset`], ensuring sensitive spans, prompt
    /// injections, and exploits are always classified even when gateway masking is disabled.
    pub(super) fn build_spoor_inspector(
        &self,
    ) -> Result<crate::wolfgang::WolfgangInspector, PipelineError> {
        let spoor_cfg = match &self.wolfgang {
            Some(inspector) => inspector
                .config()
                .strictest(&crate::wolfgang::WolfgangConfig::audit_preset()),
            None => crate::wolfgang::WolfgangConfig::audit_preset(),
        };
        crate::wolfgang::WolfgangInspector::new(spoor_cfg)
            .map_err(|err| PipelineError::InvalidInput(format!("invalid spoor inspector: {err}")))
    }

    /// Classifies an optional ambient floor, conversation messages, task group, and provider
    /// completion options into a monotonic `wolves::Trail`, tracking whether any unmaskable
    /// outbound input carries `Confidential` or higher sensitivity.
    pub(crate) fn classify_turn_inputs(
        &self,
        spoor_floor: Option<wolves::Spoor>,
        messages: &[ModelMessage],
        task_group: Option<&ValidatedName>,
        options: &CompletionOptions,
    ) -> Result<TurnInputSpoor, PipelineError> {
        let spoor_insp = self.build_spoor_inspector()?;
        let floor = spoor_floor.unwrap_or(wolves::Spoor::PRISTINE);
        let mut trail = wolves::Trail::new(floor);
        let mut rises = 0u32;
        let mut require_local_for_confidential =
            floor.confidentiality() >= wolves::DataClassification::Confidential;
        {
            let mut raiser = trail.raiser();
            for msg in messages {
                record_spoor_rise(
                    &mut raiser,
                    crate::tools::label_text_for_spoor(&msg.content, &spoor_insp),
                    &mut rises,
                );
            }
            let mut observe_unmaskable = |label: wolves::Spoor| {
                if label.confidentiality() >= wolves::DataClassification::Confidential {
                    require_local_for_confidential = true;
                }
                record_spoor_rise(&mut raiser, label, &mut rises);
            };
            if let Some(tg) = task_group {
                observe_unmaskable(crate::tools::label_text_for_spoor(tg.as_str(), &spoor_insp));
            }
            for stop in &options.stop {
                observe_unmaskable(crate::tools::label_text_for_spoor(stop, &spoor_insp));
            }
            for tool in &options.tools {
                observe_unmaskable(crate::tools::label_text_for_spoor(&tool.name, &spoor_insp));
                if let Some(desc) = &tool.description {
                    observe_unmaskable(crate::tools::label_text_for_spoor(desc, &spoor_insp));
                }
                observe_unmaskable(crate::tools::label_json_value_for_spoor(
                    &tool.parameters,
                    &spoor_insp,
                ));
            }
            if let Some(ToolChoice::Tool { name }) = &options.tool_choice {
                observe_unmaskable(crate::tools::label_text_for_spoor(name, &spoor_insp));
            }
            if let Some(ResponseFormat::JsonSchema { name, schema, .. }) = &options.response_format
            {
                observe_unmaskable(crate::tools::label_text_for_spoor(name, &spoor_insp));
                observe_unmaskable(crate::tools::label_json_value_for_spoor(
                    schema,
                    &spoor_insp,
                ));
            }
        }
        Ok(TurnInputSpoor {
            trail,
            rises,
            require_local_for_confidential,
        })
    }

    /// Returns `(completion_spoor, verifier_spoor)` for `outcome`.
    ///
    /// For fresh executions, returns the pre-masking completion label (assistant text plus all
    /// structured tool calls) and pre-masking verifier label. For deduplicated replays, joins the
    /// durably cached pre-masking provenance (failing closed to `(Restricted, Untrusted)` when
    /// provenance is absent) with live classification of the reconstructed replay content,
    /// decoded tool calls, and verifier diagnostics so neither masking nor JSON decoding can
    /// understate sensitivity.
    pub(super) fn outcome_completion_and_verifier_spoor(
        &self,
        outcome: &RoutedOutcome,
    ) -> (wolves::Spoor, wolves::Spoor) {
        if !outcome.deduplicated {
            return (outcome.raw_completion_spoor, outcome.raw_verifier_spoor);
        }
        let fail_closed = wolves::Spoor::new(
            wolves::DataClassification::Restricted,
            wolves::Integrity::Untrusted,
            wolves::SourceSet::EMPTY,
        );
        let cached = outcome
            .cached_spoor
            .as_ref()
            .and_then(|prov| prov.trail.to_spoor())
            .unwrap_or(fail_closed);
        let reconstructed_completion =
            self.label_completion_for_spoor(&outcome.episode.response.content, &outcome.tool_calls);
        let reconstructed_task_group = match &outcome.episode.task_group {
            Some(tg) => match self.build_spoor_inspector() {
                Ok(spoor_insp) => crate::tools::label_text_for_spoor(tg.as_str(), &spoor_insp),
                Err(_) => fail_closed,
            },
            None => wolves::Spoor::PRISTINE,
        };
        let reconstructed_verifier = if outcome.episode.verifiers.is_empty() {
            wolves::Spoor::PRISTINE
        } else if let Ok(spoor_insp) = self.build_spoor_inspector() {
            let mut acc = wolves::Spoor::PRISTINE;
            for sig in &outcome.episode.verifiers {
                acc = acc.join(crate::tools::label_text_for_spoor(
                    sig.verifier_id.as_str(),
                    &spoor_insp,
                ));
                acc = acc.join(crate::tools::label_text_for_spoor(&sig.detail, &spoor_insp));
            }
            acc
        } else {
            fail_closed
        };
        (
            cached
                .join(reconstructed_completion)
                .join(reconstructed_task_group),
            reconstructed_verifier,
        )
    }

    fn finalize_turn_spoor(
        &self,
        mut trail: wolves::Trail,
        mut rises: u32,
        outcome: &mut RoutedOutcome,
    ) {
        let (completion_spoor, verifier_spoor) =
            self.outcome_completion_and_verifier_spoor(outcome);
        {
            let mut raiser = trail.raiser();
            record_spoor_rise(&mut raiser, completion_spoor, &mut rises);
            record_spoor_rise(&mut raiser, verifier_spoor, &mut rises);
        }
        if outcome.deduplicated
            && let Some(ref prov) = outcome.cached_spoor
        {
            rises = rises.max(prov.rises);
        }
        outcome.spoor_trail = crate::tools::AgentSpoorSnapshot::from_spoor(trail.current());
        outcome.spoor_rises = rises;
    }

    /// Derives a routing policy filtered to providers whose trust-boundary [`wolves::Reach`]
    /// admits the session's current `wolves::spoor` trail, preserving normal model-hint and
    /// unknown-hint routing semantics whenever information-flow filtering is not what removed
    /// eligible routes.
    ///
    /// Whenever external routing is forbidden, this always returns an immutable external-disabled
    /// policy snapshot (or `DeniedBySpoor`), never `Unrestricted`, so concurrent `update_route` or
    /// `add_route` mutations cannot introduce or re-enable an external target after preflight.
    pub(super) fn spoor_preflight_policy(
        &self,
        trail: wolves::Spoor,
        route_hint: Option<&ValidatedName>,
    ) -> SpoorPolicyPreflight {
        self.spoor_preflight_policy_on(None, trail, route_hint, false)
    }

    /// Like [`Self::spoor_preflight_policy`], but filters an explicit caller-supplied
    /// `base_policy` snapshot (such as a Polis-governed or version-pinned rollout policy) when
    /// provided. When `require_local_for_confidential` is true, `Confidential` labels also block
    /// external routes even when Wolfgang ingress masking is enabled (protecting unmaskable
    /// outbound options, ambient floors, or Polis non-egress threads).
    pub(crate) fn is_external_provider(&self, provider: &str) -> bool {
        self.providers.provider_reach(provider) == wolves::Reach::External
    }

    pub(crate) fn spoor_blocks_external(
        &self,
        trail: wolves::Spoor,
        require_local_for_confidential: bool,
    ) -> bool {
        let masking_enabled = self
            .wolfgang
            .as_ref()
            .is_some_and(|inspector| inspector.config().mask_sensitive);
        let conf = trail.confidentiality();
        conf == wolves::DataClassification::Restricted
            || (conf == wolves::DataClassification::Confidential
                && (!masking_enabled || require_local_for_confidential))
    }

    pub(crate) fn policy_with_external_disabled(&self, base: &RoutingPolicy) -> RoutingPolicy {
        let mut filtered = base.clone();
        for target in &mut filtered.targets {
            if self.is_external_provider(target.provider.as_str()) {
                target.enabled = false;
            }
        }
        filtered
    }

    pub(crate) fn spoor_preflight_policy_on(
        &self,
        base_policy: Option<&RoutingPolicy>,
        trail: wolves::Spoor,
        route_hint: Option<&ValidatedName>,
        require_local_for_confidential: bool,
    ) -> SpoorPolicyPreflight {
        if !self.spoor_blocks_external(trail, require_local_for_confidential) {
            return SpoorPolicyPreflight::Unrestricted;
        }

        let mut filtered = base_policy
            .cloned()
            .unwrap_or_else(|| self.policy.read().expect("policy lock").clone());
        let had_matching_before = filtered
            .targets
            .iter()
            .any(|t| spoor_route_matches_hint(t, route_hint));

        for target in &mut filtered.targets {
            if self.providers.provider_reach(target.provider.as_str()) == wolves::Reach::External {
                target.enabled = false;
            }
        }
        if !had_matching_before {
            // Preserve normal `NoEligibleRoute` / unknown-hint error semantics using the
            // external-disabled immutable snapshot so concurrent policy mutations cannot leak data.
            return SpoorPolicyPreflight::Filtered(filtered);
        }
        let has_admissible_after = filtered
            .targets
            .iter()
            .any(|t| spoor_route_matches_hint(t, route_hint));
        if has_admissible_after {
            SpoorPolicyPreflight::Filtered(filtered)
        } else {
            SpoorPolicyPreflight::DeniedBySpoor
        }
    }

    /// Executes one sequentially orchestrated step with automatic dispatch-progress tracking,
    /// converting any post-dispatch failure (including on the very first step) or any failure
    /// after prior committed episodes / side effects into a non-retryable `BatchPartialFailure`
    /// carrying all measured or unsettled billing receipts.
    #[allow(clippy::too_many_arguments)]
    pub(super) async fn execute_sequential_step(
        &self,
        request: ChatRequest,
        selected_verifiers: &[ValidatedName],
        inline_verifiers: &[Arc<dyn RlvrVerifier>],
        options: &CompletionOptions,
        policy_override: Option<&RoutingPolicy>,
        provisional_lease: Option<&AllocatedRequestId>,
        episodes_committed: usize,
        prior_side_effects: bool,
        initial_turn_spoor: Option<(wolves::Spoor, u32)>,
    ) -> Result<RoutedOutcome, PipelineError> {
        let session = request.session;
        let request_id = request.request_id;
        let progress = std::sync::Mutex::new(TurnDispatchProgress::PreDispatch);
        match self
            .execute_message_with_lease_tracked(
                request,
                selected_verifiers,
                inline_verifiers,
                options,
                None,
                None,
                None,
                None,
                policy_override,
                None,
                Some(&progress),
                None,
                provisional_lease,
                initial_turn_spoor,
            )
            .await
        {
            Ok((outcome, _)) => Ok(outcome),
            Err(err) => {
                let captured = progress
                    .lock()
                    .map(|g| *g)
                    .unwrap_or(TurnDispatchProgress::DispatchedIndeterminate);
                Err(PipelineError::from_sequential_step_failure(
                    episodes_committed,
                    prior_side_effects,
                    session,
                    request_id,
                    captured,
                    err,
                ))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) async fn execute_message_with_lease_tracked(
        &self,
        request: ChatRequest,
        selected_verifiers: &[ValidatedName],
        inline_verifiers: &[Arc<dyn RlvrVerifier>],
        options: &CompletionOptions,
        delta_tx: Option<mpsc::Sender<StreamDelta>>,
        lease: Option<loup::LeaseToken>,
        max_total_turn_tokens: Option<u64>,
        min_run_offset: Option<Offset>,
        policy_override: Option<&RoutingPolicy>,
        cancel_flag: Option<&AtomicBool>,
        post_dispatch_usage: Option<&std::sync::Mutex<TurnDispatchProgress>>,
        post_dispatch_spoor: Option<&std::sync::Mutex<wolves::Spoor>>,
        provisional_lease: Option<&AllocatedRequestId>,
        initial_turn_spoor: Option<(wolves::Spoor, u32)>,
    ) -> Result<(RoutedOutcome, Option<TurnSpendReservation>), PipelineError> {
        let mut stages = Vec::with_capacity(6);
        let t_ingress = Instant::now();
        if !self.policy_synced.load(Ordering::Acquire) {
            return Err(PipelineError::Internal(
                "routing policy is out of sync with durable policy history; recover leadership before dispatching"
                    .into(),
            ));
        }
        let key = (request.session, request.request_id);

        // Stage 1: Atomically serialize external writers against any active autopilot reservation
        // OR provisional single-request allocation on this `(session, request_id)` AND claim the
        // in-flight key in one critical section (lock order: `request_allocator` ->
        // `in_flight_requests`). Explicit ordinary capacity reservation runs AFTER durable dedup
        // replay so cached replays on committed sessions still succeed when unsettled capacity is
        // full, while any new dispatch reserves capacity atomically before provider execution.
        let is_ordinary = lease.is_none();
        let is_explicit_ordinary = is_ordinary && provisional_lease.is_none();
        {
            let alloc = self
                .request_allocator
                .read()
                .expect("request allocator lock");
            if let Some(max_retired_session) = alloc.retired_unsettled_floor()
                && request.session.get() <= max_retired_session.get()
            {
                return Err(PipelineError::Partition(
                    PartitionError::SessionBelowDedupFloor {
                        session: request.session,
                        max_retired_session,
                    },
                ));
            }
            if lease.is_none() && alloc.has_active_reservation(request.session) {
                return Err(PipelineError::Autopilot(
                    AutopilotError::SessionReservationActive {
                        partition: self.config.partition.partition,
                        session: request.session,
                    },
                ));
            }
            if let Some(p) = provisional_lease
                && (!Arc::ptr_eq(&p.allocator, &self.request_allocator)
                    || p.session != request.session
                    || p.request_id != request.request_id
                    || !alloc.is_provisional_single(request.session, request.request_id))
            {
                return Err(PipelineError::InvalidInput(
                    "invalid, foreign, or inactive provisional request lease".into(),
                ));
            }
            let owns_provisional = provisional_lease.is_some();
            if lease.is_none()
                && alloc.is_provisional_single(request.session, request.request_id)
                && !owns_provisional
            {
                return Err(PipelineError::DuplicateInFlight {
                    session: request.session,
                    request_id: request.request_id,
                });
            }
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
        if let Some(outcome) = self
            .check_dedup_outcome(key, min_run_offset, provisional_lease.is_some(), lease)
            .await?
        {
            if let Some(ref tx) = delta_tx
                && outcome.tool_calls.is_empty()
                && !outcome.episode.response.content.is_empty()
            {
                let _ = tx
                    .send(StreamDelta::Text(outcome.episode.response.content.clone()))
                    .await;
            }
            return Ok((outcome, None));
        }
        // Durable cached replay (above) takes precedence when recovery confirmed a commit; when no
        // durable episode exists, replay any retained explicit billed-failure receipt or reject
        // unresolved coordinates so repeated Idempotency-Key retries never duplicate provider spend.
        if lease.is_none()
            && let Some(lookup) = self
                .billed_failure_receipts
                .read()
                .expect("billed failure receipts lock")
                .lookup(&key)
        {
            return match lookup {
                super::BilledFailureLookup::Exact(receipt) => {
                    Err(PipelineError::BilledDispatchFailed {
                        session: request.session,
                        request_id: request.request_id,
                        billed_tokens: receipt.billed_tokens,
                        billed_cost_micro_usd: receipt.billed_cost_micro_usd,
                        session_total_tokens_exact: u128::from(receipt.billed_tokens),
                        session_total_cost_micro_usd_exact: u128::from(
                            receipt.billed_cost_micro_usd,
                        ),
                        detail: receipt.detail,
                    })
                }
                super::BilledFailureLookup::Compacted { compacted_through } => {
                    Err(PipelineError::FailureReceiptCompacted {
                        session: request.session,
                        request_id: request.request_id,
                        compacted_through,
                    })
                }
            };
        }
        if lease.is_none()
            && let Some(status) = self
                .request_allocator
                .read()
                .expect("request allocator lock")
                .unresolved_request_status(request.session, request.request_id)
        {
            return match status {
                loopem::UnresolvedRequestStatus::Exact => {
                    Err(PipelineError::UnmeasuredDispatchFailed {
                        session: request.session,
                        request_id: request.request_id,
                        detail: format!(
                            "request coordinate ({}, {}) previously ended with unresolved post-dispatch spend; refusing duplicate redispatch until reconciled or retired",
                            request.session.get(),
                            request.request_id.get()
                        ),
                    })
                }
                loopem::UnresolvedRequestStatus::Compacted { compacted_through } => {
                    Err(PipelineError::FailureReceiptCompacted {
                        session: request.session,
                        request_id: request.request_id,
                        compacted_through,
                    })
                }
            };
        }
        // Reserve bounded failure-receipt capacity for every new ordinary dispatch (both explicit
        // and automatically allocated) BEFORE running ingress, routing, or upstream dispatch so
        // concurrent post-dispatch measured failures cannot exceed `max_sessions` and never lose
        // their billing receipt or allow coordinate reuse.
        let (_explicit_capacity_lease, _receipt_capacity_lease) = if is_explicit_ordinary {
            let mut alloc = self
                .request_allocator
                .write()
                .expect("request allocator lock");
            if let Some(max_retired_session) = alloc.retired_unsettled_floor()
                && request.session.get() <= max_retired_session.get()
            {
                return Err(PipelineError::Partition(
                    PartitionError::SessionBelowDedupFloor {
                        session: request.session,
                        max_retired_session,
                    },
                ));
            }
            if alloc.has_active_reservation(request.session) {
                return Err(PipelineError::Autopilot(
                    AutopilotError::SessionReservationActive {
                        partition: self.config.partition.partition,
                        session: request.session,
                    },
                ));
            }
            self.check_allocator_admission_locked(&alloc, request.session)?;
            // Atomically reserve a receipt-session capacity slot (counting retained + pending
            // sessions together) so concurrent ordinary post-dispatch failures cannot exceed
            // `max_sessions`. Lock order: `request_allocator` -> `billed_failure_receipts`.
            {
                let mut receipts = self
                    .billed_failure_receipts
                    .write()
                    .expect("billed failure receipts lock");
                if let Some(max_retired_session) = receipts.retired_floor()
                    && request.session.get() <= max_retired_session.get()
                {
                    return Err(PipelineError::Partition(
                        PartitionError::SessionBelowDedupFloor {
                            session: request.session,
                            max_retired_session,
                        },
                    ));
                }
                if let Err((active, limit)) = receipts.try_reserve_session(request.session) {
                    return Err(PipelineError::UnsettledSessionCapacityReached { active, limit });
                }
            }
            let receipt_lease = ReceiptSessionCapacityLease {
                session: request.session,
                table: Arc::clone(&self.billed_failure_receipts),
            };
            if let Err(err) = alloc.reserve_explicit_single(request.session, request.request_id) {
                drop(alloc);
                drop(receipt_lease);
                return Err(err.into());
            }
            (
                Some(AllocatedRequestId {
                    session: request.session,
                    request_id: request.request_id,
                    allocator: Arc::clone(&self.request_allocator),
                }),
                Some(receipt_lease),
            )
        } else if is_ordinary {
            {
                let mut receipts = self
                    .billed_failure_receipts
                    .write()
                    .expect("billed failure receipts lock");
                if let Some(max_retired_session) = receipts.retired_floor()
                    && request.session.get() <= max_retired_session.get()
                {
                    return Err(PipelineError::Partition(
                        PartitionError::SessionBelowDedupFloor {
                            session: request.session,
                            max_retired_session,
                        },
                    ));
                }
                if let Err((active, limit)) = receipts.try_reserve_session(request.session) {
                    return Err(PipelineError::UnsettledSessionCapacityReached { active, limit });
                }
            }
            (
                None,
                Some(ReceiptSessionCapacityLease {
                    session: request.session,
                    table: Arc::clone(&self.billed_failure_receipts),
                }),
            )
        } else {
            (None, None)
        };
        let mut request = request;
        if let Some(inspector) = &self.wolfgang {
            let report = inspector.inspect_and_sanitize_messages(&mut request.messages);
            if report.blocked {
                self.record_wolfgang_ingress_block(
                    request.session,
                    Some(request.request_id),
                    "wolfgang:ingress",
                    &report,
                );
                return Err(PipelineError::SecurityBlocked(report));
            }
            if !report.findings.is_empty() || !report.redactions.is_empty() {
                tracing::info!(
                    target: "lupum::pipeline::core",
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
        let classify_no_eligible_route = |policy: &RoutingPolicy,
                                          req: &ChatRequest|
         -> PipelineError {
            if let Some(hint) = req.route_hint.as_ref() {
                let matching: Vec<&RouteTarget> = policy
                    .targets
                    .iter()
                    .filter(|t| &t.route_id == hint || &t.model == hint)
                    .collect();
                if matching.is_empty() {
                    let safe_hint = crate::wolfgang::mask_baseline_secrets(hint.as_str());
                    return PipelineError::InvalidInput(format!(
                        "unknown route_hint `{safe_hint}`"
                    ));
                }
                if matching.iter().any(|t| t.enabled && t.weight > 0) {
                    let safe_hint = crate::wolfgang::mask_baseline_secrets(hint.as_str());
                    return PipelineError::InvalidInput(format!(
                        "no route matching `{safe_hint}` satisfies request context or cost constraints"
                    ));
                }
            } else if policy.targets.iter().any(|t| t.enabled && t.weight > 0) {
                return PipelineError::InvalidInput(
                    "no enabled route satisfies request context or cost constraints".into(),
                );
            }
            PipelineError::Routing(RoutingError::NoEligibleRoute)
        };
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
                )
                .map_err(|err| match err {
                    TurnRouteError::NoEligibleRoute => {
                        classify_no_eligible_route(override_policy, &request)
                    }
                    other => PipelineError::TurnRouting(other),
                })?
            } else {
                let guard = self.policy.read().expect("policy lock");
                AutopilotKernel::select_turn_route(
                    self.config.partition.partition,
                    &guard,
                    remaining_budget,
                    &request,
                    |_, msgs| RoutingPolicy::byte_level_token_upper_bound(msgs, 16, 16),
                )
                .map_err(|err| match err {
                    TurnRouteError::NoEligibleRoute => classify_no_eligible_route(&guard, &request),
                    other => PipelineError::TurnRouting(other),
                })?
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
            let base_policy = match policy_override {
                Some(override_policy) => override_policy.clone(),
                None => self.policy.read().expect("policy lock").clone(),
            };
            let effective_policy =
                self.circuit_filtered_policy_from(&base_policy, request.route_hint.is_none());
            let decision = effective_policy
                .select_with_bounds(&request, |_, msgs| {
                    RoutingPolicy::byte_level_token_upper_bound(msgs, 16, 16)
                })
                .map_err(|err| match err {
                    RoutingError::NoEligibleRoute => {
                        // If an eligible route exists in the unfiltered policy, failure was
                        // caused by open circuit breakers -> transient retryable 503.
                        if base_policy
                            .select_with_bounds(&request, |_, msgs| {
                                RoutingPolicy::byte_level_token_upper_bound(msgs, 16, 16)
                            })
                            .is_ok()
                        {
                            PipelineError::Routing(RoutingError::NoEligibleRoute)
                        } else {
                            classify_no_eligible_route(&base_policy, &request)
                        }
                    }
                    other => PipelineError::Routing(other),
                })?;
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
        let resolved_verifiers = if selected_verifiers.is_empty() && !inline_verifiers.is_empty() {
            Vec::new()
        } else {
            self.verifiers.resolved_ids(selected_verifiers)
        };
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
        for inline in inline_verifiers {
            plan_steps.push(ExecutionStep::VerifyCheck {
                verifier_id: inline.id().clone(),
                read_words: 1,
            });
        }
        // Pre-verify that the full known plan (model turn + all verifier checks) fits within
        // the request's WorkBudget before dispatching any billable upstream provider call.
        preflight_plan_budget(&plan_steps, self.config.per_request_work_budget)?;
        let default_cancel = AtomicBool::new(false);
        let cancel_token = FlagCancellation::new(cancel_flag.unwrap_or(&default_cancel));
        let mut executor = LupeExecutor::new(
            plan_steps,
            self.config.per_request_work_budget,
            LupeExecutor::DEFAULT_MAX_STEPS,
        )?;
        match executor.admit_next(&cancel_token)? {
            AdmitOutcome::Ready { step_index, .. } => {
                // Verify at least one candidate route resolves to a registered provider BEFORE
                // marking spend as potentially indeterminate. Missing-provider misconfigurations
                // perform zero upstream calls and must settle cleanly as `PreDispatch` (NoSpend).
                let primary_registered = self
                    .providers
                    .get(primary_target.provider.as_str())
                    .is_some();
                let any_fallback_registered = fallbacks
                    .iter()
                    .any(|fb| self.providers.get(fb.provider.as_str()).is_some());
                if !primary_registered && !any_fallback_registered {
                    return Err(PipelineError::Provider(ProviderError::UnknownProvider(
                        primary_target.provider.as_str().to_owned(),
                    )));
                }
                if let Some(progress) = post_dispatch_usage
                    && let Ok(mut guard) = progress.lock()
                {
                    *guard = TurnDispatchProgress::DispatchedIndeterminate;
                }
                let mut provisional_dispatch_guard = DispatchRequestIdGuard {
                    allocator: &self.request_allocator,
                    session: request.session,
                    request_id: request.request_id,
                    active: lease.is_none(),
                    reclaim_on_drop: false,
                };
                let (used_target, completion, prior_dispatched_failure) = if let Some(user_tx) =
                    delta_tx
                {
                    let stream_timeout = std::iter::once(&primary_target)
                        .chain(fallbacks.iter())
                        .filter_map(|t| self.providers.get(t.provider.as_str()))
                        .map(|p| p.stream_timeout())
                        .fold(
                            std::time::Duration::ZERO,
                            std::time::Duration::saturating_add,
                        )
                        .max(std::time::Duration::from_millis(50));
                    let stream_deadline = tokio::time::Instant::now() + stream_timeout;
                    let (raw_tx, mut raw_rx) = mpsc::channel::<StreamDelta>(64);
                    let wolfgang_clone = self.wolfgang.clone();
                    let mut sanitizer = tokio::spawn(async move {
                        let mut stream_sanitizer = StreamingResponseSanitizer::new(wolfgang_clone);
                        while let Some(delta) = raw_rx.recv().await {
                            // Forward text chunks live (scrubbing secrets across chunk boundaries
                            // when Wolfgang response masking is active); hold tool_calls until
                            // after Wolfgang's fail-closed tool-arg guard.
                            if let StreamDelta::Text(text) = delta
                                && let Some(emitted) = stream_sanitizer.push(&text)
                                && !emitted.is_empty()
                            {
                                match tokio::time::timeout_at(
                                    stream_deadline,
                                    user_tx.send(StreamDelta::Text(emitted)),
                                )
                                .await
                                {
                                    Ok(Ok(())) => {}
                                    Ok(Err(_)) | Err(_) => return false,
                                }
                            }
                        }
                        if let Some(tail) = stream_sanitizer.finish()
                            && !tail.is_empty()
                        {
                            match tokio::time::timeout_at(
                                stream_deadline,
                                user_tx.send(StreamDelta::Text(tail)),
                            )
                            .await
                            {
                                Ok(Ok(())) => {}
                                Ok(Err(_)) | Err(_) => return false,
                            }
                        }
                        true
                    });
                    let (mut res, attempts) = self
                        .providers
                        .complete_with_fallback_streaming_traced(
                            &primary_target,
                            &fallbacks,
                            &request,
                            options,
                            raw_tx,
                        )
                        .await;
                    if res.is_err() {
                        sanitizer.abort();
                        let _ = sanitizer.await;
                    } else {
                        let timed_out_or_closed =
                            match tokio::time::timeout_at(stream_deadline, &mut sanitizer).await {
                                Ok(Ok(true)) => false,
                                Ok(Ok(false)) | Ok(Err(_)) => true,
                                Err(_) => {
                                    sanitizer.abort();
                                    let _ = sanitizer.await;
                                    true
                                }
                            };
                        if timed_out_or_closed && let Ok((target, comp)) = res {
                            res = Err(ProviderError::StreamDeliveryFailed {
                                provider: target.provider.as_str().to_owned(),
                                detail: "streaming consumer stalled or closed before all response deltas were delivered"
                                    .to_owned(),
                                usage: comp.response.usage,
                                usage_measured: comp.usage_measured,
                            });
                        }
                    }
                    self.record_circuit_attempts(&attempts);
                    let prior_failed = attempts
                        .iter()
                        .take(attempts.len().saturating_sub(1))
                        .any(|a| !a.succeeded && a.dispatched_provider);
                    match res {
                        Ok((target, comp)) => (target, comp, prior_failed),
                        Err(ProviderError::StreamDeliveryFailed {
                            provider,
                            detail,
                            usage,
                            usage_measured,
                        }) => {
                            let used_target = attempts
                                .last()
                                .and_then(|last| {
                                    std::iter::once(&primary_target)
                                        .chain(fallbacks.iter())
                                        .find(|t| t.route_id.as_str() == last.route_id)
                                })
                                .unwrap_or(&primary_target);
                            let any_prior_indeterminate = attempts
                                .iter()
                                .take(attempts.len().saturating_sub(1))
                                .any(|a| !a.succeeded && a.indeterminate_spend);
                            let receipt_detail = format!(
                                "post-completion stream delivery error from {provider}: {detail}"
                            );
                            if usage_measured
                                && !prior_failed
                                && !any_prior_indeterminate
                                && let Some(billed_tokens) =
                                    usage.prompt_tokens.checked_add(usage.completion_tokens)
                                && let Some(billed_cost_micro_usd) = used_target
                                    .estimate_cost_micro_usd(
                                        usage.prompt_tokens,
                                        usage.completion_tokens,
                                    )
                            {
                                if let Some(progress) = post_dispatch_usage
                                    && let Ok(mut guard) = progress.lock()
                                {
                                    *guard = TurnDispatchProgress::Measured {
                                        tokens: billed_tokens,
                                        cost_micro_usd: billed_cost_micro_usd,
                                    };
                                }
                                if is_ordinary {
                                    self.billed_failure_receipts
                                        .write()
                                        .expect("billed failure receipts lock")
                                        .insert(
                                            key,
                                            super::BilledFailureReceipt {
                                                billed_tokens,
                                                billed_cost_micro_usd,
                                                detail: receipt_detail.clone(),
                                            },
                                        );
                                }
                                return Err(PipelineError::BilledDispatchFailed {
                                    session: request.session,
                                    request_id: request.request_id,
                                    billed_tokens,
                                    billed_cost_micro_usd,
                                    session_total_tokens_exact: u128::from(billed_tokens),
                                    session_total_cost_micro_usd_exact: u128::from(
                                        billed_cost_micro_usd,
                                    ),
                                    detail: receipt_detail,
                                });
                            }
                            if let Some(progress) = post_dispatch_usage
                                && let Ok(mut guard) = progress.lock()
                            {
                                *guard = TurnDispatchProgress::DispatchedIndeterminate;
                            }
                            return Err(PipelineError::UnmeasuredDispatchFailed {
                                session: request.session,
                                request_id: request.request_id,
                                detail: receipt_detail,
                            });
                        }
                        Err(err) => {
                            let any_indeterminate = err.is_indeterminate_spend()
                                || attempts
                                    .iter()
                                    .any(|a| !a.succeeded && a.indeterminate_spend);
                            if any_indeterminate {
                                if let Some(progress) = post_dispatch_usage
                                    && let Ok(mut guard) = progress.lock()
                                {
                                    *guard = TurnDispatchProgress::DispatchedIndeterminate;
                                }
                                return Err(PipelineError::UnmeasuredDispatchFailed {
                                    session: request.session,
                                    request_id: request.request_id,
                                    detail: err.to_string(),
                                });
                            }
                            let all_proven_pre_dispatch = err.is_proven_pre_dispatch()
                                && !attempts.is_empty()
                                && attempts
                                    .iter()
                                    .all(|a| !a.succeeded && a.proven_pre_dispatch);
                            if all_proven_pre_dispatch {
                                provisional_dispatch_guard.reclaim_on_drop = true;
                                if let Some(progress) = post_dispatch_usage
                                    && let Ok(mut guard) = progress.lock()
                                {
                                    *guard = TurnDispatchProgress::PreDispatch;
                                }
                            } else if post_dispatch_usage.is_none() {
                                // Ordinary single-turn calls do not emit an unsettled receipt
                                // for non-indeterminate `ProviderError::Transient`/`Rejected`,
                                // whereas sequential-step callers (`post_dispatch_usage.is_some()`)
                                // expose `(session, request_id)` as an unsettled attempt and
                                // must keep the high-water mark committed to prevent ID reuse.
                                provisional_dispatch_guard.reclaim_on_drop = true;
                            }
                            let classified = match err {
                                ProviderError::PreDispatchConnect { provider, detail }
                                    if !all_proven_pre_dispatch =>
                                {
                                    ProviderError::Transient { provider, detail }
                                }
                                other => other,
                            };
                            return Err(PipelineError::Provider(classified));
                        }
                    }
                } else {
                    let (res, attempts) = self
                        .providers
                        .complete_with_fallback_options_traced(
                            &primary_target,
                            &fallbacks,
                            &request,
                            options,
                        )
                        .await;
                    self.record_circuit_attempts(&attempts);
                    let prior_failed = attempts
                        .iter()
                        .take(attempts.len().saturating_sub(1))
                        .any(|a| !a.succeeded && a.dispatched_provider);
                    match res {
                        Ok((target, comp)) => (target, comp, prior_failed),
                        Err(err) => {
                            let any_indeterminate = err.is_indeterminate_spend()
                                || attempts
                                    .iter()
                                    .any(|a| !a.succeeded && a.indeterminate_spend);
                            if any_indeterminate {
                                if let Some(progress) = post_dispatch_usage
                                    && let Ok(mut guard) = progress.lock()
                                {
                                    *guard = TurnDispatchProgress::DispatchedIndeterminate;
                                }
                                return Err(PipelineError::UnmeasuredDispatchFailed {
                                    session: request.session,
                                    request_id: request.request_id,
                                    detail: err.to_string(),
                                });
                            }
                            let all_proven_pre_dispatch = err.is_proven_pre_dispatch()
                                && !attempts.is_empty()
                                && attempts
                                    .iter()
                                    .all(|a| !a.succeeded && a.proven_pre_dispatch);
                            if all_proven_pre_dispatch {
                                provisional_dispatch_guard.reclaim_on_drop = true;
                                if let Some(progress) = post_dispatch_usage
                                    && let Ok(mut guard) = progress.lock()
                                {
                                    *guard = TurnDispatchProgress::PreDispatch;
                                }
                            } else if post_dispatch_usage.is_none() {
                                provisional_dispatch_guard.reclaim_on_drop = true;
                            }
                            let classified = match err {
                                ProviderError::PreDispatchConnect { provider, detail }
                                    if !all_proven_pre_dispatch =>
                                {
                                    ProviderError::Transient { provider, detail }
                                }
                                other => other,
                            };
                            return Err(PipelineError::Provider(classified));
                        }
                    }
                };
                // Retain `provisional_dispatch_guard` in active (promote-on-drop) state through
                // post-dispatch verification until `PendingAppendDropGuard` takes over ownership
                // at `StorageCommand::AppendDurable`.
                let mut keep_provisional_committed = provisional_dispatch_guard;
                let mut response = completion.response;
                let tool_calls = completion.tool_calls;
                let finish_reason = completion.finish_reason;
                // If an earlier registered candidate was dispatched and failed transiently (e.g.
                // response-body timeout) before fallback succeeded, total spend for this attempt
                // can no longer be proven strictly measured from the fallback receipt alone.
                let usage_measured = completion.usage_measured && !prior_dispatched_failure;
                let next_progress = if usage_measured
                    && let Some(billed_tokens) = response
                        .usage
                        .prompt_tokens
                        .checked_add(response.usage.completion_tokens)
                    && let Some(billed_cost) = used_target.estimate_cost_micro_usd(
                        response.usage.prompt_tokens,
                        response.usage.completion_tokens,
                    ) {
                    TurnDispatchProgress::Measured {
                        tokens: billed_tokens,
                        cost_micro_usd: billed_cost,
                    }
                } else {
                    TurnDispatchProgress::DispatchedIndeterminate
                };
                if let Some(progress) = post_dispatch_usage
                    && let Ok(mut guard) = progress.lock()
                {
                    *guard = next_progress;
                }

                // Capture and publish the raw completion's aggregate `wolves::spoor` label
                // IMMEDIATELY after provider completion (before tool-argument security early
                // returns, synthetic envelope substitution, response masking, or async verifier
                // awaits) so early errors and mid-verifier future drops never understate the trail.
                let assistant_text_is_synthetic_tool_envelope =
                    response.content.is_empty() && !tool_calls.is_empty();
                let raw_assistant_spoor = if response.content.is_empty() {
                    wolves::Spoor::PRISTINE
                } else {
                    match self.build_spoor_inspector() {
                        Ok(spoor_insp) => {
                            crate::tools::label_text_for_spoor(&response.content, &spoor_insp)
                        }
                        Err(_) => wolves::Spoor::new(
                            wolves::DataClassification::Restricted,
                            wolves::Integrity::Untrusted,
                            wolves::SourceSet::EMPTY,
                        ),
                    }
                };
                let raw_completion_spoor =
                    self.label_completion_for_spoor(&response.content, &tool_calls);
                if let Some(spoor_slot) = post_dispatch_spoor
                    && let Ok(mut guard) = spoor_slot.lock()
                {
                    *guard = guard.join(raw_completion_spoor);
                }

                // Fail-closed Wolfgang tool-argument security guard preventing prompt-injected
                // exploits or command injection from escaping through structured tool calls.
                if let Some(inspector) = &self.wolfgang
                    && !tool_calls.is_empty()
                {
                    for call in &tool_calls {
                        let (_, report) = inspector.inspect_text(&call.raw_arguments);
                        if report.blocked {
                            let _ = self.emit_acoustic_notification(
                                NotificationEventKind::SecurityWolfgangBlock,
                                "wolfgang:tool_call",
                                format!(
                                    "Blocked unsafe tool_call `{}` on session {} req {}: {}",
                                    call.name,
                                    request.session.get(),
                                    request.request_id.get(),
                                    report.redacted_summary()
                                ),
                                None,
                            );
                            let (billed_tokens, billed_cost_micro_usd) = match next_progress {
                                TurnDispatchProgress::Measured {
                                    tokens,
                                    cost_micro_usd,
                                } => {
                                    if is_ordinary {
                                        self.billed_failure_receipts
                                            .write()
                                            .expect("billed failure receipts lock")
                                            .insert(
                                                key,
                                                super::BilledFailureReceipt {
                                                    billed_tokens: tokens,
                                                    billed_cost_micro_usd: cost_micro_usd,
                                                    detail: format!(
                                                        "post-dispatch security block: {}",
                                                        report.redacted_summary()
                                                    ),
                                                },
                                            );
                                    }
                                    (Some(tokens), Some(cost_micro_usd))
                                }
                                _ => (None, None),
                            };
                            return Err(PipelineError::PostDispatchSecurityBlocked {
                                session: request.session,
                                request_id: request.request_id,
                                billed_tokens,
                                billed_cost_micro_usd,
                                report,
                            });
                        }
                    }
                }

                // Preserve structured tool calls durably in the committed episode and expose them
                // cleanly to RLVR verifiers without polluting non-empty model text on egress.
                let canonical_tool_envelope = if tool_calls.is_empty() {
                    None
                } else {
                    Some(serde_json::json!({ "tool_calls": &tool_calls }).to_string())
                };
                if response.content.is_empty()
                    && let Some(ref envelope) = canonical_tool_envelope
                {
                    response.content = envelope.clone();
                }
                let verify_response = if let Some(ref envelope) = canonical_tool_envelope
                    && response.content != *envelope
                {
                    let mut augmented = response.clone();
                    augmented.content = format!("{}\n{}", response.content, envelope);
                    augmented
                } else {
                    response.clone()
                };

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

                // Stage 4: Pre-commit metered RLVR deterministic verifiers (registered + inline).
                // Publish each verifier signal's pre-masking spoor into `post_dispatch_spoor`
                // immediately after its await completes so aborting or cancelling during a later
                // verifier never loses diagnostics already observed.
                let t_verify = Instant::now();
                let mut verifiers =
                    Vec::with_capacity(resolved_verifiers.len() + inline_verifiers.len());
                let verifier_spoor_insp = self.build_spoor_inspector().ok();
                let mut raw_verifier_spoor = wolves::Spoor::PRISTINE;
                let fail_closed_verifier_spoor = wolves::Spoor::new(
                    wolves::DataClassification::Restricted,
                    wolves::Integrity::Untrusted,
                    wolves::SourceSet::EMPTY,
                );
                let mut publish_verifier_spoor = |signal: &loup::VerifierSignal| {
                    let sig_spoor = match verifier_spoor_insp.as_ref() {
                        Some(spoor_insp) => {
                            let mut acc = crate::tools::label_text_for_spoor(
                                signal.verifier_id.as_str(),
                                spoor_insp,
                            );
                            if !signal.detail.is_empty() {
                                acc = acc.join(crate::tools::label_text_for_spoor(
                                    &signal.detail,
                                    spoor_insp,
                                ));
                            }
                            acc
                        }
                        None => fail_closed_verifier_spoor,
                    };
                    raw_verifier_spoor = raw_verifier_spoor.join(sig_spoor);
                    if let Some(spoor_slot) = post_dispatch_spoor
                        && let Ok(mut guard) = spoor_slot.lock()
                    {
                        *guard = guard.join(sig_spoor);
                    }
                };
                for v_id in &resolved_verifiers {
                    match executor.admit_next(&cancel_token)? {
                        AdmitOutcome::Ready {
                            step_index: v_step, ..
                        } => {
                            let signal = self
                                .verifiers
                                .run_one(v_id, &request, &verify_response)
                                .await;
                            publish_verifier_spoor(&signal);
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
                            let billed_tokens = response.usage.total_tokens().unwrap_or(u64::MAX);
                            let billed_cost_micro_usd = used_target
                                .estimate_cost_micro_usd(
                                    response.usage.prompt_tokens,
                                    response.usage.completion_tokens,
                                )
                                .unwrap_or(estimated_cost_micro_usd);
                            return Err(PipelineError::Cancelled {
                                billed_tokens,
                                billed_cost_micro_usd,
                            });
                        }
                        AdmitOutcome::Finished { .. } => break,
                    }
                }
                for inline in inline_verifiers {
                    match executor.admit_next(&cancel_token)? {
                        AdmitOutcome::Ready {
                            step_index: v_step, ..
                        } => {
                            let signal = inline.verify(&request, &verify_response).await;
                            publish_verifier_spoor(&signal);
                            let verdict = if signal.passed {
                                StepVerdict::Certified(())
                            } else {
                                StepVerdict::Refuted(signal.detail.clone())
                            };
                            executor.complete_step(v_step, verdict, inline.id().as_str())?;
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
                            let billed_tokens = response.usage.total_tokens().unwrap_or(u64::MAX);
                            let billed_cost_micro_usd = used_target
                                .estimate_cost_micro_usd(
                                    response.usage.prompt_tokens,
                                    response.usage.completion_tokens,
                                )
                                .unwrap_or(estimated_cost_micro_usd);
                            return Err(PipelineError::Cancelled {
                                billed_tokens,
                                billed_cost_micro_usd,
                            });
                        }
                        AdmitOutcome::Finished { .. } => break,
                    }
                }
                let all_passed = episode_frame::verifiers_all_passed(&verifiers);
                stages.push(StageTrace {
                    stage: PipelineStage::Verify,
                    elapsed_us: elapsed_us(t_verify),
                    work_units: verifiers.iter().map(|v| v.cost_work).sum(),
                    succeeded: all_passed,
                });

                // Scrub sensitive data from model output and verifier diagnostics before durable
                // commit and HTTP egress (after RLVR verifiers have evaluated the raw response).
                if let Some(inspector) = &self.wolfgang {
                    let mut total_redactions = inspector
                        .sanitize_response_text(&mut response.content)
                        .len();
                    for signal in &mut verifiers {
                        total_redactions +=
                            inspector.sanitize_response_text(&mut signal.detail).len();
                    }
                    if total_redactions > 0 {
                        tracing::info!(
                            target: "lupum::pipeline::core",
                            session = request.session.get(),
                            request_id = request.request_id.get(),
                            redactions = total_redactions,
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
                // Only persist durable spoor provenance when the caller supplied an authoritative
                // pre-dispatch turn trail; callers that omit input classification persist `None`
                // so cross-endpoint replays fail closed conservatively instead of trusting a
                // falsely pristine label.
                let committed_spoor =
                    initial_turn_spoor.map(|(base_spoor, mut committed_rises)| {
                        let mut committed_trail = wolves::Trail::new(base_spoor);
                        {
                            let mut raiser = committed_trail.raiser();
                            record_spoor_rise(
                                &mut raiser,
                                raw_completion_spoor,
                                &mut committed_rises,
                            );
                            record_spoor_rise(
                                &mut raiser,
                                raw_verifier_spoor,
                                &mut committed_rises,
                            );
                        }
                        episode_frame::EpisodeSpoorProvenance {
                            trail: crate::tools::AgentSpoorSnapshot::from_spoor(
                                committed_trail.current(),
                            ),
                            rises: committed_rises,
                        }
                    });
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
                    spoor: committed_spoor,
                };
                let (payload_bytes, body_embedded) = episode_frame::encode_frame(
                    request_summary,
                    &pending,
                    self.config.partition.max_record_bytes,
                );
                if !body_embedded {
                    tracing::warn!(
                        target: "lupum::pipeline::core",
                        session = request.session.get(),
                        request_id = request.request_id.get(),
                        max_record_bytes = self.config.partition.max_record_bytes,
                        "episode body exceeds max_record_bytes; committing without a rehydratable body"
                    );
                }

                // Stage 5 & 6: Durable command-completion log append and atomic episode-store
                // publication under `partition_lock` so normal commits and online recovery
                // (`recover_indeterminate_partition`) are strictly serialized and never double-count.
                let t_log = Instant::now();
                let exact_usage_measured =
                    matches!(next_progress, TurnDispatchProgress::Measured { .. });
                let post_dispatch_commit_err = |detail: String| match next_progress {
                    TurnDispatchProgress::Measured {
                        tokens,
                        cost_micro_usd,
                    } => {
                        if is_ordinary {
                            self.billed_failure_receipts
                                .write()
                                .expect("billed failure receipts lock")
                                .insert(
                                    key,
                                    super::BilledFailureReceipt {
                                        billed_tokens: tokens,
                                        billed_cost_micro_usd: cost_micro_usd,
                                        detail: detail.clone(),
                                    },
                                );
                        }
                        PipelineError::BilledDispatchFailed {
                            session: request.session,
                            request_id: request.request_id,
                            billed_tokens: tokens,
                            billed_cost_micro_usd: cost_micro_usd,
                            session_total_tokens_exact: u128::from(tokens),
                            session_total_cost_micro_usd_exact: u128::from(cost_micro_usd),
                            detail,
                        }
                    }
                    _ => PipelineError::UnmeasuredDispatchFailed {
                        session: request.session,
                        request_id: request.request_id,
                        detail,
                    },
                };
                let episode_and_spoor = {
                    let mut core = self.partition_lock.lock().await;
                    let partition_id = core.metrics().partition;
                    let commit_tick = self.next_tick();
                    let staged = match core.stage_append(
                        request.session,
                        request.request_id,
                        RecordKind::EpisodeRecord,
                        payload_bytes,
                        lease.map(|token| (token, commit_tick)),
                        None,
                    ) {
                        Ok(staged) => staged,
                        Err(err) => {
                            drop(core);
                            if lease.is_none() {
                                return Err(post_dispatch_commit_err(err.to_string()));
                            }
                            return Err(err.into());
                        }
                    };
                    let Some((offset, cmd)) = staged else {
                        let dup_offset = match core.check_dedup(request.session, request.request_id)
                        {
                            DedupDecision::Duplicate { offset } => Some(offset),
                            _ => None,
                        };
                        drop(core);
                        // Any ordinary (non-autopilot) request that already dispatched to an
                        // upstream provider and then collided with a durable record installed by
                        // concurrent recovery at commit time MUST fail closed via
                        // `post_dispatch_commit_err`, preserving locally incurred billing instead
                        // of silently replaying the peer's cached episode or splicing peer tool
                        // calls onto local streamed deltas. Pre-dispatch duplicates still replay
                        // normally from `check_dedup_outcome`.
                        if lease.is_none() {
                            let kind = if provisional_lease.is_some() {
                                "auto-allocated request"
                            } else {
                                "request"
                            };
                            let detail = match dup_offset {
                                Some(offset) => format!(
                                    "{kind} ({}, {}) collided at commit with existing durable record at offset {} after provider dispatch; refusing to replay conflicting episode",
                                    request.session.get(),
                                    request.request_id.get(),
                                    offset.get()
                                ),
                                None => format!(
                                    "{kind} ({}, {}) collided at commit after provider dispatch; refusing to replay conflicting episode",
                                    request.session.get(),
                                    request.request_id.get()
                                ),
                            };
                            return Err(post_dispatch_commit_err(detail));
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
                            return Ok((
                                RoutedOutcome {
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
                        } => {
                            // Keep the request ID provisional across the durable append `.await`
                            // (protected against reuse by `_in_flight_guard` and any
                            // `AllocatedRequestId` lease). Promote to `next_available` only on
                            // durable commit or indeterminate outcomes (I/O failure / cancellation)
                            // so definitive storage rejections (e.g. oversized record) neither leak
                            // fresh-session entries nor exhaust automatic allocation on `u64::MAX`.
                            // Hand off provisional promotion ownership to `PendingAppendDropGuard`,
                            // which promotes on commit, I/O error, or cancellation during append
                            // while reclaiming on definitive storage rejections (e.g. PayloadTooLarge).
                            keep_provisional_committed.reclaim_on_drop = true;
                            let pending_append = PendingAppendDropGuard {
                                core: Some(&mut core),
                                command_id,
                                promote_on_drop: lease.is_none().then_some((
                                    &self.request_allocator,
                                    request.session,
                                    request.request_id,
                                )),
                            };
                            let append_res = self
                                .storage
                                .append(expected_epoch, required_lease, commit_tick, record)
                                .await;
                            let core_ref = pending_append.disarm();
                            match append_res {
                                Ok(written_offset) => {
                                    let mut alloc = self
                                        .request_allocator
                                        .write()
                                        .expect("request allocator lock");
                                    if lease.is_none() {
                                        let _ =
                                            alloc.mark_used(request.session, request.request_id);
                                        self.billed_failure_receipts
                                            .write()
                                            .expect("billed failure receipts lock")
                                            .remove(&key);
                                    } else {
                                        alloc.sync_durable_high_water(
                                            request.session,
                                            request.request_id,
                                        );
                                    }
                                    StorageCompletion::Appended {
                                        command_id,
                                        offset: written_offset,
                                        epoch: expected_epoch,
                                    }
                                }
                                Err(StorageError::StaleEpoch { durable, .. }) => {
                                    if lease.is_none() && !exact_usage_measured {
                                        let _ = self
                                            .request_allocator
                                            .write()
                                            .expect("request allocator lock")
                                            .mark_unsettled_used(
                                                request.session,
                                                request.request_id,
                                            );
                                    }
                                    let _ = core_ref.complete_append(StorageCompletion::Fenced {
                                        command_id,
                                        observed_epoch: durable,
                                    });
                                    let storage_err = StorageError::StaleEpoch {
                                        presented: expected_epoch,
                                        durable,
                                    };
                                    if lease.is_none() {
                                        return Err(post_dispatch_commit_err(
                                            storage_err.to_string(),
                                        ));
                                    }
                                    return Err(PipelineError::Storage(storage_err));
                                }
                                Err(StorageError::IoFailure) => {
                                    if lease.is_none() {
                                        let _ = self
                                            .request_allocator
                                            .write()
                                            .expect("request allocator lock")
                                            .mark_unsettled_used(
                                                request.session,
                                                request.request_id,
                                            );
                                    }
                                    let _ = core_ref.complete_append(
                                        StorageCompletion::Indeterminate { command_id },
                                    );
                                    if lease.is_none() {
                                        return Err(post_dispatch_commit_err(
                                            StorageError::IoFailure.to_string(),
                                        ));
                                    }
                                    return Err(PipelineError::Storage(StorageError::IoFailure));
                                }
                                Err(err) => {
                                    // Preserve the allocator high-water mark on definitive storage
                                    // rejection whenever upstream usage remains unmeasured so the
                                    // unsettled `(session, request_id)` exposed in
                                    // `UnmeasuredDispatchFailed` can never be reused.
                                    if lease.is_none() && !exact_usage_measured {
                                        let _ = self
                                            .request_allocator
                                            .write()
                                            .expect("request allocator lock")
                                            .mark_unsettled_used(
                                                request.session,
                                                request.request_id,
                                            );
                                    }
                                    let _ = core_ref
                                        .complete_append(StorageCompletion::Failed { command_id });
                                    if lease.is_none() {
                                        return Err(post_dispatch_commit_err(err.to_string()));
                                    }
                                    return Err(PipelineError::Storage(err));
                                }
                            }
                        }
                        _ => unreachable!("stage_append always emits AppendDurable"),
                    };

                    let log_offset = match core.complete_append(completion) {
                        Ok(Some(off)) => off,
                        Ok(None) => {
                            let msg = "append fenced before commit".to_owned();
                            if lease.is_none() {
                                return Err(post_dispatch_commit_err(msg));
                            }
                            return Err(PipelineError::Internal(msg));
                        }
                        Err(err) => {
                            if lease.is_none() {
                                return Err(post_dispatch_commit_err(err.to_string()));
                            }
                            return Err(err.into());
                        }
                    };
                    debug_assert_eq!(log_offset, offset);
                    let retired_floor = core.retired_session_floor();

                    let log_stage = StageTrace {
                        stage: PipelineStage::LogAppend,
                        elapsed_us: elapsed_us(t_log),
                        work_units: 1,
                        succeeded: true,
                    };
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
                    let committed_spoor = committed.spoor.clone();
                    let episode = committed.record.clone();
                    self.record_episode(committed, exact_usage_measured, retired_floor);
                    (episode, committed_spoor)
                };
                let (episode, committed_spoor) = episode_and_spoor;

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
                        tool_calls,
                        finish_reason,
                        usage_measured: exact_usage_measured,
                        spoor_trail: crate::tools::AgentSpoorSnapshot::from_spoor(
                            raw_completion_spoor.join(raw_verifier_spoor),
                        ),
                        spoor_rises: 0,
                        raw_assistant_spoor,
                        raw_completion_spoor,
                        raw_verifier_spoor,
                        cached_spoor: None,
                        committed_spoor,
                        assistant_text_is_synthetic_tool_envelope,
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
            AdmitOutcome::Cancelled { .. } => Err(PipelineError::Cancelled {
                billed_tokens: 0,
                billed_cost_micro_usd: 0,
            }),
            AdmitOutcome::Finished { .. } => {
                Err(PipelineError::Internal("empty execution plan".into()))
            }
        }
    }

    pub(super) fn max_pending_billing_sessions(&self) -> usize {
        self.config
            .partition
            .max_dedup_sessions
            .clamp(1, MAX_PENDING_BILLING_SESSIONS)
    }

    /// Shared locked fencing and reconciliation helper used by both [`Self::fence_leadership`]
    /// and [`Self::recover_indeterminate_partition`] so newly visible offset ranges are always
    /// recorded before fallible storage reads and counted at most once.
    pub(super) async fn fence_and_record_reconciled_range_locked(
        &self,
        core: &mut PartitionCore,
    ) -> Result<(Epoch, RecoverySnapshot), PipelineError> {
        let prev_committed = core.committed_offset().get();
        let installed =
            fence_and_reconcile_async(core, self.storage.as_ref(), &self.config.partition).await?;
        let new_committed = core.committed_offset().get();
        // Synchronize leader epoch, total_episodes, pending verified-pass ranges, allocator state,
        // and disable dispatch/mutations (`policy_synced = false`) IMMEDIATELY after durable
        // reconciliation succeeds and BEFORE any subsequent `.await` (including high-water tick
        // reads and policy sidecar access), so cancellation or storage failure can never drop a
        // reconciled range or leave the new epoch open to stale dispatch.
        self.policy_synced.store(false, Ordering::Release);
        self.leader_epoch.store(installed.get(), Ordering::Release);
        self.total_episodes
            .fetch_max(new_committed, Ordering::Relaxed);
        if new_committed > prev_committed {
            let mut ranges = self
                .pending_pass_ranges
                .write()
                .expect("pending pass ranges lock");
            ranges.push((prev_committed, new_committed));
        }
        let snapshot = core.recovery_snapshot();
        self.sync_allocator_from_partition_snapshot(&snapshot);

        // Propagate high-water tick read errors fail-closed while keeping `policy_synced = false`
        // so dispatch stays disabled until recovery completes cleanly.
        let durable_hw = self.storage.lease_high_water_tick().await?;
        self.sync_tick_floor(durable_hw);

        // When backed by a shared FilePartitionStorage WAL, synchronize or explicitly rebaseline
        // in-memory routing policy fail-closed against `policy.history.jsonl`. Run the blocking
        // lock + file-I/O read/persist on the blocking pool, and ONLY commit the synced in-memory
        // policy and `policy_synced = true` AFTER the blocking task joins while this awaiting
        // recovery still owns `partition_lock` and `installed` remains the active leader epoch.
        if let Some(wal) = self.file_wal.clone() {
            let policy_tx_lock = Arc::clone(&self.policy_tx_lock);
            let policy = Arc::clone(&self.policy);
            let policy_history = Arc::clone(&self.policy_history);
            let providers = self.providers.clone();
            let synced = tokio::task::spawn_blocking(
                move || -> Result<Option<(RoutingPolicy, Vec<PolicyHistoryRecord>)>, PipelineError> {
                    let _tx = policy_tx_lock.lock().expect("policy tx lock");
                    let (local_has_history, local_head, fallback_policy) = {
                        let p_guard = policy.read().expect("policy lock");
                        let h_guard = policy_history.read().expect("policy history lock");
                        (
                            !h_guard.is_empty(),
                            h_guard
                                .last()
                                .map(|r| (r.version, r.entry_sha256.clone())),
                            p_guard.clone(),
                        )
                    };
                    wal.with_fenced_dir(
                        installed,
                        |dir| -> Result<Option<(RoutingPolicy, Vec<PolicyHistoryRecord>)>, PipelineError> {
                            let mut durable =
                                load_policy_history(dir).map_err(PipelineError::Internal)?;
                            let Some(last) = durable.last() else {
                                if local_has_history {
                                    return Err(PipelineError::Internal(
                                        "durable policy.history.jsonl is missing or empty during leadership recovery"
                                            .into(),
                                    ));
                                }
                                // First fenced leadership on a `from_recovery_snapshot` pipeline
                                // with no pre-existing sidecar: initialize durable history.
                                let first = build_policy_history_record(
                                    &fallback_policy,
                                    new_committed,
                                    "initial",
                                    POLICY_HISTORY_GENESIS_SHA256,
                                );
                                let init_hist = vec![first];
                                persist_policy_history(dir, &init_hist)
                                    .map_err(|e| PipelineError::Internal(e.into_message()))?;
                                return Ok(Some((fallback_policy, init_hist)));
                            };
                            let head_matches = local_head.as_ref().is_some_and(|(v, sha)| {
                                *v == last.version && sha == &last.entry_sha256
                            });
                            if head_matches {
                                super::recovery::ensure_policy_head_synced(dir, last)
                                    .map_err(PipelineError::Internal)?;
                                return Ok(None);
                            }
                            // Fail closed against valid-prefix truncation or divergent rewrites: the
                            // durable history MUST retain our known local head at its exact version
                            // and hash before we adopt a newer head, preventing version/ETag reuse.
                            if let Some((local_ver, ref local_sha)) = local_head {
                                let contains_local_head = durable
                                    .iter()
                                    .any(|r| r.version == local_ver && r.entry_sha256 == *local_sha);
                                if !contains_local_head {
                                    return Err(PipelineError::Internal(format!(
                                        "durable policy.history.jsonl truncated or diverged: missing known head v{local_ver} ({local_sha})"
                                    )));
                                }
                            }
                            // Enforce startup non-regression on first-fence restoration (such as
                            // `from_recovery_snapshot`, where `local_head` is initially empty):
                            // never replace a newer configured policy with an older durable head.
                            if let Ok(restored) = routing_policy_from_record(last)
                                && restored.version >= fallback_policy.version
                                && restored
                                    .targets
                                    .iter()
                                    .all(|t| providers.get(t.provider.as_str()).is_some())
                            {
                                super::recovery::ensure_policy_head_synced(dir, last)
                                    .map_err(PipelineError::Internal)?;
                                return Ok(Some((restored, durable)));
                            }
                            // Durable head either predates the supplied snapshot policy or
                            // references routes whose providers are unavailable in this leader's
                            // registry: perform an explicit durable `config_rebaseline` chained
                            // onto the durable head using the exact same monotonicity rules as
                            // startup.
                            let mut rebased = fallback_policy;
                            let next_ver = last
                                .version
                                .max(rebased.version.get())
                                .checked_add(1)
                                .ok_or_else(|| {
                                    PipelineError::InvalidInput(
                                        "routing policy version exhausted (u64::MAX)".into(),
                                    )
                                })?;
                            rebased.version = PolicyVersion(next_ver);
                            let prev_hash = last.entry_sha256.clone();
                            let rec = build_policy_history_record(
                                &rebased,
                                new_committed,
                                "config_rebaseline",
                                &prev_hash,
                            );
                            durable.push(rec);
                            persist_policy_history(dir, &durable)
                                .map_err(|e| PipelineError::Internal(e.into_message()))?;
                            Ok(Some((rebased, durable)))
                        },
                    )?
                },
            )
            .await
            .map_err(|_| {
                PipelineError::Internal("policy synchronization blocking task failed".into())
            })??;
            // Serialize final in-memory installation and `policy_synced = true` with policy
            // mutations under `policy_tx_lock` while still holding `partition_lock` so no
            // concurrent route update can clone a pre-recovery snapshot and publish a stale
            // candidate on top of the recovered policy version.
            let _tx = self.policy_tx_lock.lock().expect("policy tx lock");
            let current_epoch = self.leader_epoch.load(Ordering::Acquire);
            if current_epoch != installed.get() {
                return Err(PipelineError::Storage(StorageError::StaleEpoch {
                    presented: installed,
                    durable: Epoch(current_epoch),
                }));
            }
            if let Some((next_policy, next_history)) = synced {
                let mut p_guard = self.policy.write().expect("policy lock");
                let mut h_guard = self.policy_history.write().expect("policy history lock");
                *p_guard = next_policy;
                *h_guard = next_history;
            }
            self.policy_synced.store(true, Ordering::Release);
        } else {
            let _tx = self.policy_tx_lock.lock().expect("policy tx lock");
            let current_epoch = self.leader_epoch.load(Ordering::Acquire);
            if current_epoch != installed.get() {
                return Err(PipelineError::Storage(StorageError::StaleEpoch {
                    presented: installed,
                    durable: Epoch(current_epoch),
                }));
            }
            self.policy_synced.store(true, Ordering::Release);
        }
        Ok((installed, snapshot))
    }

    /// Recovers a partition left in an `Indeterminate` lease or append state (for example
    /// after an I/O failure or an aborted durable write) by executing a two-phase epoch fence
    /// and reconciling durable storage state, then merging only newly visible durable records
    /// into the episode cache while holding the partition lock so existing provenance and
    /// deduplication invariants are preserved.
    pub async fn recover_indeterminate_partition(&self) -> Result<Epoch, PipelineError> {
        let mut core = self.partition_lock.lock().await;
        let (installed, snapshot) = self
            .fence_and_record_reconciled_range_locked(&mut core)
            .await?;
        let records =
            read_rehydration_window_async(self.storage.as_ref(), self.config.max_retained_episodes)
                .await?;
        self.merge_recovered_episodes(&records, snapshot.retired_session_floor);
        self.account_pending_pass_gaps(snapshot.retention_floor.get())
            .await?;
        Ok(installed)
    }

    /// Walks each outstanding unhydrated recovery offset range `[start, end)` using bounded
    /// chunked reads directly from durable storage so verified-pass accounting remains exact
    /// even when `max_retained_episodes` is smaller than the intervening commit window.
    ///
    /// Progress is committed per range (and per chunk on partial failure) so an I/O error
    /// mid-gap preserves only the uncounted suffix for the next recovery attempt.
    pub(super) async fn account_pending_pass_gaps(
        &self,
        retention_floor: u64,
    ) -> Result<(), PipelineError> {
        const GAP_READ_CHUNK: usize = 256;
        loop {
            let next_range = {
                let ranges = self
                    .pending_pass_ranges
                    .read()
                    .expect("pending pass ranges lock");
                ranges.first().copied()
            };
            let Some((raw_start, end)) = next_range else {
                return Ok(());
            };
            let mut cursor = raw_start.max(retention_floor);
            let mut expected_start = raw_start;
            while cursor < end {
                let remaining = usize::try_from(end - cursor).unwrap_or(GAP_READ_CHUNK);
                let chunk_len = remaining.min(GAP_READ_CHUNK);
                let chunk = self.storage.read_range(Offset(cursor), chunk_len).await?;
                if chunk.is_empty() {
                    return Err(PipelineError::Storage(StorageError::IoFailure));
                }
                let mut next_cursor = cursor;
                let mut range_err = false;
                for record in &chunk {
                    let off = record.offset.get();
                    if off >= end {
                        break;
                    }
                    if off != next_cursor {
                        range_err = true;
                        break;
                    }
                    match episode_frame::decode_verified_pass(record) {
                        Ok(episode_frame::DecodedVerifiedPass::Known(true)) => {
                            self.total_passes.fetch_add(1, Ordering::Relaxed);
                        }
                        Ok(episode_frame::DecodedVerifiedPass::Known(false)) => {}
                        Ok(episode_frame::DecodedVerifiedPass::HistoricalUnknown) => {
                            // Recognized historical frames (legacy summaries or pre-change
                            // body-elided frames without `verified_pass`) cannot prove a pass;
                            // apply the explicit unknown-verification policy by advancing the
                            // cursor without incrementing `total_passes` so rolling upgrades
                            // never stall recovery or compaction.
                            tracing::warn!(
                                target: "lupum::pipeline::core",
                                offset = off,
                                session = record.session.get(),
                                request_id = record.request_id.get(),
                                "advancing past historical episode frame lacking verification outcome during pass-gap accounting"
                            );
                        }
                        Err(err) => {
                            tracing::error!(
                                target: "lupum::pipeline::core",
                                offset = off,
                                error = %err,
                                "corrupt or unreadable episode frame encountered during pass-gap accounting"
                            );
                            range_err = true;
                            break;
                        }
                    }
                    next_cursor = off
                        .checked_add(1)
                        .ok_or(PipelineError::Storage(StorageError::OffsetOverflow))?;
                }
                if next_cursor > cursor {
                    cursor = next_cursor;
                    // Persist partial chunk progress immediately so a mid-gap read or decode failure
                    // never double-counts already accounted offsets on retry while preserving any
                    // remaining unprocessed suffix `[cursor, end)`.
                    let mut ranges = self
                        .pending_pass_ranges
                        .write()
                        .expect("pending pass ranges lock");
                    if let Some(first) = ranges.first_mut()
                        && first.0 == expected_start
                        && first.1 == end
                    {
                        first.0 = cursor;
                        expected_start = cursor;
                    }
                } else {
                    return Err(PipelineError::Storage(StorageError::IoFailure));
                }
                if range_err {
                    return Err(PipelineError::Storage(StorageError::IoFailure));
                }
            }
            let mut ranges = self
                .pending_pass_ranges
                .write()
                .expect("pending pass ranges lock");
            if let Some(first) = ranges.first()
                && first.0 == expected_start
                && first.1 == end
            {
                ranges.remove(0);
            }
        }
    }

    /// Emits the redacted warning, Helena acoustic alert, and critical Ethos security deed
    /// shared by both ordinary message ingress and autopilot goal preflight blocks.
    pub(super) fn record_wolfgang_ingress_block(
        &self,
        session: SessionId,
        request_id: Option<RequestId>,
        source: &'static str,
        report: &crate::wolfgang::SecurityReport,
    ) {
        let req_label = request_id
            .map(|r| format!("req {}", r.get()))
            .unwrap_or_else(|| "autopilot goal preflight".to_owned());
        tracing::warn!(
            target: "lupum::pipeline::core",
            session = session.get(),
            request_id = request_id.map(|r| r.get()),
            source,
            summary = %report.redacted_summary(),
            "wolfgang security policy blocked ingress request"
        );
        let _ = self.emit_acoustic_notification(
            NotificationEventKind::SecurityWolfgangBlock,
            source,
            format!(
                "Blocked session {} ({req_label}): {}",
                session.get(),
                report.redacted_summary()
            ),
            None,
        );
        let _ = self
            .ethos_ledger
            .write()
            .expect("ethos ledger lock")
            .record_deed(RecordEthosDeedRequest {
                agent_id: format!("session:{}", session.get()),
                matter: format!(
                    "Wolfgang ingress security block ({req_label}): {}",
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
    }

    /// Allocates a fresh non-colliding session identifier for callers that do not manage IDs manually.
    pub fn allocate_session_id(&self) -> SessionId {
        SessionId(self.next_auto_session_id.fetch_add(1, Ordering::Relaxed))
    }

    /// Computes a deterministic, uniformly distributed default routing seed for `(session, request_id)`
    /// on this partition so sequential fresh sessions balance across weighted routes.
    pub fn default_routing_seed(&self, session: SessionId, request_id: RequestId) -> u64 {
        loopem::mix_routing_seed(self.config.partition.partition, session, request_id)
    }

    pub(super) fn compute_store_floor(
        &self,
        session: SessionId,
    ) -> Result<Option<RequestId>, PipelineError> {
        let store_max = self
            .episode_store
            .read()
            .expect("episode store lock")
            .by_key
            .range((session, RequestId(0))..=(session, RequestId(u64::MAX)))
            .next_back()
            .map(|((_, req_id), _)| req_id.get());
        match store_max {
            Some(u64::MAX) => Err(PipelineError::Autopilot(
                AutopilotError::RequestIdExhausted { session },
            )),
            Some(m) => Ok(Some(RequestId(m + 1))),
            None => Ok(None),
        }
    }

    pub(super) fn check_allocator_admission_locked(
        &self,
        alloc: &SessionRequestAllocator,
        session: SessionId,
    ) -> Result<(), PipelineError> {
        if let Some(max_retired_session) = alloc.retired_unsettled_floor()
            && session.get() <= max_retired_session.get()
        {
            return Err(PipelineError::Partition(
                PartitionError::SessionBelowDedupFloor {
                    session,
                    max_retired_session,
                },
            ));
        }
        let limit = self
            .config
            .partition
            .max_dedup_sessions
            .clamp(1, MAX_PENDING_BILLING_SESSIONS);
        if !alloc.is_session_counted(session) {
            let active = alloc.unsettled_and_fresh_outstanding_count();
            if active >= limit {
                return Err(PipelineError::UnsettledSessionCapacityReached { active, limit });
            }
        }
        Ok(())
    }

    /// Atomically allocates and commits one strictly fresh monotonic [`RequestId`] for `session`
    /// directly in the shared [`SessionRequestAllocator`] (advancing `next_available` in O(1) space
    /// so Rust compatibility callers cannot collide with HTTP requests on the same session).
    pub(super) fn allocate_committed_single_request_id(
        &self,
        session: SessionId,
    ) -> Result<RequestId, PipelineError> {
        let store_floor = self.compute_store_floor(session)?;
        let mut alloc = self
            .request_allocator
            .write()
            .expect("request allocator lock");
        self.check_allocator_admission_locked(&alloc, session)?;
        let active = self.in_flight_requests.read().expect("in-flight lock");
        let effective_floor = max_floor_with_inflight(store_floor, session, &active)?;
        let receipts = self
            .billed_failure_receipts
            .read()
            .expect("billed failure receipts lock");
        let base_candidate = alloc
            .next_available(session)
            .map_err(PipelineError::from)?
            .max(effective_floor.unwrap_or(RequestId(1)))
            .max(RequestId(1));
        let unblocked_floor = receipts
            .next_unblocked_id(session, base_candidate)
            .map_err(PipelineError::from)?;
        alloc
            .allocate_single(session, Some(unblocked_floor))
            .map_err(PipelineError::from)
    }

    /// Atomically allocates and provisionally reserves one strictly fresh monotonic [`RequestId`]
    /// for `session` wrapped in an RAII [`AllocatedRequestId`] lease.
    ///
    /// Dropping the lease before reaching durable append automatically releases the uncommitted
    /// entry from the allocator so rejected fresh-session traffic never grows allocator memory.
    /// Once execution enters provider dispatch or durable append, unresolved outcomes preserve the
    /// high-water mark in `unsettled_sessions` (bounded by `max_dedup_sessions`) so unsettled
    /// coordinates can never be reused by an unrelated prompt.
    pub fn allocate_single_lease(
        &self,
        session: SessionId,
    ) -> Result<AllocatedRequestId, PipelineError> {
        let store_floor = self.compute_store_floor(session)?;
        // Follow the established lock order (`request_allocator` -> `in_flight_requests` ->
        // `billed_failure_receipts`) so automatic allocation never collides with an active
        // explicit writer or a retained explicit billed-failure receipt on `session`.
        let mut alloc = self
            .request_allocator
            .write()
            .expect("request allocator lock");
        self.check_allocator_admission_locked(&alloc, session)?;
        let active = self.in_flight_requests.read().expect("in-flight lock");
        let effective_floor = max_floor_with_inflight(store_floor, session, &active)?;
        let receipts = self
            .billed_failure_receipts
            .read()
            .expect("billed failure receipts lock");
        let base_candidate = alloc
            .next_available(session)
            .map_err(PipelineError::from)?
            .max(effective_floor.unwrap_or(RequestId(1)))
            .max(RequestId(1));
        let unblocked_floor = receipts
            .next_unblocked_id(session, base_candidate)
            .map_err(PipelineError::from)?;
        let request_id = alloc
            .allocate_provisional_single(session, Some(unblocked_floor))
            .map_err(PipelineError::from)?;
        Ok(AllocatedRequestId {
            session,
            request_id,
            allocator: Arc::clone(&self.request_allocator),
        })
    }

    /// Returns the number of session entries currently tracked by the request-ID allocator.
    pub fn allocator_tracked_sessions(&self) -> usize {
        self.request_allocator
            .read()
            .expect("request allocator lock")
            .tracked_session_count()
    }

    /// Returns the number of sessions currently retaining unresolved post-dispatch coordinates in
    /// the request-ID allocator without a covering durable commit.
    pub fn unsettled_allocator_sessions(&self) -> usize {
        self.request_allocator
            .read()
            .expect("request allocator lock")
            .unsettled_session_count()
    }

    /// Retires all unsettled allocator session entries at or below `floor` (freeing admission
    /// capacity without requiring successful durable commits) while advancing a monotonic
    /// retired-session floor so those sessions can never reuse unsettled request IDs.
    pub fn retire_unsettled_sessions_through(&self, floor: SessionId) -> usize {
        let mut alloc = self
            .request_allocator
            .write()
            .expect("request allocator lock");
        let retired = alloc.retire_unsettled_sessions_through(floor);
        self.billed_failure_receipts
            .write()
            .expect("billed failure receipts lock")
            .prune_through(floor);
        retired
    }

    /// Atomically allocates one strictly fresh monotonic [`RequestId`] for `session` above any
    /// retained, in-flight explicit, or allocator-reserved range, advancing `session`'s O(1)
    /// high-water mark directly so abandoned raw IDs never leak per-session sets or block
    /// retired-session pruning.
    pub fn try_allocate_request_id(&self, session: SessionId) -> Result<RequestId, PipelineError> {
        self.allocate_committed_single_request_id(session)
    }
}

/// Resolves a route hint matching either a configured `route_id` or `model` name against an
/// explicit `RoutingPolicy` snapshot rather than re-reading live mutable policy state.
pub(crate) fn resolve_route_or_model_in_policy(
    policy: &RoutingPolicy,
    hint: &str,
) -> Result<Option<ValidatedName>, PipelineError> {
    let trimmed = hint.trim();
    if trimmed.is_empty()
        || trimmed.eq_ignore_ascii_case("auto")
        || trimmed.eq_ignore_ascii_case("default")
    {
        return Ok(None);
    }
    if let Some(found) = policy
        .targets
        .iter()
        .find(|t| t.route_id.as_str() == trimmed || t.model.as_str() == trimmed)
    {
        return Ok(Some(found.route_id.clone()));
    }
    let valid = ValidatedName::new(trimmed.to_owned())
        .map_err(|e| PipelineError::InvalidInput(e.to_string()))?;
    Ok(Some(valid))
}

/// RAII drop guard that publishes `stop = true` on error or panic BEFORE the surrounding
/// semaphore permit is dropped and wakes queued batch workers.
pub(crate) struct BatchStopGuard {
    stop: Arc<AtomicBool>,
    armed: bool,
}

impl BatchStopGuard {
    pub(crate) fn new(stop: Arc<AtomicBool>) -> Self {
        Self { stop, armed: true }
    }

    pub(crate) fn disarm(&mut self) {
        self.armed = false;
    }
}

impl Drop for BatchStopGuard {
    fn drop(&mut self) {
        if self.armed {
            self.stop.store(true, Ordering::Release);
        }
    }
}

pub(crate) type PanickedWorkerLog =
    Arc<std::sync::Mutex<Vec<(SessionId, RequestId, TurnDispatchProgress)>>>;

/// RAII guard preserving a batch worker's request coordinates and recorded
/// [`TurnDispatchProgress`] if a verifier or downstream step panics after provider dispatch.
pub(crate) struct WorkerPanicGuard {
    session: SessionId,
    request_id: RequestId,
    progress: Arc<std::sync::Mutex<TurnDispatchProgress>>,
    panicked_workers: PanickedWorkerLog,
    dispatched_failed: Arc<AtomicBool>,
    armed: bool,
}

impl WorkerPanicGuard {
    pub(crate) fn new(
        session: SessionId,
        request_id: RequestId,
        progress: Arc<std::sync::Mutex<TurnDispatchProgress>>,
        panicked_workers: PanickedWorkerLog,
        dispatched_failed: Arc<AtomicBool>,
    ) -> Self {
        Self {
            session,
            request_id,
            progress,
            panicked_workers,
            dispatched_failed,
            armed: true,
        }
    }

    pub(crate) fn disarm(&mut self) {
        self.armed = false;
    }
}

impl Drop for WorkerPanicGuard {
    fn drop(&mut self) {
        if self.armed {
            let captured = self
                .progress
                .lock()
                .map(|g| *g)
                .unwrap_or(TurnDispatchProgress::DispatchedIndeterminate);
            if !matches!(captured, TurnDispatchProgress::PreDispatch) {
                self.dispatched_failed.store(true, Ordering::Release);
            }
            if let Ok(mut list) = self.panicked_workers.lock() {
                list.push((self.session, self.request_id, captured));
            }
        }
    }
}

fn max_floor_with_inflight(
    store_floor: Option<RequestId>,
    session: SessionId,
    in_flight: &BTreeSet<(SessionId, RequestId)>,
) -> Result<Option<RequestId>, PipelineError> {
    let max_active = in_flight
        .range((session, RequestId(0))..=(session, RequestId(u64::MAX)))
        .next_back()
        .map(|(_, r)| r.get());
    let inflight_floor = match max_active {
        Some(u64::MAX) => {
            return Err(PipelineError::Autopilot(
                AutopilotError::RequestIdExhausted { session },
            ));
        }
        Some(id) => Some(RequestId(id + 1)),
        None => None,
    };
    Ok(match (store_floor, inflight_floor) {
        (Some(a), Some(b)) => Some(if a.get() >= b.get() { a } else { b }),
        (a, b) => a.or(b),
    })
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

pub(super) struct PendingLeaseDropGuard<'a> {
    pub(super) core: Option<&'a mut PartitionCore>,
    pub(super) command_id: CommandId,
}

impl<'a> PendingLeaseDropGuard<'a> {
    pub(super) fn disarm(mut self) -> &'a mut PartitionCore {
        self.core.take().expect("core still owned by guard")
    }
}

impl Drop for PendingLeaseDropGuard<'_> {
    fn drop(&mut self) {
        if let Some(core) = self.core.take() {
            let _ = core.complete_lease_acquire(LeaseCompletion::Indeterminate {
                command_id: self.command_id,
            });
        }
    }
}

struct PendingAppendDropGuard<'a> {
    core: Option<&'a mut PartitionCore>,
    command_id: CommandId,
    promote_on_drop: Option<(
        &'a Arc<RwLock<SessionRequestAllocator>>,
        SessionId,
        RequestId,
    )>,
}

impl<'a> PendingAppendDropGuard<'a> {
    fn disarm(mut self) -> &'a mut PartitionCore {
        self.promote_on_drop = None;
        self.core.take().expect("core still owned by guard")
    }
}

impl Drop for PendingAppendDropGuard<'_> {
    fn drop(&mut self) {
        if let Some((allocator, session, request_id)) = self.promote_on_drop.take()
            && let Ok(mut alloc) = allocator.write()
        {
            let _ = alloc.mark_unsettled_used(session, request_id);
        }
        if let Some(core) = self.core.take() {
            let _ = core.complete_append(StorageCompletion::Indeterminate {
                command_id: self.command_id,
            });
        }
    }
}

/// Revokes `lease` from durable storage BEFORE clearing `PartitionCore::active_lease`.
///
/// Keeping `core.active_lease() == Some(lease)` across the awaited storage call guarantees that:
/// 1. Cancellation mid-`revoke_lease` leaves `LeaseReleaseGuard` able to observe and revoke the
///    exact same storage lease after re-acquiring `partition_lock`.
/// 2. An indeterminate `StorageError::IoFailure` never creates a split-brain where `core` clears
///    the lease while durable storage still rejects other sessions until expiry.
pub(super) async fn revoke_lease_storage_first(
    core: &mut PartitionCore,
    storage: &dyn AsyncPartitionStorage,
    lease: loup::LeaseToken,
) -> Result<(), StorageError> {
    if core.epoch() != lease.epoch {
        let _ = core.release_lease(lease);
        return Ok(());
    }
    match storage.revoke_lease(lease.epoch, lease).await {
        Ok(()) => {
            let _ = core.release_lease(lease);
            Ok(())
        }
        Err(StorageError::StaleEpoch { durable, .. }) => {
            let _ = core.release_lease(lease);
            Err(StorageError::StaleEpoch {
                presented: lease.epoch,
                durable,
            })
        }
        Err(err) => Err(err),
    }
}

pub(super) struct LeaseReleaseGuard {
    pub(super) partition_lock: Arc<Mutex<PartitionCore>>,
    pub(super) storage: Arc<dyn AsyncPartitionStorage>,
    pub(super) lease: loup::LeaseToken,
    pub(super) armed: bool,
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
                let _ = revoke_lease_storage_first(&mut core, storage.as_ref(), lease).await;
            });
        }
    }
}

pub(super) fn checked_range_len(start: Offset, end: Offset) -> Result<usize, PipelineError> {
    let delta = end.get().saturating_sub(start.get());
    usize::try_from(delta)
        .map_err(|_| PipelineError::Internal(format!("log range {delta} exceeds usize")))
}

pub(super) fn extract_cached_tool_calls(content: &str) -> (Vec<ToolCall>, String) {
    if content.trim_start().starts_with("{\"tool_calls\":")
        && let Ok(val) = serde_json::from_str::<serde_json::Value>(content)
        && let Some(arr) = val.get("tool_calls")
        && let Ok(calls) = serde_json::from_value::<Vec<ToolCall>>(arr.clone())
        && !calls.is_empty()
    {
        return (calls, "tool_calls".to_owned());
    }
    (Vec::new(), "stop".to_owned())
}

pub(crate) fn compile_inline_verifiers(
    specs: &[InlineVerifierSpec],
) -> Result<Vec<Arc<dyn RlvrVerifier>>, PipelineError> {
    const MAX_INLINE_VERIFIERS: usize = 16;
    if specs.len() > MAX_INLINE_VERIFIERS {
        return Err(PipelineError::InvalidInput(format!(
            "at most {MAX_INLINE_VERIFIERS} inline verifiers may be specified per request"
        )));
    }
    let mut seen = BTreeSet::new();
    let mut compiled = Vec::with_capacity(specs.len());
    for (idx, spec) in specs.iter().enumerate() {
        let verifier = spec.compile(idx).map_err(PipelineError::InvalidInput)?;
        if !seen.insert(verifier.id().clone()) {
            return Err(PipelineError::InvalidInput(format!(
                "duplicate inline verifier ID `{}`",
                verifier.id()
            )));
        }
        compiled.push(verifier);
    }
    Ok(compiled)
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

pub(super) fn elapsed_us(start: Instant) -> u64 {
    start.elapsed().as_micros().min(u128::from(u64::MAX)) as u64
}

/// Hard ceiling on buffered bytes in [`StreamingResponseSanitizer`] before forcing a bounded flush
/// or switching an unclosed PEM private key into O(1) end-marker suppression.
const MAX_STREAM_PENDING_BYTES: usize = 64 * 1024;
const STREAM_PEM_BEGIN: &str = "-----BEGIN ";
const STREAM_PEM_PRIVATE_KEY_TAIL: &str = "PRIVATE KEY-----";
const STREAM_MAX_PEM_LABEL_BYTES: usize = 48;

/// Bounded safe-prefix streaming redactor that prevents Wolfgang secret detectors from being
/// bypassed when sensitive tokens span multiple SSE `StreamDelta::Text` chunks.
struct StreamingResponseSanitizer {
    inspector: Option<crate::wolfgang::WolfgangInspector>,
    active: bool,
    pending: String,
    suppressing_pem_end: Option<String>,
}

impl StreamingResponseSanitizer {
    fn new(inspector: Option<crate::wolfgang::WolfgangInspector>) -> Self {
        let active = inspector
            .as_ref()
            .is_some_and(|w| w.config().mask_sensitive && w.config().mask_responses);
        Self {
            inspector,
            active,
            pending: String::new(),
            suppressing_pem_end: None,
        }
    }

    fn push(&mut self, chunk: &str) -> Option<String> {
        if chunk.is_empty() {
            return None;
        }
        if !self.active {
            return Some(chunk.to_owned());
        }

        let mut emitted = String::new();

        if let Some(end_marker) = self.suppressing_pem_end.clone() {
            self.pending.push_str(chunk);
            if let Some(pos) = self.pending.find(&end_marker) {
                self.pending.drain(..pos + end_marker.len());
                self.suppressing_pem_end = None;
            } else {
                let keep = end_marker.len().saturating_sub(1);
                if self.pending.len() > keep {
                    let mut drain_to = self.pending.len() - keep;
                    while drain_to < self.pending.len() && !self.pending.is_char_boundary(drain_to)
                    {
                        drain_to += 1;
                    }
                    self.pending.drain(..drain_to);
                }
                return None;
            }
        } else {
            self.pending.push_str(chunk);
        }

        let cut = safe_flush_prefix(&self.pending);
        if cut > 0 {
            let mut prefix: String = self.pending.drain(..cut).collect();
            if let Some(ref inspector) = self.inspector {
                let _ = inspector.sanitize_response_text(&mut prefix);
            }
            emitted.push_str(&prefix);
        }

        if self.pending.len() > MAX_STREAM_PENDING_BYTES {
            if let Some((pem_start, end_marker)) = find_unclosed_pem_private_key(&self.pending) {
                let mut before: String = self.pending.drain(..pem_start).collect();
                if !before.is_empty() {
                    if let Some(ref inspector) = self.inspector {
                        let _ = inspector.sanitize_response_text(&mut before);
                    }
                    emitted.push_str(&before);
                }
                emitted.push_str("[REDACTED:PRIVATE_KEY]");
                let keep = end_marker.len().saturating_sub(1);
                if self.pending.len() > keep {
                    let mut drain_to = self.pending.len() - keep;
                    while drain_to < self.pending.len() && !self.pending.is_char_boundary(drain_to)
                    {
                        drain_to += 1;
                    }
                    self.pending.drain(..drain_to);
                }
                self.suppressing_pem_end = Some(end_marker);
            } else {
                const OVERLAP_TAIL_BYTES: usize = 512;
                let mut flush_end = self.pending.len().saturating_sub(OVERLAP_TAIL_BYTES);
                while flush_end > 0 && !self.pending.is_char_boundary(flush_end) {
                    flush_end -= 1;
                }
                if flush_end > 0 {
                    let mut part: String = self.pending.drain(..flush_end).collect();
                    if let Some(ref inspector) = self.inspector {
                        let _ = inspector.sanitize_response_text(&mut part);
                    }
                    emitted.push_str(&part);
                }
            }
        }

        (!emitted.is_empty()).then_some(emitted)
    }

    fn finish(&mut self) -> Option<String> {
        if !self.active {
            return None;
        }
        if self.suppressing_pem_end.take().is_some() {
            self.pending.clear();
            return None;
        }
        if self.pending.is_empty() {
            return None;
        }
        let mut tail = std::mem::take(&mut self.pending);
        if let Some(ref inspector) = self.inspector {
            let _ = inspector.sanitize_response_text(&mut tail);
        }
        (!tail.is_empty()).then_some(tail)
    }
}

/// Finds the earliest unclosed `-----BEGIN <label>PRIVATE KEY-----` header in `text` and returns
/// `(start_offset, expected_end_marker)`.
fn find_unclosed_pem_private_key(text: &str) -> Option<(usize, String)> {
    let mut offset = 0usize;
    while let Some(rel) = text[offset..].find(STREAM_PEM_BEGIN) {
        let start = offset + rel;
        let after_begin = start + STREAM_PEM_BEGIN.len();
        let mut header_window_end = after_begin
            .saturating_add(STREAM_MAX_PEM_LABEL_BYTES + STREAM_PEM_PRIVATE_KEY_TAIL.len())
            .min(text.len());
        while header_window_end > after_begin && !text.is_char_boundary(header_window_end) {
            header_window_end -= 1;
        }
        if let Some(tail_rel) =
            text[after_begin..header_window_end].find(STREAM_PEM_PRIVATE_KEY_TAIL)
        {
            let label = &text[after_begin..after_begin + tail_rel];
            if label.len() <= STREAM_MAX_PEM_LABEL_BYTES
                && !label.contains('\n')
                && !label.contains('\r')
            {
                let body_start = after_begin + tail_rel + STREAM_PEM_PRIVATE_KEY_TAIL.len();
                let end_marker = format!("-----END {label}{STREAM_PEM_PRIVATE_KEY_TAIL}");
                if let Some(end_rel) = text[body_start..].find(&end_marker) {
                    offset = body_start + end_rel + end_marker.len();
                    continue;
                }
                return Some((start, end_marker));
            }
        }
        offset = after_begin;
    }
    None
}

/// Computes the largest UTF-8 byte boundary `cut <= text.len()` such that masking `text[..cut]`
/// produces the same output regardless of any bytes appended later in the stream.
fn safe_flush_prefix(text: &str) -> usize {
    let mut limit = text.len();
    let mut closed_pems: Vec<(usize, usize)> = Vec::new();

    // 1. Hold back any unclosed PEM private key block or potentially incomplete PEM header, and
    //    record closed PEM blocks so subsequent walk-back never splits mid-block.
    let mut offset = 0usize;
    while let Some(rel) = text[offset..].find(STREAM_PEM_BEGIN) {
        let start = offset + rel;
        let after_begin = start + STREAM_PEM_BEGIN.len();
        let max_hdr = STREAM_MAX_PEM_LABEL_BYTES + STREAM_PEM_PRIVATE_KEY_TAIL.len();
        let mut header_window_end = after_begin.saturating_add(max_hdr).min(text.len());
        while header_window_end > after_begin && !text.is_char_boundary(header_window_end) {
            header_window_end -= 1;
        }
        let header_slice = &text[after_begin..header_window_end];
        if let Some(tail_rel) = header_slice.find(STREAM_PEM_PRIVATE_KEY_TAIL) {
            let label = &header_slice[..tail_rel];
            if label.len() <= STREAM_MAX_PEM_LABEL_BYTES
                && !label.contains('\n')
                && !label.contains('\r')
            {
                let body_start = after_begin + tail_rel + STREAM_PEM_PRIVATE_KEY_TAIL.len();
                let end_marker = format!("-----END {label}{STREAM_PEM_PRIVATE_KEY_TAIL}");
                if let Some(end_rel) = text[body_start..].find(&end_marker) {
                    let end = body_start + end_rel + end_marker.len();
                    closed_pems.push((start, end));
                    offset = end;
                    continue;
                }
                limit = start;
                break;
            }
        } else if text.len() - after_begin < max_hdr
            && !header_slice.contains('\n')
            && !header_slice.contains('\r')
        {
            limit = start;
            break;
        }
        offset = after_begin;
    }

    // 2. Hold back any trailing partial prefix of `"-----BEGIN "`.
    let candidate = &text[..limit];
    for prefix_len in (1..STREAM_PEM_BEGIN.len()).rev() {
        if candidate.ends_with(&STREAM_PEM_BEGIN[..prefix_len]) {
            limit -= prefix_len;
            break;
        }
    }

    // 3. Walk back across trailing characters that could extend into a secret across a chunk
    //    boundary (API keys, JWTs, SSNs, emails, multi-group cards, and `Bearer <token>`).
    let mut rest = &text[..limit];
    let mut cut = 0usize;
    while let Some(last) = rest.chars().next_back() {
        if matches!(last, ' ' | '\t') {
            let before_ws = rest.trim_end_matches([' ', '\t']);
            if before_ws.ends_with(|c: char| c.is_ascii_digit()) {
                rest = before_ws;
                continue;
            }
            if before_ws.len() >= 6
                && before_ws.is_char_boundary(before_ws.len() - 6)
                && before_ws[before_ws.len() - 6..].eq_ignore_ascii_case("bearer")
                && before_ws[..before_ws.len() - 6]
                    .chars()
                    .next_back()
                    .is_none_or(|c| !c.is_ascii_alphanumeric())
            {
                rest = &before_ws[..before_ws.len() - 6];
                continue;
            }
            cut = rest.len();
            break;
        } else if last.is_ascii_alphanumeric()
            || matches!(last, '-' | '_' | '.' | '~' | '+' | '/' | '=' | '@')
        {
            rest = &rest[..rest.len() - last.len_utf8()];
        } else {
            cut = rest.len();
            break;
        }
    }

    // 4. Never cut strictly inside a closed PEM block (for example when step 2 backs up across
    //    the trailing `-----` of `-----END ... PRIVATE KEY-----`); snap before the block so it
    //    flushes atomically once the following delimiter or EOF arrives.
    for &(start, end) in closed_pems.iter().rev() {
        if start < cut && cut < end {
            cut = start;
        }
    }
    cut
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pipeline::GatewayConfig;
    use crate::pipeline::recovery::{
        load_policy_history, set_injected_post_rename_dir_sync_failure,
    };
    use crate::provider::{DeterministicLocalProvider, ProviderRegistry};
    use crate::storage::FilePartitionStorage;
    use crate::verifier::VerifierRegistry;
    use loup::{ChatResponse, ModelMessage, Role, TokenUsage};
    use std::time::Duration;

    struct ResetDirSyncFaultGuard;
    impl Drop for ResetDirSyncFaultGuard {
        fn drop(&mut self) {
            set_injected_post_rename_dir_sync_failure(None);
        }
    }

    fn make_wal_pipeline(dir: &std::path::Path) -> ServicePipeline {
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(DeterministicLocalProvider::new(
            ValidatedName::new("local").unwrap(),
            "ok",
        )));
        let policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: vec![RouteTarget {
                route_id: ValidatedName::new("r-primary").unwrap(),
                provider: ValidatedName::new("local").unwrap(),
                model: ValidatedName::new("m-1").unwrap(),
                max_context_tokens: 4_096,
                cost_in_micro_usd_per_1k: 1_000,
                cost_out_micro_usd_per_1k: 2_000,
                weight: 10,
                enabled: true,
            }],
        };
        let wal = FilePartitionStorage::open(dir, 64 * 1024).unwrap();
        ServicePipeline::open_file_wal(
            GatewayConfig::default(),
            wal,
            policy,
            providers,
            VerifierRegistry::default(),
        )
        .unwrap()
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn cancelled_recovery_blocking_worker_cannot_flip_policy_synced_after_later_recovery_fails()
     {
        let tmp_dir = std::env::temp_dir().join(format!(
            "lupum-cancel-recovery-sync-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir_all(&tmp_dir).unwrap();

        let pipeline = make_wal_pipeline(&tmp_dir);
        assert!(pipeline.policy_synced.load(Ordering::Acquire));

        // Hold `policy_tx_lock` on a dedicated OS thread so recovery A succeeds WAL fencing
        // (epoch 1 -> 2), sets `policy_synced = false`, and parks inside `spawn_blocking`
        // waiting on `policy_tx_lock` without holding a MutexGuard across an await point.
        let (locked_tx, locked_rx) = std::sync::mpsc::channel::<()>();
        let (release_tx, release_rx) = std::sync::mpsc::channel::<()>();
        let tx_lock_arc = Arc::clone(&pipeline.policy_tx_lock);
        let holder_thread = std::thread::spawn(move || {
            let _tx_hold = tx_lock_arc.lock().expect("policy tx lock");
            let _ = locked_tx.send(());
            let _ = release_rx.recv();
        });
        locked_rx.recv().unwrap();

        let pipe_a = pipeline.clone();
        let rec_a = tokio::spawn(async move { pipe_a.fence_leadership().await });

        let mut a_parked = false;
        for _ in 0..200 {
            if pipeline.leader_epoch.load(Ordering::Acquire) == 2
                && !pipeline.policy_synced.load(Ordering::Acquire)
            {
                a_parked = true;
                break;
            }
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
        assert!(
            a_parked,
            "recovery A must advance epoch to 2 and clear policy_synced before blocking"
        );

        // Cancel recovery A while its detached `spawn_blocking` worker is still waiting on
        // `policy_tx_lock` with a valid `policy.history.jsonl` on disk.
        rec_a.abort();
        let _ = rec_a.await;

        // Release `policy_tx_lock` so A's detached worker runs to completion on the good file.
        let _ = release_tx.send(());
        holder_thread.join().unwrap();
        // Wait for A's detached worker to finish by acquiring and releasing `policy_tx_lock`.
        tokio::time::sleep(Duration::from_millis(20)).await;
        let _drain = pipeline.policy_tx_lock.lock().expect("policy tx lock");
        drop(_drain);

        // A's detached worker MUST NOT have flipped `policy_synced` back to true!
        assert!(
            !pipeline.policy_synced.load(Ordering::Acquire),
            "cancelled recovery A's detached blocking worker must never publish policy_synced=true"
        );

        // Corrupt `policy.history.jsonl` and run recovery B (epoch 2 -> 3): B fails closed and
        // `policy_synced` remains false, blocking fresh dispatches.
        std::fs::write(tmp_dir.join("policy.history.jsonl"), "{corrupt-sidecar\n").unwrap();
        assert!(pipeline.fence_leadership().await.is_err());
        assert!(!pipeline.policy_synced.load(Ordering::Acquire));

        let req = ChatRequest {
            session: SessionId(8801),
            request_id: RequestId(1),
            messages: vec![ModelMessage::new(Role::User, "must fail closed")],
            max_output_tokens: 64,
            max_cost_micro_usd: None,
            route_hint: None,
            task_group: None,
            routing_seed: 1,
            prompt_tokens_upper_bound: None,
        };
        let err = pipeline.execute_message(req, &[]).await.unwrap_err();
        assert!(
            matches!(err, PipelineError::Internal(ref msg) if msg.contains("out of sync")),
            "dispatch must remain blocked while policy_synced is false, got: {err:?}"
        );

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }

    #[tokio::test]
    async fn post_rename_dir_sync_failure_disables_mutations_and_dispatch_until_recovery() {
        let tmp_dir = std::env::temp_dir().join(format!(
            "lupum-dir-sync-fault-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir_all(&tmp_dir).unwrap();

        let pipeline = make_wal_pipeline(&tmp_dir);

        {
            let _reset = ResetDirSyncFaultGuard;
            set_injected_post_rename_dir_sync_failure(Some(tmp_dir.clone()));

            // Mutation fails after atomic rename during parent directory sync.
            let err = pipeline
                .update_route(
                    "r-primary",
                    RoutePatch {
                        weight: Some(42),
                        enabled: None,
                        max_context_tokens: None,
                        cost_in_micro_usd_per_1k: None,
                        cost_out_micro_usd_per_1k: None,
                        reason: Some("fault-test".into()),
                        expected_policy_version: Some(1),
                    },
                )
                .unwrap_err();
            assert!(
                matches!(err, PipelineError::Internal(ref msg) if msg.contains("sync")),
                "post-rename dir sync failure must propagate as Internal error, got: {err:?}"
            );
        }

        // In-memory policy did NOT publish v2, durable file DOES contain renamed v2, and
        // `policy_synced` is now false so both mutations AND fresh dispatches fail closed.
        assert_eq!(pipeline.routing_policy_snapshot().version, PolicyVersion(1));
        assert!(!pipeline.policy_synced.load(Ordering::Acquire));
        let on_disk = load_policy_history(&tmp_dir).unwrap();
        assert_eq!(on_disk.last().unwrap().version, 2);

        let blocked_mut = pipeline
            .update_route(
                "r-primary",
                RoutePatch {
                    weight: Some(55),
                    enabled: None,
                    max_context_tokens: None,
                    cost_in_micro_usd_per_1k: None,
                    cost_out_micro_usd_per_1k: None,
                    reason: Some("must-not-reuse-v2".into()),
                    expected_policy_version: Some(1),
                },
            )
            .unwrap_err();
        assert!(
            matches!(blocked_mut, PipelineError::Internal(ref msg) if msg.contains("out of sync")),
            "subsequent policy mutation must stay disabled until recovery, got: {blocked_mut:?}"
        );

        let req = ChatRequest {
            session: SessionId(8802),
            request_id: RequestId(1),
            messages: vec![ModelMessage::new(Role::User, "blocked until reconciled")],
            max_output_tokens: 64,
            max_cost_micro_usd: None,
            route_hint: None,
            task_group: None,
            routing_seed: 1,
            prompt_tokens_upper_bound: None,
        };
        let blocked_msg = pipeline
            .execute_message(req.clone(), &[])
            .await
            .unwrap_err();
        assert!(
            matches!(blocked_msg, PipelineError::Internal(ref msg) if msg.contains("out of sync")),
            "dispatch must stay disabled until recovery reconciles policy history, got: {blocked_msg:?}"
        );

        // Leadership recovery reconciles durable v2 cleanly and re-enables dispatch + v2 -> v3.
        pipeline.fence_leadership().await.unwrap();
        assert!(pipeline.policy_synced.load(Ordering::Acquire));
        assert_eq!(pipeline.routing_policy_snapshot().version, PolicyVersion(2));
        assert_eq!(pipeline.routing_policy_snapshot().targets[0].weight, 42);
        pipeline.execute_message(req, &[]).await.unwrap();
        let v3 = pipeline
            .update_route(
                "r-primary",
                RoutePatch {
                    weight: Some(77),
                    enabled: None,
                    max_context_tokens: None,
                    cost_in_micro_usd_per_1k: None,
                    cost_out_micro_usd_per_1k: None,
                    reason: Some("post-recovery-v3".into()),
                    expected_policy_version: Some(2),
                },
            )
            .unwrap();
        assert_eq!(v3.version, 3);

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn recovery_and_concurrent_route_update_preserve_strictly_monotonic_policy_history() {
        let tmp_dir = std::env::temp_dir().join(format!(
            "lupum-recovery-vs-update-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir_all(&tmp_dir).unwrap();

        let gw_a = make_wal_pipeline(&tmp_dir);
        let gw_b = make_wal_pipeline(&tmp_dir);
        let v2 = gw_b
            .update_route(
                "r-primary",
                RoutePatch {
                    weight: Some(77),
                    enabled: None,
                    max_context_tokens: None,
                    cost_in_micro_usd_per_1k: None,
                    cost_out_micro_usd_per_1k: None,
                    reason: Some("peer-v2".into()),
                    expected_policy_version: Some(1),
                },
            )
            .unwrap();
        assert_eq!(v2.version, 2);

        // First fence discovers epoch 2; second fence activates epoch 3 and syncs v2.
        assert!(gw_a.fence_leadership().await.is_err());

        // Hold `policy_tx_lock` on a dedicated OS thread so recovery clears `policy_synced`
        // while a concurrent v1 route update queues behind `policy_tx_lock`.
        let (locked_tx, locked_rx) = std::sync::mpsc::channel::<()>();
        let (release_tx, release_rx) = std::sync::mpsc::channel::<()>();
        let tx_lock = Arc::clone(&gw_a.policy_tx_lock);
        let holder = std::thread::spawn(move || {
            let _g = tx_lock.lock().expect("policy tx lock");
            let _ = locked_tx.send(());
            let _ = release_rx.recv();
        });
        locked_rx.recv().unwrap();

        let a_for_fence = gw_a.clone();
        let fence_task = tokio::spawn(async move { a_for_fence.fence_leadership().await });
        let mut cleared = false;
        for _ in 0..200 {
            if !gw_a.policy_synced.load(Ordering::Acquire) {
                cleared = true;
                break;
            }
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
        assert!(cleared, "recovery must clear policy_synced before syncing");

        let a_for_patch = gw_a.clone();
        let patch_task = tokio::spawn(async move {
            a_for_patch
                .update_route_async(
                    "r-primary".into(),
                    RoutePatch {
                        weight: Some(33),
                        enabled: None,
                        max_context_tokens: None,
                        cost_in_micro_usd_per_1k: None,
                        cost_out_micro_usd_per_1k: None,
                        reason: Some("stale-v1-update".into()),
                        expected_policy_version: Some(1),
                    },
                )
                .await
        });
        tokio::time::sleep(Duration::from_millis(15)).await;

        let _ = release_tx.send(());
        holder.join().unwrap();

        fence_task.await.unwrap().unwrap();
        let patch_err = patch_task.await.unwrap().unwrap_err();
        assert!(
            matches!(
                patch_err,
                PipelineError::PolicyVersionConflict {
                    expected: 1,
                    current: 2,
                    ..
                }
            ) || matches!(patch_err, PipelineError::Internal(ref m) if m.contains("out of sync")),
            "stale v1 update racing recovery must fail cleanly, got: {patch_err:?}"
        );

        // Durable policy.history.jsonl must parse cleanly with strictly monotonic versions [1, 2].
        let hist = load_policy_history(&tmp_dir).unwrap();
        let versions: Vec<u64> = hist.iter().map(|r| r.version).collect();
        assert_eq!(versions, vec![1, 2]);
        assert_eq!(gw_a.routing_policy_snapshot().version, PolicyVersion(2));

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn admission_revalidates_policy_sync_under_partition_lock_after_wal_verification() {
        use crate::provider::{ModelProvider, ProviderFuture};
        use std::sync::atomic::AtomicUsize;

        struct CountingLocal(Arc<AtomicUsize>);
        impl ModelProvider for CountingLocal {
            fn name(&self) -> &str {
                "local"
            }
            fn complete<'a>(
                &'a self,
                target: &'a RouteTarget,
                _req: &'a ChatRequest,
            ) -> ProviderFuture<'a, ChatResponse> {
                self.0.fetch_add(1, Ordering::SeqCst);
                let provider = target.provider.clone();
                let model = target.model.clone();
                Box::pin(async move {
                    Ok(ChatResponse {
                        provider,
                        model,
                        content: "ok".into(),
                        usage: TokenUsage {
                            prompt_tokens: 4,
                            completion_tokens: 2,
                            cached_tokens: 0,
                        },
                        latency_us: 100,
                    })
                })
            }
        }

        let tmp_dir = std::env::temp_dir().join(format!(
            "lupum-admission-reval-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir_all(&tmp_dir).unwrap();

        let calls = Arc::new(AtomicUsize::new(0));
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(CountingLocal(Arc::clone(&calls))));
        let policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: vec![RouteTarget {
                route_id: ValidatedName::new("r-primary").unwrap(),
                provider: ValidatedName::new("local").unwrap(),
                model: ValidatedName::new("m-1").unwrap(),
                max_context_tokens: 4_096,
                cost_in_micro_usd_per_1k: 1_000,
                cost_out_micro_usd_per_1k: 2_000,
                weight: 10,
                enabled: true,
            }],
        };
        let wal = FilePartitionStorage::open(&tmp_dir, 64 * 1024).unwrap();
        let pipeline = ServicePipeline::open_file_wal(
            GatewayConfig::default(),
            wal,
            policy,
            providers,
            VerifierRegistry::default(),
        )
        .unwrap();

        // Hold OS `wal.lock` so `execute_message` takes the initial admission snapshot
        // (`policy_synced == true`), releases `partition_lock`, and parks on `verify_active_epoch`.
        let lock_file = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(tmp_dir.join("wal.lock"))
            .unwrap();
        lock_file.lock().unwrap();

        let req = ChatRequest {
            session: SessionId(8810),
            request_id: RequestId(1),
            messages: vec![ModelMessage::new(
                Role::User,
                "must fail after revalidation",
            )],
            max_output_tokens: 64,
            max_cost_micro_usd: None,
            route_hint: None,
            task_group: None,
            routing_seed: 1,
            prompt_tokens_upper_bound: None,
        };
        let pipe_for_msg = pipeline.clone();
        let req_clone = req.clone();
        let msg_task =
            tokio::spawn(async move { pipe_for_msg.execute_message(req_clone, &[]).await });

        // Wait until `msg_task` has inserted into `in_flight_requests` and is parked on `wal.lock`.
        let mut parked = false;
        for _ in 0..200 {
            if pipeline
                .in_flight_requests
                .read()
                .expect("in-flight lock")
                .contains(&(SessionId(8810), RequestId(1)))
            {
                parked = true;
                break;
            }
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
        assert!(parked);
        // Also ensure `msg_task` released `partition_lock` and is waiting inside `verify_active_epoch`.
        let _ = pipeline.metrics_snapshot().await;
        assert!(!msg_task.is_finished());

        // Simulate a concurrent post-rename directory-sync failure clearing `policy_synced` while
        // `verify_active_epoch` is blocked on `wal.lock` (epoch itself is unchanged!).
        pipeline.policy_synced.store(false, Ordering::Release);
        drop(lock_file);

        let err = msg_task.await.unwrap().unwrap_err();
        assert!(
            matches!(err, PipelineError::Internal(ref m) if m.contains("out of sync")),
            "revalidation under partition_lock must reject dispatch when policy_synced cleared mid-verification: {err:?}"
        );
        assert_eq!(
            calls.load(Ordering::SeqCst),
            0,
            "provider must never be called when post-verification revalidation observes !policy_synced"
        );

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }

    #[tokio::test]
    async fn autopilot_turn_fenced_or_revoked_before_admission_dispatches_zero_providers() {
        use loup::{ChatResponse, LeaseGeneration, LeaseToken, ModelMessage, Role, TokenUsage};
        use std::sync::atomic::AtomicUsize;

        struct CountingProvider(Arc<AtomicUsize>);
        impl crate::provider::ModelProvider for CountingProvider {
            fn name(&self) -> &str {
                "cnt-fenced"
            }
            fn complete<'a>(
                &'a self,
                target: &'a RouteTarget,
                _req: &'a ChatRequest,
            ) -> crate::provider::ProviderFuture<'a, ChatResponse> {
                self.0.fetch_add(1, Ordering::SeqCst);
                Box::pin(async move {
                    Ok(ChatResponse {
                        provider: target.provider.clone(),
                        model: target.model.clone(),
                        content: "must-not-run".into(),
                        usage: TokenUsage {
                            prompt_tokens: 5,
                            completion_tokens: 5,
                            cached_tokens: 0,
                        },
                        latency_us: 10,
                    })
                })
            }
        }

        let fence_dir = std::env::temp_dir().join(format!(
            "lupum-turn-fence-before-admit-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir_all(&fence_dir).unwrap();
        let calls = Arc::new(AtomicUsize::new(0));
        let mut providers = ProviderRegistry::new();
        providers.register(Arc::new(CountingProvider(Arc::clone(&calls))));
        let policy = RoutingPolicy {
            version: PolicyVersion(1),
            targets: vec![RouteTarget {
                route_id: ValidatedName::new("r-fenced").unwrap(),
                provider: ValidatedName::new("cnt-fenced").unwrap(),
                model: ValidatedName::new("m-1").unwrap(),
                max_context_tokens: 4_096,
                cost_in_micro_usd_per_1k: 1_000,
                cost_out_micro_usd_per_1k: 2_000,
                weight: 10,
                enabled: true,
            }],
        };
        let wal = FilePartitionStorage::open(&fence_dir, 64 * 1024).unwrap();
        let pipeline = ServicePipeline::open_file_wal(
            GatewayConfig::default(),
            wal.clone(),
            policy,
            providers,
            VerifierRegistry::default(),
        )
        .unwrap();

        // 1. Install an epoch-1 autopilot turn lease (as captured by `next_command`), then fence
        //    leadership to epoch 2 BEFORE admission runs -> StaleEpoch with 0 provider calls.
        let stale_lease = LeaseToken {
            epoch: Epoch(1),
            holder: SessionId(910),
            generation: LeaseGeneration(1),
            expires_at: Tick(1_000),
        };
        AsyncPartitionStorage::install_lease(&wal, Epoch(1), stale_lease, Tick(1))
            .await
            .unwrap();
        let new_epoch = pipeline.fence_leadership().await.unwrap();
        assert_eq!(new_epoch, Epoch(2));

        let opts = CompletionOptions::default();
        let err = pipeline
            .execute_message_with_lease_tracked(
                ChatRequest {
                    session: SessionId(910),
                    request_id: RequestId(1),
                    messages: vec![ModelMessage::new(Role::User, "fenced turn")],
                    max_output_tokens: 64,
                    max_cost_micro_usd: None,
                    route_hint: None,
                    task_group: None,
                    routing_seed: 1,
                    prompt_tokens_upper_bound: None,
                },
                &[],
                &[],
                &opts,
                None,
                Some(stale_lease),
                None,
                None,
                None,
                None,
                None,
                None,
                None,
                None,
            )
            .await
            .expect_err(
                "turn carrying revoked epoch-1 lease after fencing to epoch 2 must fail at admission",
            );
        assert!(
            matches!(err, PipelineError::Storage(StorageError::StaleEpoch { .. })),
            "expected StaleEpoch at admission, got {err:?}"
        );
        assert_eq!(
            calls.load(Ordering::SeqCst),
            0,
            "provider MUST NOT be dispatched for a turn whose lease was fenced before admission"
        );

        // 2. Same-epoch revocation before admission -> LeaseRejected with 0 provider calls.
        let revoked_lease = LeaseToken {
            epoch: Epoch(2),
            holder: SessionId(911),
            generation: LeaseGeneration(1),
            expires_at: Tick(1_000),
        };
        AsyncPartitionStorage::install_lease(&wal, Epoch(2), revoked_lease, Tick(2))
            .await
            .unwrap();
        AsyncPartitionStorage::revoke_lease(&wal, Epoch(2), revoked_lease)
            .await
            .unwrap();
        let err2 = pipeline
            .execute_message_with_lease_tracked(
                ChatRequest {
                    session: SessionId(911),
                    request_id: RequestId(1),
                    messages: vec![ModelMessage::new(Role::User, "revoked turn")],
                    max_output_tokens: 64,
                    max_cost_micro_usd: None,
                    route_hint: None,
                    task_group: None,
                    routing_seed: 1,
                    prompt_tokens_upper_bound: None,
                },
                &[],
                &[],
                &opts,
                None,
                Some(revoked_lease),
                None,
                None,
                None,
                None,
                None,
                None,
                None,
                None,
            )
            .await
            .expect_err("turn carrying revoked same-epoch lease must fail at admission");
        assert!(
            matches!(err2, PipelineError::Storage(StorageError::LeaseRejected)),
            "expected LeaseRejected at admission, got {err2:?}"
        );
        assert_eq!(
            calls.load(Ordering::SeqCst),
            0,
            "provider MUST NOT be dispatched after same-epoch lease revocation"
        );

        // 3. Installed but expired lease (logical tick advanced past `expires_at` while token
        //    remains in `active_lease`) -> LeaseRejected at admission with 0 provider calls.
        let now_before_install = pipeline.next_tick();
        let expiring_lease = LeaseToken {
            epoch: Epoch(2),
            holder: SessionId(912),
            generation: LeaseGeneration(2),
            expires_at: Tick(now_before_install.get() + 2),
        };
        AsyncPartitionStorage::install_lease(
            &wal,
            Epoch(2),
            expiring_lease,
            Tick(now_before_install.get() + 1),
        )
        .await
        .unwrap();
        // Advance shared logical tick past `expiring_lease.expires_at` while lease stays installed.
        while pipeline.next_tick().get() < expiring_lease.expires_at.get() {}
        let err3 = pipeline
            .execute_message_with_lease_tracked(
                ChatRequest {
                    session: SessionId(912),
                    request_id: RequestId(1),
                    messages: vec![ModelMessage::new(Role::User, "expired turn")],
                    max_output_tokens: 64,
                    max_cost_micro_usd: None,
                    route_hint: None,
                    task_group: None,
                    routing_seed: 1,
                    prompt_tokens_upper_bound: None,
                },
                &[],
                &[],
                &opts,
                None,
                Some(expiring_lease),
                None,
                None,
                None,
                None,
                None,
                None,
                None,
                None,
            )
            .await
            .expect_err("turn carrying installed but expired lease must fail at admission");
        assert!(
            matches!(err3, PipelineError::Storage(StorageError::LeaseRejected)),
            "expected LeaseRejected for expired lease at admission, got {err3:?}"
        );
        assert_eq!(
            calls.load(Ordering::SeqCst),
            0,
            "provider MUST NOT be dispatched for an installed but expired lease"
        );

        let _ = std::fs::remove_dir_all(&fence_dir);
    }

    #[test]
    fn streaming_response_sanitizer_masks_chunk_split_secrets_and_flushes_prose() {
        let mut cfg = crate::wolfgang::WolfgangConfig::audit_preset();
        cfg.mask_sensitive = true;
        cfg.mask_responses = true;
        let inspector = crate::wolfgang::WolfgangInspector::new(cfg).unwrap();

        let stream_one_byte_at_a_time = |input: &str| -> (String, Vec<String>) {
            let mut san = StreamingResponseSanitizer::new(Some(inspector.clone()));
            let mut chunks = Vec::new();
            for ch in input.chars() {
                let mut buf = [0u8; 4];
                let s = ch.encode_utf8(&mut buf);
                if let Some(emitted) = san.push(s) {
                    chunks.push(emitted);
                }
            }
            if let Some(tail) = san.finish() {
                chunks.push(tail);
            }
            (chunks.concat(), chunks)
        };

        // 1. OpenAI API key split 1 char at a time.
        let (out, _) =
            stream_one_byte_at_a_time("Here is sk-proj-abcdefghijklmnopqrstuvwxyz1234567890 done.");
        assert!(out.contains("[REDACTED:API_KEY]"), "got: {out}");
        assert!(!out.contains("abcdefghijklmnopqrstuvwxyz"), "got: {out}");

        // 2. Authorization Bearer JWT split 1 char at a time.
        let jwt =
            "eyJhbGciOiJIUzI1NiIsInR5cCI6IkpXVCJ9.eyJzdWIiOiIxMjM0NTY3ODkwIn0.signature12345678";
        let (out, _) = stream_one_byte_at_a_time(&format!("Authorization: Bearer {jwt} ok"));
        assert!(out.contains("[REDACTED:BEARER_TOKEN]"), "got: {out}");
        assert!(!out.contains("eyJhbGciOiJIUzI1Ni"), "got: {out}");
        assert!(!out.contains("signature12345678"), "got: {out}");

        // 3. Luhn payment card split across spaces.
        let (out, _) = stream_one_byte_at_a_time("Pay with 4111 1111 1111 1111 today.");
        assert!(out.contains("[REDACTED:PAYMENT_CARD]"), "got: {out}");
        assert!(!out.contains("4111"), "got: {out}");

        // 4. US SSN split at hyphens.
        let (out, _) = stream_one_byte_at_a_time("SSN 123-45-6789.");
        assert!(out.contains("[REDACTED:US_SSN]"), "got: {out}");
        assert!(!out.contains("123-45-6789"), "got: {out}");

        // 5a. Closed PEM private key split 1 char at a time.
        let pem_closed = "Lead -----BEGIN RSA PRIVATE KEY-----\nMIIEpAIBAAKCAQEA\n-----END RSA PRIVATE KEY-----\nTail ";
        let (out, _) = stream_one_byte_at_a_time(pem_closed);
        assert_eq!(out, "Lead [REDACTED:PRIVATE_KEY]\nTail ");

        // 5b. Truncated PEM private key at EOF.
        let pem_trunc = "Lead -----BEGIN PRIVATE KEY-----\nSECRETBODYDATA";
        let (out, _) = stream_one_byte_at_a_time(pem_trunc);
        assert_eq!(out, "Lead [REDACTED:PRIVATE_KEY]");

        // 5c. Adversarial > 64 KiB PEM body stays bounded in O(1) memory and resumes after END.
        let mut big_san = StreamingResponseSanitizer::new(Some(inspector.clone()));
        let mut big_out = String::new();
        if let Some(s) = big_san.push("Before -----BEGIN RSA PRIVATE KEY-----\n") {
            big_out.push_str(&s);
        }
        let body_chunk = "A".repeat(4096);
        for _ in 0..24 {
            if let Some(s) = big_san.push(&body_chunk) {
                big_out.push_str(&s);
            }
            assert!(
                big_san.pending.len() <= MAX_STREAM_PENDING_BYTES + body_chunk.len(),
                "pending buffer grew unbounded: {}",
                big_san.pending.len()
            );
        }
        if let Some(s) = big_san.push("\n-----END RSA PRIVATE KEY-----\nAfter ") {
            big_out.push_str(&s);
        }
        if let Some(s) = big_san.finish() {
            big_out.push_str(&s);
        }
        assert_eq!(big_out, "Before [REDACTED:PRIVATE_KEY]\nAfter ");

        // 6. Multi-byte UTF-8 text (CJK + emoji) split per scalar never panics and passes intact.
        let utf8_msg = "Hello 世界 🚀 café résumé!";
        let (out, _) = stream_one_byte_at_a_time(utf8_msg);
        assert_eq!(out, utf8_msg);

        // 7. Normal prose with spaces flushes incrementally before EOF.
        let (out, chunks) = stream_one_byte_at_a_time("Alpha beta gamma delta ");
        assert_eq!(out, "Alpha beta gamma delta ");
        assert!(
            chunks.len() >= 3,
            "expected incremental flushes before EOF, got {chunks:?}"
        );

        // 8. Zero buffering when response masking is disabled.
        let mut off_cfg = crate::wolfgang::WolfgangConfig::audit_preset();
        off_cfg.mask_responses = false;
        let off_inspector = crate::wolfgang::WolfgangInspector::new(off_cfg).unwrap();
        let mut off_san = StreamingResponseSanitizer::new(Some(off_inspector));
        assert_eq!(off_san.push("sk-proj"), Some("sk-proj".to_owned()));
        assert_eq!(off_san.finish(), None);
    }
}
