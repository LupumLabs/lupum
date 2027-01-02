//! Bounded, Wolfgang- and `wolves::spoor`-guarded multi-step tool-using agent loop (`POST /v1/agents/run`).

use std::time::Instant;

use beowulf::PolicyEnforcer;
use loup::{ChatRequest, RoutingPolicy, ValidatedName};
use serde_json::{Value, json};
use wolves::{
    BudgetCeiling, Capability, CapabilitySet, DEFAULT_MAX_TOOL_ARG_BYTES, DataClassification,
    Integrity, PolicyGrant, PrincipalId, Reach, SourceSet, Spoor, ToolPolicy,
};

use super::core::{SpoorPolicyPreflight, compile_inline_verifiers, elapsed_us, record_spoor_rise};
use super::{PipelineError, ServicePipeline};
use crate::provider::{CompletionOptions, ToolChoice};
use crate::tools::{
    AgentHaltReason, AgentRunReport, AgentRunRequest, AgentSpoorSnapshot, AgentStepRecord,
    AgentToolInvocationRecord, MAX_AGENT_STEPS, MAX_AGENT_TOOL_CALLS, MAX_TOOL_OUTPUT_BYTES,
    builtin_tool_spoor_profile, compute_agent_trace_sha256, execute_builtin_tool,
    label_json_value_for_spoor, label_text_for_spoor, merge_trusted_analyzer_evidence,
    sanitize_json_value_for_tool_output, truncate_utf8_bytes,
};

const MAX_SANITIZED_CALL_ID_BYTES: usize = 64;

/// Sanitizes provider-controlled tool call IDs before interpolating them into `Role::Tool` frames
/// so hostile IDs cannot inject newlines, framing brackets, or prompt instructions.
fn sanitize_tool_call_id(raw: &str, fallback_idx: usize) -> String {
    let mut out = String::with_capacity(raw.len().min(MAX_SANITIZED_CALL_ID_BYTES));
    for byte in raw.bytes().take(MAX_SANITIZED_CALL_ID_BYTES) {
        if byte.is_ascii_alphanumeric() || matches!(byte, b'.' | b'_' | b'-' | b':') {
            out.push(char::from(byte));
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.bytes().all(|b| b == b'_') {
        format!("call_{fallback_idx}")
    } else {
        out
    }
}

impl ServicePipeline {
    /// Executes a bounded, Wolfgang- and `wolves::spoor`-guarded multi-step tool-using agent loop
    /// (`POST /v1/agents/run`).
    ///
    /// Every model step inherits `lupe` pre-commit metering, provider trust-boundary spoor
    /// filtering, host-attenuated `beowulf` tool/egress enforcement, `wolves::spoor` monotonic
    /// trail tracking, RLVR verification, and WAL commit.
    pub async fn run_agent(&self, req: AgentRunRequest) -> Result<AgentRunReport, PipelineError> {
        if req.goal.trim().is_empty() && req.initial_messages.is_empty() {
            return Err(PipelineError::InvalidInput(
                "agent run requires a non-empty goal or initial_messages".into(),
            ));
        }
        if req.max_steps == 0 || req.max_steps > MAX_AGENT_STEPS {
            return Err(PipelineError::InvalidInput(format!(
                "max_steps must be in 1..={MAX_AGENT_STEPS}"
            )));
        }
        if req.max_tool_calls == 0 || req.max_tool_calls > MAX_AGENT_TOOL_CALLS {
            return Err(PipelineError::InvalidInput(format!(
                "max_tool_calls must be in 1..={MAX_AGENT_TOOL_CALLS}"
            )));
        }
        if req.max_output_tokens == 0 {
            return Err(PipelineError::InvalidInput(
                "max_output_tokens must be >= 1".into(),
            ));
        }
        let (tool_defs, allowed_set) = {
            let registry = self.tools.read().expect("tools lock");
            let known: std::collections::BTreeSet<String> = registry
                .list_descriptors()
                .into_iter()
                .map(|d| d.name)
                .collect();
            for tool_name in req.tool_clearances.keys() {
                if !known.contains(tool_name) {
                    return Err(PipelineError::InvalidInput(format!(
                        "unknown tool `{tool_name}` in tool_clearances"
                    )));
                }
            }
            registry
                .resolve_definitions(req.allowed_tools.as_deref())
                .map_err(PipelineError::InvalidInput)?
        };

        let spoor_inspector = self.build_spoor_inspector()?;

        // Authoritative host policy grant governing agent tool authority (including DataEgress).
        // Per-request flags can only opt in within this host grant, never widen it.
        let host_grant = self.effective_plugin_host_grant();

        let session = req.session.unwrap_or_else(|| self.allocate_session_id());
        let task_group = match req.task_group {
            Some(tg) => tg,
            None => ValidatedName::new(format!("agent-{}", session.get()))
                .map_err(|e| PipelineError::InvalidInput(e.to_string()))?,
        };

        let mut messages = Vec::new();
        if let Some(sys) = req.system_prompt
            && !sys.trim().is_empty()
        {
            messages.push(loup::ModelMessage {
                role: loup::Role::System,
                content: sys,
            });
        }
        messages.extend(req.initial_messages);
        if !req.goal.trim().is_empty() {
            messages.push(loup::ModelMessage {
                role: loup::Role::User,
                content: req.goal,
            });
        }

        let options = CompletionOptions {
            temperature: req.temperature,
            top_p: req.top_p,
            stop: Vec::new(),
            tools: tool_defs,
            tool_choice: if allowed_set.is_empty() {
                None
            } else {
                Some(ToolChoice::Auto)
            },
            response_format: None,
        };
        options.validate().map_err(PipelineError::InvalidInput)?;
        let compiled_inline = compile_inline_verifiers(&req.inline_verifiers)?;

        let mut steps = Vec::new();
        let mut total_tool_calls: u32 = 0;
        let mut total_tokens: u64 = 0;
        let mut total_cost_micro_usd: u64 = 0;
        let mut budget_reserved_cost_micro_usd: u64 = 0;
        let mut final_reply: Option<String> = None;
        let mut final_verified_pass = false;
        let mut halt_reason = AgentHaltReason::MaxStepsReached;
        let input_spoor =
            self.classify_turn_inputs(req.spoor_floor, &messages, Some(&task_group), &options)?;
        let mut trail = input_spoor.trail;
        let mut spoor_rises = input_spoor.rises;
        let require_local_for_confidential = input_spoor.require_local_for_confidential;

        for step_index in 0..req.max_steps {
            if let Some(cap) = req.max_cost_micro_usd
                && budget_reserved_cost_micro_usd >= cap
            {
                halt_reason = AgentHaltReason::CostBudgetExceeded;
                break;
            }
            let filtered_policy = match self.spoor_preflight_policy_on(
                None,
                trail.current(),
                req.route_hint.as_ref(),
                require_local_for_confidential,
            ) {
                SpoorPolicyPreflight::Unrestricted => None,
                SpoorPolicyPreflight::Filtered(policy) => Some(policy),
                SpoorPolicyPreflight::DeniedBySpoor => {
                    let conf =
                        crate::tools::data_classification_str(trail.current().confidentiality());
                    self.record_spoor_flow_denial(
                        "agent",
                        Some(session.get()),
                        AgentSpoorSnapshot::from_spoor(trail.current()),
                        &format!(
                            "agent routing denied: no admissible local provider for {conf} data under wolves::spoor trust-boundary policy"
                        ),
                    );
                    halt_reason = AgentHaltReason::SpoorFlowDenied;
                    break;
                }
            };
            let step_cost_cap = req
                .max_cost_micro_usd
                .map(|cap| cap.saturating_sub(budget_reserved_cost_micro_usd));
            let request_lease = match self.allocate_single_lease(session) {
                Ok(lease) => lease,
                Err(err) => {
                    if !steps.is_empty() || total_tool_calls > 0 {
                        return Err(PipelineError::batch_partial_from_cause(
                            steps.len(),
                            total_tool_calls > 0,
                            err,
                        ));
                    }
                    return Err(err);
                }
            };
            let request_id = request_lease.id();
            let prompt_bound = RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16);
            let chat_req = ChatRequest {
                session,
                request_id,
                route_hint: req.route_hint.clone(),
                messages: messages.clone(),
                max_output_tokens: req.max_output_tokens,
                max_cost_micro_usd: step_cost_cap,
                routing_seed: req.routing_seed.wrapping_add(u64::from(step_index)),
                task_group: Some(task_group.clone()),
                prompt_tokens_upper_bound: prompt_bound,
            };
            let outcome = self
                .execute_sequential_step(
                    chat_req,
                    &req.selected_verifiers,
                    &compiled_inline,
                    &options,
                    filtered_policy.as_ref(),
                    Some(&request_lease),
                    steps.len(),
                    total_tool_calls > 0,
                    Some((trail.current(), spoor_rises)),
                )
                .await?;
            drop(request_lease);
            let ep = &outcome.episode;
            let step_tokens = ep.total_tokens();
            total_tokens = total_tokens.saturating_add(step_tokens);
            total_cost_micro_usd = total_cost_micro_usd.saturating_add(ep.cost_micro_usd);
            if outcome.usage_measured {
                budget_reserved_cost_micro_usd =
                    budget_reserved_cost_micro_usd.saturating_add(ep.cost_micro_usd);
            } else if let Some(cap) = req.max_cost_micro_usd {
                // An unmeasured turn (for example a tool-only response omitting upstream usage)
                // leaves cumulative spend unsettled; consume the remaining cumulative reservation
                // so the loop never dispatches another paid turn above `max_cost_micro_usd`.
                budget_reserved_cost_micro_usd = cap;
            }
            let verified_pass = ep.all_verifiers_passed();
            let mean_score_bps = ep.mean_score_bps();

            // Keep synthetic tool envelopes out of user-visible assistant text so denied tool
            // arguments are never leaked via `assistant_content` or `final_reply`.
            let mut assistant_content = if outcome.assistant_text_is_synthetic_tool_envelope {
                String::new()
            } else {
                ep.response.content.clone()
            };
            {
                let mut raiser = trail.raiser();
                // Raise with pre-masking label captured before Wolfgang response scrubbing, plus
                // any findings on the stored assistant text (covers deduplicated replay).
                record_spoor_rise(&mut raiser, outcome.raw_assistant_spoor, &mut spoor_rises);
                record_spoor_rise(&mut raiser, outcome.raw_verifier_spoor, &mut spoor_rises);
                if !assistant_content.is_empty() {
                    record_spoor_rise(
                        &mut raiser,
                        label_text_for_spoor(&assistant_content, &spoor_inspector),
                        &mut spoor_rises,
                    );
                }
            }

            if outcome.tool_calls.is_empty() {
                final_reply = Some(assistant_content.clone());
                final_verified_pass = verified_pass;
                steps.push(AgentStepRecord {
                    step_index,
                    episode_id: ep.episode_id.get(),
                    route_id: ep.route_id.as_str().to_owned(),
                    model: ep.response.model.as_str().to_owned(),
                    finish_reason: outcome.finish_reason,
                    verified_pass,
                    mean_score_bps,
                    total_tokens: step_tokens,
                    cost_micro_usd: ep.cost_micro_usd,
                    assistant_content,
                    tool_invocations: Vec::new(),
                });
                halt_reason = AgentHaltReason::Completed;
                break;
            }

            if !assistant_content.is_empty() {
                messages.push(loup::ModelMessage {
                    role: loup::Role::Assistant,
                    content: assistant_content.clone(),
                });
            }

            let mut invocations = Vec::with_capacity(outcome.tool_calls.len());
            let mut step_halt: Option<AgentHaltReason> = None;

            for (call_idx, call) in outcome.tool_calls.iter().enumerate() {
                // Reconcile `call.raw_arguments` and `call.arguments` into ONE validated
                // representation so a custom provider cannot smuggle different content in raw JSON.
                let safe_call_id = sanitize_tool_call_id(&call.id, call_idx);
                let id_label = label_text_for_spoor(&call.id, &spoor_inspector);
                let name_label = label_text_for_spoor(&call.name, &spoor_inspector);
                let parsed_arg_label =
                    label_json_value_for_spoor(&call.arguments, &spoor_inspector);
                let (canonical_raw_args, args_consistent, extra_raw_label) =
                    if !call.raw_arguments.trim().is_empty() {
                        match serde_json::from_str::<Value>(&call.raw_arguments) {
                            Ok(parsed_raw) if parsed_raw == call.arguments => {
                                let over_cap = call.raw_arguments.len()
                                    > spoor_inspector.config().max_scan_bytes;
                                let extra = if over_cap {
                                    Spoor::new(
                                        DataClassification::Restricted,
                                        Integrity::Untrusted,
                                        SourceSet::EMPTY,
                                    )
                                } else {
                                    Spoor::PRISTINE
                                };
                                (call.raw_arguments.clone(), true, extra)
                            }
                            Ok(parsed_raw) => {
                                let raw_val_label =
                                    label_json_value_for_spoor(&parsed_raw, &spoor_inspector);
                                let raw_txt_label =
                                    label_text_for_spoor(&call.raw_arguments, &spoor_inspector);
                                (
                                    call.raw_arguments.clone(),
                                    false,
                                    raw_val_label.join(raw_txt_label).join(Spoor::new(
                                        DataClassification::Public,
                                        Integrity::Untrusted,
                                        SourceSet::EMPTY,
                                    )),
                                )
                            }
                            Err(_) => {
                                let raw_txt_label =
                                    label_text_for_spoor(&call.raw_arguments, &spoor_inspector);
                                (
                                    call.raw_arguments.clone(),
                                    false,
                                    raw_txt_label.join(Spoor::new(
                                        DataClassification::Public,
                                        Integrity::Untrusted,
                                        SourceSet::EMPTY,
                                    )),
                                )
                            }
                        }
                    } else {
                        let serialized_args = serde_json::to_string(&call.arguments)
                            .unwrap_or_else(|_| "{}".to_owned());
                        (serialized_args, true, Spoor::PRISTINE)
                    };

                let call_meta_label = id_label
                    .join(name_label)
                    .join(parsed_arg_label)
                    .join(extra_raw_label);
                {
                    let mut raiser = trail.raiser();
                    record_spoor_rise(&mut raiser, call_meta_label, &mut spoor_rises);
                }

                let safe_refused_args = if !args_consistent
                    || call_meta_label.confidentiality() >= DataClassification::Confidential
                {
                    json!({ "redacted": true })
                } else {
                    call.arguments.clone()
                };

                if !allowed_set.contains(&call.name) {
                    invocations.push(AgentToolInvocationRecord {
                        call_id: safe_call_id,
                        tool_name: call.name.clone(),
                        arguments: safe_refused_args,
                        succeeded: false,
                        output: format!(
                            "error: tool `{}` is not permitted by this agent run's allowlist",
                            call.name
                        ),
                        output_truncated: false,
                        wolfgang_redactions: 0,
                        elapsed_us: 0,
                        spoor_violations: Vec::new(),
                    });
                    step_halt = Some(AgentHaltReason::ToolNotAllowed);
                    break;
                }
                if total_tool_calls >= req.max_tool_calls {
                    invocations.push(AgentToolInvocationRecord {
                        call_id: safe_call_id,
                        tool_name: call.name.clone(),
                        arguments: safe_refused_args,
                        succeeded: false,
                        output: format!(
                            "error: agent exceeded max_tool_calls budget ({})",
                            req.max_tool_calls
                        ),
                        output_truncated: false,
                        wolfgang_redactions: 0,
                        elapsed_us: 0,
                        spoor_violations: Vec::new(),
                    });
                    step_halt = Some(AgentHaltReason::MaxToolCallsReached);
                    break;
                }
                if !args_consistent {
                    invocations.push(AgentToolInvocationRecord {
                        call_id: safe_call_id,
                        tool_name: call.name.clone(),
                        arguments: json!({ "redacted": true }),
                        succeeded: false,
                        output: format!(
                            "error: spoor flow denied for `{}`: inconsistent raw_arguments and parsed arguments",
                            call.name
                        ),
                        output_truncated: false,
                        wolfgang_redactions: 0,
                        elapsed_us: 0,
                        spoor_violations: vec![
                            "inconsistent_tool_arguments".to_owned(),
                        ],
                    });
                    step_halt = Some(AgentHaltReason::SpoorFlowDenied);
                    break;
                }

                let custom_handler = self
                    .tools
                    .read()
                    .expect("tools lock")
                    .get(&call.name)
                    .cloned();
                let profile = custom_handler.as_ref().map_or_else(
                    || builtin_tool_spoor_profile(&call.name),
                    |h| h.spoor_profile(),
                );
                let effective_clearance = req
                    .tool_clearances
                    .get(&call.name)
                    .map_or(profile.accepts, |narrower| {
                        profile.accepts.attenuate(*narrower)
                    });

                // 1. Check `wolves::spoor` information-flow clearance against the running trail.
                let current_spoor = trail.current();
                if let Err(denial) = effective_clearance.admit(current_spoor) {
                    let violations: Vec<String> =
                        denial.violations().map(|v| v.to_string()).collect();
                    let detail = format!("tool `{}`: spoor flow denied: {denial}", call.name);
                    self.record_spoor_flow_denial(
                        "agent",
                        Some(session.get()),
                        AgentSpoorSnapshot::from_spoor(current_spoor),
                        &detail,
                    );
                    invocations.push(AgentToolInvocationRecord {
                        call_id: safe_call_id,
                        tool_name: call.name.clone(),
                        arguments: json!({ "redacted": true }),
                        succeeded: false,
                        output: format!("error: spoor flow denied for `{}`: {denial}", call.name),
                        output_truncated: false,
                        wolfgang_redactions: 0,
                        elapsed_us: 0,
                        spoor_violations: violations,
                    });
                    step_halt = Some(AgentHaltReason::SpoorFlowDenied);
                    break;
                }

                // 2. Enforce host-attenuated `wolves` capability/egress/masking policy and RFC 8259
                //    JSON argument sanitization via `beowulf::PolicyEnforcer`.
                //    The request's `allow_external_egress` flag can only opt in within `host_grant`;
                //    it can never grant `Capability::DataEgress` when the host has not granted it.
                let is_external_egress = effective_clearance.reach() == Reach::External;
                let mut requested_caps = CapabilitySet::from_atom(Capability::ToolInvoke);
                if req.allow_external_egress {
                    requested_caps = requested_caps.with(Capability::DataEgress);
                }
                let policy_cfg = self
                    .wolfgang
                    .as_ref()
                    .map(|inspector| inspector.config().clone())
                    .unwrap_or_default();
                let prior_calls_u16 = u16::try_from(total_tool_calls).unwrap_or(u16::MAX);
                let tool_policy_res =
                    ToolPolicy::allow_only([call.name.as_str()], DEFAULT_MAX_TOOL_ARG_BYTES)
                        .map_err(|err| format!("invalid tool policy: {err}"))
                        .and_then(|tool_policy| {
                            let request_grant = PolicyGrant {
                                principal: PrincipalId::new("lupum-agent")
                                    .expect("static principal"),
                                capabilities: requested_caps,
                                max_egress_classification: effective_clearance
                                    .ceiling()
                                    .confidentiality(),
                                tool_policy,
                                budget: BudgetCeiling {
                                    max_cost_micro_usd: None,
                                    max_tokens: None,
                                    max_tool_calls: u16::try_from(req.max_tool_calls).ok(),
                                },
                            };
                            let effective_grant = host_grant
                                .attenuate(&request_grant)
                                .map_err(|err| format!("host grant attenuation failed: {err}"))?;
                            PolicyEnforcer::new(effective_grant, policy_cfg)
                                .map_err(|err| format!("invalid tool enforcer: {err}"))
                        });
                let admitted_args: Value = match tool_policy_res {
                    Ok(enforcer) => match enforcer.enforce_tool_call(
                        &call.name,
                        &canonical_raw_args,
                        current_spoor.confidentiality(),
                        is_external_egress,
                        prior_calls_u16,
                    ) {
                        Ok(permit) => {
                            if crate::lupum_plugin::registry::wolfgang_blocks_truncated_scans(
                                enforcer.inspector().config(),
                            ) && permit.security_report().scan_truncated
                            {
                                invocations.push(AgentToolInvocationRecord {
                                    call_id: safe_call_id,
                                    tool_name: call.name.clone(),
                                    arguments: json!({ "redacted": true }),
                                    succeeded: false,
                                    output: format!(
                                        "error: policy denied `{}`: tool arguments exceeded wolfgang scan ceiling under blocking policy",
                                        call.name
                                    ),
                                    output_truncated: false,
                                    wolfgang_redactions: 0,
                                    elapsed_us: 0,
                                    spoor_violations: vec!["tool_args_scan_truncated".to_owned()],
                                });
                                step_halt = Some(AgentHaltReason::SpoorFlowDenied);
                                break;
                            }
                            let (admitted, _, _) = permit.into_parts();
                            match serde_json::from_str::<Value>(admitted.arguments_json()) {
                                Ok(parsed) => parsed,
                                Err(_) => {
                                    invocations.push(AgentToolInvocationRecord {
                                        call_id: safe_call_id,
                                        tool_name: call.name.clone(),
                                        arguments: json!({ "redacted": true }),
                                        succeeded: false,
                                        output: format!(
                                            "error: policy denied `{}`: sanitized arguments failed JSON decode",
                                            call.name
                                        ),
                                        output_truncated: false,
                                        wolfgang_redactions: 0,
                                        elapsed_us: 0,
                                        spoor_violations: vec![
                                            "tool_args_invalid_json".to_owned(),
                                        ],
                                    });
                                    step_halt = Some(AgentHaltReason::SpoorFlowDenied);
                                    break;
                                }
                            }
                        }
                        Err(rejection) => {
                            invocations.push(AgentToolInvocationRecord {
                                call_id: safe_call_id,
                                tool_name: call.name.clone(),
                                arguments: json!({ "redacted": true }),
                                succeeded: false,
                                output: format!(
                                    "error: egress/tool policy denied `{}`: {rejection}",
                                    call.name
                                ),
                                output_truncated: false,
                                wolfgang_redactions: 0,
                                elapsed_us: 0,
                                spoor_violations: vec![rejection.to_string()],
                            });
                            step_halt = Some(AgentHaltReason::SpoorFlowDenied);
                            break;
                        }
                    },
                    Err(err_msg) => {
                        invocations.push(AgentToolInvocationRecord {
                            call_id: safe_call_id,
                            tool_name: call.name.clone(),
                            arguments: json!({ "redacted": true }),
                            succeeded: false,
                            output: format!("error: policy denied `{}`: {err_msg}", call.name),
                            output_truncated: false,
                            wolfgang_redactions: 0,
                            elapsed_us: 0,
                            spoor_violations: vec![err_msg],
                        });
                        step_halt = Some(AgentHaltReason::SpoorFlowDenied);
                        break;
                    }
                };

                total_tool_calls = total_tool_calls.saturating_add(1);
                let t_tool = Instant::now();
                let raw_result = if let Some(handler) = custom_handler {
                    handler.execute(admitted_args.clone()).await
                } else {
                    let dispatch_args = merge_trusted_analyzer_evidence(
                        &call.name,
                        admitted_args.clone(),
                        &call.arguments,
                    );
                    execute_builtin_tool(self, &call.name, dispatch_args)
                };
                let tool_elapsed = elapsed_us(t_tool);

                // Label decoded JSON values and raw error strings BEFORE serialization or masking,
                // and structurally sanitize decoded values BEFORE JSON serialization whenever
                // `mask_sensitive` is enabled (independent of `mask_responses`, since tool outputs
                // become `Role::Tool` model ingress on subsequent turns) so escaped whitespace
                // (such as `\n123-45-6789`) cannot evade text-only ingress masking.
                let mut wolfgang_redactions = 0usize;
                let mut sanitization_failed = false;
                let (succeeded, mut serialized, decoded_output_label) = match raw_result {
                    Ok(val) => {
                        let decoded_label = label_json_value_for_spoor(&val, &spoor_inspector);
                        let clean_val = if let Some(inspector) = &self.wolfgang
                            && inspector.config().mask_sensitive
                        {
                            match sanitize_json_value_for_tool_output(val, inspector) {
                                Ok((sanitized, count)) => {
                                    wolfgang_redactions = count;
                                    sanitized
                                }
                                Err(()) => {
                                    sanitization_failed = true;
                                    json!({
                                        "error": "tool output failed structural sanitization"
                                    })
                                }
                            }
                        } else {
                            val
                        };
                        let text =
                            serde_json::to_string(&clean_val).unwrap_or_else(|_| "{}".to_owned());
                        (true, text, decoded_label)
                    }
                    Err(mut err) => {
                        let err_label = label_text_for_spoor(&err, &spoor_inspector);
                        if let Some(inspector) = &self.wolfgang
                            && inspector.config().mask_sensitive
                        {
                            if err.len() > inspector.config().max_scan_bytes {
                                sanitization_failed = true;
                                err =
                                    "tool error exceeded structural sanitization bounds".to_owned();
                            } else {
                                let mask = beowulf::mask_sensitive_text(
                                    &err,
                                    inspector.config().mask_emails,
                                );
                                if !mask.redactions.is_empty() {
                                    wolfgang_redactions = mask.redactions.len();
                                    err = mask.redacted_text;
                                }
                            }
                        }
                        let text = json!({ "error": err }).to_string();
                        (false, text, err_label)
                    }
                };
                if let Some(inspector) = &self.wolfgang
                    && inspector.config().mask_sensitive
                    && !sanitization_failed
                {
                    let mask =
                        beowulf::mask_sensitive_text(&serialized, inspector.config().mask_emails);
                    if !mask.redactions.is_empty() {
                        wolfgang_redactions =
                            wolfgang_redactions.saturating_add(mask.redactions.len());
                        serialized = mask.redacted_text;
                    }
                }

                let mut raw_output_label = profile.emits.join(decoded_output_label);
                if sanitization_failed {
                    raw_output_label = raw_output_label.join(Spoor::new(
                        DataClassification::Restricted,
                        Integrity::Untrusted,
                        SourceSet::EMPTY,
                    ));
                }

                let (bounded_output, output_truncated) =
                    truncate_utf8_bytes(&serialized, MAX_TOOL_OUTPUT_BYTES);
                let output_label = if output_truncated {
                    raw_output_label.join(Spoor::new(
                        DataClassification::Public,
                        Integrity::Untrusted,
                        SourceSet::EMPTY,
                    ))
                } else {
                    raw_output_label
                };
                {
                    let mut raiser = trail.raiser();
                    record_spoor_rise(&mut raiser, output_label, &mut spoor_rises);
                }

                messages.push(loup::ModelMessage {
                    role: loup::Role::Tool,
                    content: format!(
                        "[tool:{} id={}]\n{}",
                        call.name, safe_call_id, bounded_output
                    ),
                });
                invocations.push(AgentToolInvocationRecord {
                    call_id: safe_call_id,
                    tool_name: call.name.clone(),
                    arguments: admitted_args,
                    succeeded,
                    output: bounded_output,
                    output_truncated,
                    wolfgang_redactions,
                    elapsed_us: tool_elapsed,
                    spoor_violations: Vec::new(),
                });
            }

            if step_halt == Some(AgentHaltReason::SpoorFlowDenied) && !assistant_content.is_empty()
            {
                let (scrubbed, _) = spoor_inspector.inspect_text(&assistant_content);
                assistant_content = scrubbed;
            }

            final_reply = if assistant_content.is_empty() {
                None
            } else {
                Some(assistant_content.clone())
            };
            final_verified_pass = verified_pass;
            steps.push(AgentStepRecord {
                step_index,
                episode_id: ep.episode_id.get(),
                route_id: ep.route_id.as_str().to_owned(),
                model: ep.response.model.as_str().to_owned(),
                finish_reason: outcome.finish_reason,
                verified_pass,
                mean_score_bps,
                total_tokens: step_tokens,
                cost_micro_usd: ep.cost_micro_usd,
                assistant_content,
                tool_invocations: invocations,
            });

            if let Some(reason) = step_halt {
                halt_reason = reason;
                break;
            }
        }

        let spoor_trail = AgentSpoorSnapshot::from_spoor(trail.current());
        let trace_sha256 = compute_agent_trace_sha256(
            session.get(),
            task_group.as_str(),
            halt_reason,
            &spoor_trail,
            spoor_rises,
            &steps,
        );
        let status = if halt_reason == AgentHaltReason::Completed {
            "completed".to_owned()
        } else {
            "halted".to_owned()
        };

        Ok(AgentRunReport {
            session_id: session.get(),
            task_group: task_group.as_str().to_owned(),
            status,
            halt_reason,
            steps_executed: steps.len() as u32,
            total_tool_calls,
            total_tokens,
            total_cost_micro_usd,
            final_reply,
            final_verified_pass,
            steps,
            spoor_trail,
            spoor_rises,
            trace_sha256,
        })
    }
}
