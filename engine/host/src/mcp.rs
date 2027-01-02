//! Standard Model Context Protocol (MCP) JSON-RPC 2.0 server bridge (`POST /v1/mcp`).
//!
//! Exposes Lupum's [`crate::tools::ToolRegistry`] (all built-in deterministic engineering
//! tools plus custom [`crate::tools::ToolHandler`] plugins) over MCP JSON-RPC 2.0
//! (`initialize`, `ping`, `tools/list`, `tools/call`) with:
//! - raw-wire `arguments` preservation via [`serde_json::value::RawValue`] on HTTP and
//!   [`handle_mcp_json`] so `beowulf` enforces exact duplicate-key rejection before
//!   `serde_json::Value` normalization;
//! - `wolves::spoor` `Clearance::admit` enforcement over decoded tool arguments and optional
//!   caller-supplied `_meta.spoor_floor`, with a `spoor_inspector` floor at least as strict as
//!   [`WolfgangConfig::audit_preset`];
//! - host-attenuated `beowulf::PolicyEnforcer::enforce_tool_call` (RFC 8259 unescaped JSON
//!   scanning, sensitive masking, `ToolPolicy`, and least-privilege `DataEgress` gating);
//! - monotonic `spoor_output` propagation (`call_spoor ⊔ emits ⊔ decoded_output`) and
//!   pre-serialization structural output and error sanitization (independent of `mask_responses`
//!   whenever `mask_sensitive` is enabled);
//! - secret-redacted JSON-RPC error diagnostics and Ethos security-block auditing.

use std::time::Instant;

use beowulf::{PolicyEnforcer, bound_redacted_diagnostic};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json, value::RawValue};
use wolves::{
    BudgetCeiling, Capability, CapabilitySet, Clearance, DataClassification, Integrity,
    PolicyGrant, PrincipalId, Reach, SourceId, SourceSet, Spoor, ToolPolicy, WolfgangConfig,
};

use crate::ethos::{
    DeliberationKind, EthicalPosition, MisalignmentCategory, MisalignmentFinding,
    MisalignmentSeverity, RecordEthosDeedRequest, VirtueRow,
};
use crate::helena::NotificationEventKind;
use crate::lupum_plugin::registry::wolfgang_blocks_truncated_scans;
use crate::pipeline::ServicePipeline;
use crate::tools::{
    AgentSpoorSnapshot, MAX_TOOL_OUTPUT_BYTES, ToolSpoorProfile, builtin_tool_definitions,
    builtin_tool_spoor_profile, execute_builtin_tool, label_json_value_for_spoor,
    label_text_for_spoor, merge_trusted_analyzer_evidence, sanitize_json_value_for_tool_output,
    truncate_utf8_bytes,
};
use crate::wolfgang::WolfgangInspector;

/// Supported Model Context Protocol specification version.
pub const MCP_PROTOCOL_VERSION: &str = "2024-11-05";

/// Incoming JSON-RPC 2.0 MCP request envelope (`POST /v1/mcp`).
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct McpRequest {
    /// Must equal `"2.0"`.
    pub jsonrpc: String,
    /// Optional request identifier echoed verbatim in the response.
    #[serde(default)]
    pub id: Option<Value>,
    /// MCP method name (`"initialize"`, `"ping"`, `"tools/list"`, `"tools/call"`).
    pub method: String,
    /// Optional method parameters object.
    #[serde(default)]
    pub params: Option<Value>,
}

/// Wire-preserving JSON-RPC 2.0 MCP request used by HTTP `POST /v1/mcp` and [`handle_mcp_json`]
/// so `tools/call` arguments reach `beowulf` without prior `serde_json::Value` key collapsing.
#[derive(Debug, Deserialize)]
pub(crate) struct WireMcpRequest {
    pub(crate) jsonrpc: String,
    #[serde(default)]
    pub(crate) id: Option<Value>,
    pub(crate) method: String,
    #[serde(default)]
    pub(crate) params: Option<Box<RawValue>>,
}

#[derive(Debug, Deserialize)]
struct WireToolCallParams {
    #[serde(default)]
    name: Option<Value>,
    #[serde(default)]
    arguments: Option<Box<RawValue>>,
    #[serde(default, rename = "_meta")]
    meta: Option<Value>,
}

/// JSON-RPC 2.0 structured error payload returned inside [`McpResponse`].
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct McpError {
    /// Standard JSON-RPC 2.0 or MCP error code (`-32600`, `-32601`, `-32602`, `-32003`).
    pub code: i32,
    /// Concise human-readable error message.
    pub message: String,
    /// Optional structured diagnostic payload.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub data: Option<Value>,
}

/// JSON-RPC 2.0 MCP response envelope returned by [`handle_mcp_request`].
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct McpResponse {
    /// Always `"2.0"`.
    pub jsonrpc: String,
    /// Echoed request identifier (or `null` when omitted).
    pub id: Value,
    /// Successful JSON-RPC result payload.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub result: Option<Value>,
    /// Structured JSON-RPC error payload.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<McpError>,
}

impl McpResponse {
    fn ok(id: Value, result: Value) -> Self {
        Self {
            jsonrpc: "2.0".to_owned(),
            id,
            result: Some(result),
            error: None,
        }
    }

    fn err(id: Value, code: i32, message: impl Into<String>, data: Option<Value>) -> Self {
        Self {
            jsonrpc: "2.0".to_owned(),
            id,
            result: None,
            error: Some(McpError {
                code,
                message: message.into(),
                data,
            }),
        }
    }
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct McpSpoorFloor {
    confidentiality: DataClassification,
    integrity: Integrity,
    #[serde(default)]
    sources: Vec<u8>,
}

impl McpSpoorFloor {
    fn into_spoor(self) -> Result<Spoor, String> {
        let mut set = SourceSet::EMPTY;
        for raw in self.sources {
            let sid = SourceId::new(raw).ok_or_else(|| {
                format!(
                    "invalid spoor source id {raw}; expected 0..={}",
                    wolves::spoor::MAX_SOURCES - 1
                )
            })?;
            set = set.with(sid);
        }
        Ok(Spoor::new(self.confidentiality, self.integrity, set))
    }
}

fn clearance_meta_json(clearance: Clearance) -> Value {
    let barred: Vec<u8> = clearance
        .barred_sources()
        .iter()
        .map(SourceId::index)
        .collect();
    json!({
        "max_confidentiality": clearance.ceiling().confidentiality(),
        "min_integrity": clearance.min_integrity(),
        "reach": clearance.reach(),
        "barred_sources": barred
    })
}

fn spoor_profile_meta_json(profile: ToolSpoorProfile) -> Value {
    json!({
        "emits": AgentSpoorSnapshot::from_spoor(profile.emits),
        "accepts": clearance_meta_json(profile.accepts)
    })
}

fn parse_meta_spoor_floor(meta: Option<&Value>) -> Result<Spoor, String> {
    match meta {
        None | Some(Value::Null) => Ok(Spoor::PRISTINE),
        Some(Value::Object(obj)) => match obj.get("spoor_floor") {
            None | Some(Value::Null) => Ok(Spoor::PRISTINE),
            Some(raw_floor) => serde_json::from_value::<McpSpoorFloor>(raw_floor.clone())
                .map_err(|err| {
                    bound_redacted_diagnostic(&format!("invalid _meta.spoor_floor: {err}"), 160)
                })
                .and_then(McpSpoorFloor::into_spoor),
        },
        Some(_) => Err("tools/call `_meta` must be a JSON object".to_owned()),
    }
}

fn parse_meta_call_context(meta: Option<&Value>) -> Result<(Spoor, Option<String>), String> {
    let floor = parse_meta_spoor_floor(meta)?;
    let sid = match meta {
        Some(Value::Object(obj)) => match obj.get("session_id") {
            None | Some(Value::Null) => None,
            Some(Value::String(s))
                if !s.is_empty()
                    && s.len() <= 128
                    && !s.chars().any(|c| c.is_control() || c.is_whitespace()) =>
            {
                Some(s.clone())
            }
            Some(_) => return Err("invalid _meta.session_id".to_owned()),
        },
        _ => None,
    };
    Ok((floor, sid))
}

fn record_mcp_block_audit(pipeline: &ServicePipeline, safe_tool_name: &str, summary: &str) {
    let _ = pipeline.emit_acoustic_notification(
        NotificationEventKind::SecurityWolfgangBlock,
        "wolfgang:mcp_tool_call",
        format!("Blocked unsafe MCP tool `{safe_tool_name}`: {summary}"),
        None,
    );
    let _ = pipeline.ethos_record_deed(RecordEthosDeedRequest {
        agent_id: "mcp-client".to_owned(),
        matter: format!("Wolfgang blocked MCP tool `{safe_tool_name}`: {summary}"),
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
            detail: format!("Wolfgang blocked MCP tool call `{safe_tool_name}`: {summary}"),
        }],
    });
}

/// Disposes of an arbitrarily nested or wide `serde_json::Value` iteratively in O(depth)
/// auxiliary memory (draining owning iterators one child at a time without duplicating sibling
/// arrays or maps) so neither deep nor wide trees can overflow the stack or exhaust memory.
pub(crate) fn drop_json_value_iteratively(root: Value) {
    enum DropFrame {
        Array(std::vec::IntoIter<Value>),
        Object(serde_json::map::IntoIter),
    }

    fn push_container(val: Value, stack: &mut Vec<DropFrame>) {
        match val {
            Value::Array(items) => stack.push(DropFrame::Array(items.into_iter())),
            Value::Object(map) => stack.push(DropFrame::Object(map.into_iter())),
            _ => {}
        }
    }

    let mut stack = Vec::new();
    push_container(root, &mut stack);
    while let Some(top) = stack.last_mut() {
        let next = match top {
            DropFrame::Array(it) => it.next(),
            DropFrame::Object(it) => it.next().map(|(_, v)| v),
        };
        match next {
            Some(child) => push_container(child, &mut stack),
            None => {
                stack.pop();
            }
        }
    }
}

/// Dispatches one JSON-RPC 2.0 MCP request encoded as a JSON string, preserving raw `arguments`
/// bytes for duplicate-key enforcement and returning the serialized [`McpResponse`] JSON string.
pub async fn handle_mcp_json(pipeline: &ServicePipeline, request_json: &str) -> String {
    let resp = match serde_json::from_str::<WireMcpRequest>(request_json) {
        Ok(req) => handle_mcp_wire_request(pipeline, req).await,
        Err(err) => McpResponse::err(
            Value::Null,
            -32700,
            bound_redacted_diagnostic(&format!("parse error: {err}"), 160),
            None,
        ),
    };
    serde_json::to_string(&resp).unwrap_or_else(|_| {
        "{\"jsonrpc\":\"2.0\",\"id\":null,\"error\":{\"code\":-32603,\"message\":\"serialization error\"}}".to_owned()
    })
}

/// Dispatches one wire-level JSON-RPC 2.0 MCP request, preserving raw `tools/call` argument bytes
/// through `beowulf::PolicyEnforcer` before `serde_json::Value` decoding can collapse duplicate keys.
pub(crate) async fn handle_mcp_wire_request(
    pipeline: &ServicePipeline,
    req: WireMcpRequest,
) -> McpResponse {
    let id = req.id.unwrap_or(Value::Null);
    if req.jsonrpc != "2.0" {
        return McpResponse::err(
            id,
            -32600,
            "invalid jsonrpc version; expected \"2.0\"",
            None,
        );
    }

    match req.method.as_str() {
        "initialize" => initialize_response(id),
        "notifications/initialized" | "ping" => McpResponse::ok(id, json!({})),
        "tools/list" => tools_list_response(pipeline, id),
        "tools/call" => {
            let Some(raw_params) = req.params.as_deref() else {
                return McpResponse::err(
                    id,
                    -32602,
                    "tools/call requires params object with `name` and optional `arguments`",
                    None,
                );
            };
            let trimmed_params = raw_params.get().trim();
            if !trimmed_params.starts_with('{') {
                return McpResponse::err(
                    id,
                    -32602,
                    "tools/call requires params object with `name` and optional `arguments`",
                    None,
                );
            }
            let parsed_params: WireToolCallParams = match serde_json::from_str(trimmed_params) {
                Ok(params) => params,
                Err(err) => {
                    return McpResponse::err(
                        id,
                        -32602,
                        bound_redacted_diagnostic(
                            &format!("invalid tools/call params: {err}"),
                            160,
                        ),
                        None,
                    );
                }
            };
            let Some(name) = parsed_params
                .name
                .as_ref()
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
            else {
                return McpResponse::err(id, -32602, "tools/call requires non-empty `name`", None);
            };
            let raw_args_json = match parsed_params.arguments.as_deref() {
                None => "{}".to_owned(),
                Some(raw) => {
                    let trimmed = raw.get().trim();
                    if trimmed == "null" {
                        "{}".to_owned()
                    } else if trimmed.starts_with('{') {
                        trimmed.to_owned()
                    } else {
                        return McpResponse::err(
                            id,
                            -32602,
                            "tools/call `arguments` must be a JSON object",
                            None,
                        );
                    }
                }
            };
            let call_ctx = match parse_meta_call_context(parsed_params.meta.as_ref()) {
                Ok(ctx) => ctx,
                Err(msg) => return McpResponse::err(id, -32602, msg, None),
            };
            let arguments: Value = match serde_json::from_str(&raw_args_json) {
                Ok(val @ Value::Object(_)) => val,
                _ => {
                    return McpResponse::err(
                        id,
                        -32602,
                        "tools/call `arguments` must be a JSON object",
                        None,
                    );
                }
            };
            execute_mcp_tool_call(pipeline, id, name, arguments, raw_args_json, call_ctx).await
        }
        other => McpResponse::err(
            id,
            -32601,
            format!("method not found: {}", bound_redacted_diagnostic(other, 80)),
            None,
        ),
    }
}

/// Dispatches one JSON-RPC 2.0 MCP request against `pipeline`'s [`crate::tools::ToolRegistry`].
pub async fn handle_mcp_request(pipeline: &ServicePipeline, req: McpRequest) -> McpResponse {
    let id = req.id.unwrap_or(Value::Null);
    if req.jsonrpc != "2.0" {
        return McpResponse::err(
            id,
            -32600,
            "invalid jsonrpc version; expected \"2.0\"",
            None,
        );
    }

    match req.method.as_str() {
        "initialize" => initialize_response(id),
        "notifications/initialized" | "ping" => McpResponse::ok(id, json!({})),
        "tools/list" => tools_list_response(pipeline, id),
        "tools/call" => {
            let Some(params) = req.params.as_ref().and_then(Value::as_object) else {
                return McpResponse::err(
                    id,
                    -32602,
                    "tools/call requires params object with `name` and optional `arguments`",
                    None,
                );
            };
            let Some(name) = params
                .get("name")
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
            else {
                return McpResponse::err(id, -32602, "tools/call requires non-empty `name`", None);
            };
            let arguments = match params.get("arguments") {
                None | Some(Value::Null) => json!({}),
                Some(val @ Value::Object(_)) => val.clone(),
                Some(_) => {
                    return McpResponse::err(
                        id,
                        -32602,
                        "tools/call `arguments` must be a JSON object",
                        None,
                    );
                }
            };
            let call_ctx = match parse_meta_call_context(params.get("_meta")) {
                Ok(ctx) => ctx,
                Err(msg) => return McpResponse::err(id, -32602, msg, None),
            };
            let raw_args_json = match serde_json::to_string(&arguments) {
                Ok(text) => text,
                Err(_) => {
                    return McpResponse::err(
                        id,
                        -32602,
                        "failed to encode tools/call arguments as JSON",
                        None,
                    );
                }
            };
            execute_mcp_tool_call(pipeline, id, name, arguments, raw_args_json, call_ctx).await
        }
        other => McpResponse::err(
            id,
            -32601,
            format!("method not found: {}", bound_redacted_diagnostic(other, 80)),
            None,
        ),
    }
}

fn initialize_response(id: Value) -> McpResponse {
    McpResponse::ok(
        id,
        json!({
            "protocolVersion": MCP_PROTOCOL_VERSION,
            "capabilities": {
                "tools": { "listChanged": false }
            },
            "serverInfo": {
                "name": "lupum",
                "version": env!("CARGO_PKG_VERSION")
            }
        }),
    )
}

fn tools_list_response(pipeline: &ServicePipeline, id: Value) -> McpResponse {
    let tools: Vec<Value> = pipeline
        .list_tools_with_spoor()
        .into_iter()
        .map(|(t, profile)| {
            json!({
                "name": t.name,
                "description": t.description,
                "inputSchema": t.parameters,
                "_meta": {
                    "spoor": spoor_profile_meta_json(profile)
                }
            })
        })
        .collect();
    McpResponse::ok(id, json!({ "tools": tools }))
}

async fn execute_mcp_tool_call(
    pipeline: &ServicePipeline,
    id: Value,
    name: &str,
    arguments: Value,
    raw_args_json: String,
    (caller_floor, session_scope): (Spoor, Option<String>),
) -> McpResponse {
    let safe_name = bound_redacted_diagnostic(name, 80);

    // Resolve tool once so existence and handler dispatch cannot diverge.
    let custom_handler = pipeline.get_custom_tool(name);
    let is_builtin =
        custom_handler.is_none() && builtin_tool_definitions().iter().any(|d| d.name == name);
    if custom_handler.is_none() && !is_builtin {
        return McpResponse::err(id, -32602, format!("unknown MCP tool `{safe_name}`"), None);
    }

    let profile = custom_handler
        .as_ref()
        .map(|h| h.spoor_profile())
        .unwrap_or_else(|| builtin_tool_spoor_profile(name));

    // Spoor classification always runs at least as strictly as `audit_preset()` so partial
    // enforcement configs (e.g. `mask_sensitive = false`) never weaken confidentiality or
    // integrity classification.
    let spoor_cfg = match pipeline.wolfgang_inspector() {
        Some(inspector) => inspector
            .config()
            .strictest(&WolfgangConfig::audit_preset()),
        None => WolfgangConfig::audit_preset(),
    };
    let spoor_inspector = WolfgangInspector::new(spoor_cfg).unwrap_or_else(|_| {
        WolfgangInspector::new(WolfgangConfig::audit_preset())
            .expect("static audit preset is always valid")
    });

    // 1. Label decoded JSON arguments BEFORE enforcement so escaped newlines, object keys,
    //    and bare numeric cards cannot evade spoor classification, then join caller floor.
    let decoded_args_spoor = label_json_value_for_spoor(&arguments, &spoor_inspector);
    let call_spoor = caller_floor.join(decoded_args_spoor);

    if let Err(denial) = profile.accepts.admit(call_spoor) {
        let violations: Vec<String> = denial.violations().map(|v| v.to_string()).collect();
        let summary = format!("spoor flow denied: {}", violations.join(", "));
        let snapshot = AgentSpoorSnapshot::from_spoor(call_spoor);
        record_mcp_block_audit(pipeline, &safe_name, &summary);
        pipeline.record_spoor_flow_denial(
            "mcp",
            None,
            snapshot.clone(),
            &format!("tool `{safe_name}`: {summary}"),
        );
        return McpResponse::err(
            id,
            -32003,
            "wolves spoor policy blocked MCP tool call",
            Some(json!({
                "tool": safe_name,
                "violations": violations,
                "call_spoor": snapshot
            })),
        );
    }

    // 2. Enforce host-attenuated `wolves` capability/egress policy and RFC 8259 structural
    //    JSON validation/duplicate-key rejection/masking over the raw wire argument bytes via
    //    `beowulf::PolicyEnforcer`.
    let host_grant = pipeline.effective_plugin_host_grant();
    let is_external_egress = profile.accepts.reach() == Reach::External;
    let mut requested_caps = CapabilitySet::from_atom(Capability::ToolInvoke);
    if is_external_egress {
        requested_caps = requested_caps.with(Capability::DataEgress);
    }
    let policy_cfg = pipeline
        .wolfgang_inspector()
        .map(|inspector| inspector.config().clone())
        .unwrap_or_default();
    let blocking_truncated = wolfgang_blocks_truncated_scans(&policy_cfg);
    let max_output_scan_bytes = policy_cfg.max_scan_bytes;
    let effective_max_arg_bytes = if blocking_truncated {
        host_grant
            .tool_policy
            .max_arg_bytes
            .min(max_output_scan_bytes)
    } else {
        host_grant.tool_policy.max_arg_bytes
    };

    let enforcer_res = ToolPolicy::allow_only([name], effective_max_arg_bytes)
        .map_err(|err| format!("invalid tool policy: {err}"))
        .and_then(|tool_policy| {
            let request_grant = PolicyGrant {
                principal: PrincipalId::new("lupum-mcp").expect("static principal"),
                capabilities: requested_caps,
                max_egress_classification: profile.accepts.ceiling().confidentiality(),
                tool_policy,
                budget: BudgetCeiling::default(),
            };
            let effective_grant = host_grant
                .attenuate(&request_grant)
                .map_err(|err| format!("host grant attenuation failed: {err}"))?;
            PolicyEnforcer::new(effective_grant, policy_cfg)
                .map_err(|err| format!("invalid tool enforcer: {err}"))
        });

    let block_mcp = |id: Value, msg: &str, summary: &str| {
        record_mcp_block_audit(pipeline, &safe_name, summary);
        McpResponse::err(
            id,
            -32003,
            msg,
            Some(json!({ "tool": safe_name, "summary": summary })),
        )
    };
    let host_call_limit = host_grant.budget.max_tool_calls;
    let prior_calls = if host_call_limit.is_some() {
        u16::try_from(pipeline.peek_host_tool_calls(session_scope.as_deref())).unwrap_or(u16::MAX)
    } else {
        0
    };

    let admitted_args: Value = match enforcer_res {
        Ok(enforcer) => match enforcer.enforce_tool_call(
            name,
            &raw_args_json,
            call_spoor.confidentiality(),
            is_external_egress,
            prior_calls,
        ) {
            Ok(permit) => {
                if blocking_truncated && permit.security_report().scan_truncated {
                    return block_mcp(
                        id,
                        "wolfgang security policy blocked MCP tool call",
                        "tool arguments exceeded wolfgang scan ceiling under blocking policy",
                    );
                }
                if let Some(limit_val) = enforcer.grant().budget.max_tool_calls
                    && let Err((requested, limit)) = pipeline
                        .try_reserve_host_tool_call(session_scope.as_deref(), Some(limit_val))
                {
                    return block_mcp(
                        id,
                        "wolfgang security policy blocked MCP tool call",
                        &format!("tool call count {requested} exceeds limit {limit}"),
                    );
                }
                let (admitted, _, _) = permit.into_parts();
                match serde_json::from_str::<Value>(admitted.arguments_json()) {
                    Ok(parsed) => parsed,
                    Err(_) => {
                        return block_mcp(
                            id,
                            "wolfgang security policy blocked MCP tool call",
                            "sanitized tool arguments failed JSON decode",
                        );
                    }
                }
            }
            Err(rejection) => {
                let summary = rejection.to_string();
                record_mcp_block_audit(pipeline, &safe_name, &summary);
                return McpResponse::err(
                    id,
                    -32003,
                    "wolfgang security policy blocked MCP tool call",
                    Some(json!({ "tool": safe_name, "summary": summary })),
                );
            }
        },
        Err(summary) => {
            record_mcp_block_audit(pipeline, &safe_name, &summary);
            return McpResponse::err(
                id,
                -32003,
                "wolfgang security policy blocked MCP tool call",
                Some(json!({ "tool": safe_name, "summary": summary })),
            );
        }
    };

    let started = Instant::now();
    let raw_result = if let Some(handler) = custom_handler {
        handler.execute(admitted_args).await
    } else {
        // Restore ONLY the dedicated evidence field for trusted local security analyzers while
        // keeping operational metadata (such as `review_patch.author`) sanitized by PolicyEnforcer.
        let dispatch_args = merge_trusted_analyzer_evidence(name, admitted_args, &arguments);
        execute_builtin_tool(pipeline, name, dispatch_args)
    };
    let elapsed_us = started.elapsed().as_micros().min(u128::from(u64::MAX)) as u64;

    // 3. Label decoded outputs and errors BEFORE serialization/masking, and structurally
    //    sanitize BEFORE JSON serialization whenever `mask_sensitive` is enabled
    //    (independent of `mask_responses`, since MCP clients feed tool outputs back into
    //    model contexts).
    let mut wolfgang_redactions = 0usize;
    let mut sanitization_failed = false;
    let (succeeded, mut serialized, decoded_output_label) = match raw_result {
        Ok(val) => {
            if blocking_truncated
                && !crate::lupum_plugin::registry::json_value_within_scan_budget(
                    &val,
                    max_output_scan_bytes,
                    64,
                )
            {
                drop_json_value_iteratively(val);
                return block_mcp(
                    id,
                    "wolfgang security policy blocked MCP tool output",
                    "tool output exceeded wolfgang scan ceiling under blocking policy",
                );
            }
            if !crate::lupum_plugin::registry::json_value_within_depth(&val, 64) {
                let decoded_label = label_json_value_for_spoor(&val, &spoor_inspector);
                drop_json_value_iteratively(val);
                sanitization_failed = true;
                (
                    true,
                    json!({ "error": "tool output exceeded maximum JSON nesting depth" })
                        .to_string(),
                    decoded_label,
                )
            } else {
                let decoded_label = label_json_value_for_spoor(&val, &spoor_inspector);
                let clean_val = if let Some(inspector) = pipeline.wolfgang_inspector()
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
                let text = serde_json::to_string(&clean_val).unwrap_or_else(|_| "{}".to_owned());
                (true, text, decoded_label)
            }
        }
        Err(mut err) => {
            if blocking_truncated && err.len() > max_output_scan_bytes {
                return block_mcp(
                    id,
                    "wolfgang security policy blocked MCP tool output",
                    "tool error exceeded wolfgang scan ceiling under blocking policy",
                );
            }
            let err_label = label_text_for_spoor(&err, &spoor_inspector);
            if let Some(inspector) = pipeline.wolfgang_inspector()
                && inspector.config().mask_sensitive
            {
                if err.len() > inspector.config().max_scan_bytes {
                    sanitization_failed = true;
                    err = "tool error exceeded structural sanitization bounds".to_owned();
                } else {
                    let mask = beowulf::mask_sensitive_text(&err, inspector.config().mask_emails);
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

    if let Some(inspector) = pipeline.wolfgang_inspector()
        && inspector.config().mask_sensitive
        && !sanitization_failed
    {
        let mask = beowulf::mask_sensitive_text(&serialized, inspector.config().mask_emails);
        if !mask.redactions.is_empty() {
            wolfgang_redactions = wolfgang_redactions.saturating_add(mask.redactions.len());
            serialized = mask.redacted_text;
        }
    }

    if blocking_truncated && serialized.len() > max_output_scan_bytes {
        return block_mcp(
            id,
            "wolfgang security policy blocked MCP tool output",
            "tool output exceeded wolfgang scan ceiling under blocking policy",
        );
    }

    let (bounded, output_truncated) = truncate_utf8_bytes(&serialized, MAX_TOOL_OUTPUT_BYTES);
    // Preserve monotonic information flow: tool outputs and errors inherit `call_spoor` as well
    // as the tool's declared emission and observed output label.
    let mut output_spoor = call_spoor.join(profile.emits).join(decoded_output_label);
    if sanitization_failed || output_truncated {
        output_spoor = output_spoor.join(Spoor::new(
            DataClassification::Restricted,
            Integrity::Untrusted,
            SourceSet::EMPTY,
        ));
    }

    McpResponse::ok(
        id,
        json!({
            "content": [{
                "type": "text",
                "text": bounded
            }],
            "isError": !succeeded || sanitization_failed,
            "_meta": {
                "tool_name": name,
                "elapsed_us": elapsed_us,
                "wolfgang_redactions": wolfgang_redactions,
                "output_truncated": output_truncated,
                "spoor_output": AgentSpoorSnapshot::from_spoor(output_spoor)
            }
        }),
    )
}
