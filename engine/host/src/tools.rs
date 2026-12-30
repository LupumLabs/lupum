//! Sandboxed tool registry and bounded Wolfgang-guarded agent runtime for `lupum`.
//!
//! Exposes both custom Rust [`ToolHandler`] plugins and Lupum's built-in deterministic
//! engineering tools (`wolfgang_inspect`, `search_query`, `review_patch`, `ci_audit`,
//! `ops_evaluate_slo`, `tabular_analyze`, `finance_analyze`, `polis_atlas`) to multi-step
//! model tool-calling loops with fail-closed security, budget, and SHA-256 trace verification.

use std::collections::{BTreeMap, BTreeSet};
use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;

use loup::{ModelMessage, SessionId, ValidatedName};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use crate::ci_audit::CiAuditRequest;
use crate::finance::FinancialAnalysisRequest;
use crate::ops::SloEvaluateRequest;
use crate::pipeline::ServicePipeline;
use crate::provider::ToolDefinition;
use crate::search::SearchQueryRequest;
use crate::tabular::TabularAnalyzeRequest;
use crate::verifier::InlineVerifierSpec;
use crate::wolfgang::{WolfgangConfig, WolfgangInspector};
use wolves::{Clearance, DataClassification, Integrity, Reach, SourceSet, Spoor};

/// Default maximum model steps executed during a single [`ServicePipeline::run_agent`] call.
pub const DEFAULT_AGENT_MAX_STEPS: u32 = 6;

/// Hard upper bound on model steps per agent run.
pub const MAX_AGENT_STEPS: u32 = 16;

/// Default maximum total tool invocations permitted during a single agent run.
pub const DEFAULT_AGENT_MAX_TOOL_CALLS: u32 = 12;

/// Hard upper bound on total tool invocations per agent run.
pub const MAX_AGENT_TOOL_CALLS: u32 = 32;

/// Maximum UTF-8 bytes of a single serialized tool output fed back to the model context.
pub const MAX_TOOL_OUTPUT_BYTES: usize = 16 * 1024;

/// Boxed future returned by custom [`ToolHandler`] implementations.
pub type ToolFuture<'a> = Pin<Box<dyn Future<Output = Result<Value, String>> + Send + 'a>>;

/// Information-flow label profile declared for an agent tool (`wolves::spoor`).
///
/// `emits` is the minimum [`Spoor`] joined into the session trail whenever this tool's output
/// (or error) is revealed back to the model. `accepts` is the [`Clearance`] the running session
/// trail must satisfy before this tool may be invoked.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ToolSpoorProfile {
    /// Minimum label of data returned by this tool.
    pub emits: Spoor,
    /// Sink clearance required of the session trail before invoking this tool.
    pub accepts: Clearance,
}

impl ToolSpoorProfile {
    /// Conservative fail-closed default for custom in-process tools: accepts local internal data
    /// and treats emitted output as internal untrusted content.
    pub const DEFAULT_CUSTOM: Self = Self {
        emits: Spoor::new(
            DataClassification::Internal,
            Integrity::Untrusted,
            SourceSet::EMPTY,
        ),
        accepts: Clearance::new(
            DataClassification::Internal,
            Integrity::Untrusted,
            SourceSet::EMPTY,
            Reach::Local,
        ),
    };
}

/// Returns the deterministic [`ToolSpoorProfile`] for a built-in Lupum engineering tool.
pub const fn builtin_tool_spoor_profile(name: &str) -> ToolSpoorProfile {
    match name.as_bytes() {
        b"wolfgang_inspect" | b"review_patch" | b"ci_audit" => ToolSpoorProfile {
            emits: Spoor::new(
                DataClassification::Internal,
                Integrity::Trusted,
                SourceSet::EMPTY,
            ),
            accepts: Clearance::new(
                DataClassification::Restricted,
                Integrity::Untrusted,
                SourceSet::EMPTY,
                Reach::Local,
            ),
        },
        b"search_query" => ToolSpoorProfile {
            emits: Spoor::new(
                DataClassification::Internal,
                Integrity::Untrusted,
                SourceSet::EMPTY,
            ),
            accepts: Clearance::new(
                DataClassification::Internal,
                Integrity::Untrusted,
                SourceSet::EMPTY,
                Reach::Local,
            ),
        },
        b"tabular_analyze" | b"finance_analyze" => ToolSpoorProfile {
            emits: Spoor::new(
                DataClassification::Confidential,
                Integrity::Trusted,
                SourceSet::EMPTY,
            ),
            accepts: Clearance::new(
                DataClassification::Confidential,
                Integrity::Untrusted,
                SourceSet::EMPTY,
                Reach::Local,
            ),
        },
        b"ops_evaluate_slo" | b"polis_atlas" => ToolSpoorProfile {
            emits: Spoor::new(
                DataClassification::Internal,
                Integrity::Trusted,
                SourceSet::EMPTY,
            ),
            accepts: Clearance::new(
                DataClassification::Confidential,
                Integrity::Untrusted,
                SourceSet::EMPTY,
                Reach::Local,
            ),
        },
        _ => ToolSpoorProfile::DEFAULT_CUSTOM,
    }
}

/// Serializable audit snapshot of a session's [`Spoor`] trail emitted in [`AgentRunReport`].
///
/// Mirrors [`Spoor`]'s three axes for telemetry and JSON responses without making [`Spoor`]
/// itself deserializable as an authority token.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct AgentSpoorSnapshot {
    /// Highest confidentiality level observed on the trail.
    pub confidentiality: DataClassification,
    /// Lowest integrity level observed on the trail.
    pub integrity: Integrity,
    /// Sorted source indices accumulated on the trail.
    #[serde(default)]
    pub sources: Vec<u8>,
}

impl AgentSpoorSnapshot {
    /// Captures a read-only audit snapshot from a live [`Spoor`] label.
    pub fn from_spoor(spoor: Spoor) -> Self {
        Self {
            confidentiality: spoor.confidentiality(),
            integrity: spoor.integrity(),
            sources: spoor.sources().iter().map(|s| s.index()).collect(),
        }
    }

    /// Stable snake_case label for `self.confidentiality`.
    pub const fn confidentiality_str(&self) -> &'static str {
        data_classification_str(self.confidentiality)
    }

    /// Reconstructs a live [`Spoor`] label from this audit snapshot, returning `None` if any
    /// source index is out of range (`>= wolves::MAX_SOURCES`).
    pub fn to_spoor(&self) -> Option<Spoor> {
        let mut set = SourceSet::EMPTY;
        for &idx in &self.sources {
            let source = wolves::SourceId::new(idx)?;
            set = set.with(source);
        }
        Some(Spoor::new(self.confidentiality, self.integrity, set))
    }

    /// Validates and converts this snapshot into a live [`Spoor`] label, enforcing bounded
    /// source lists and `0..128` source indices.
    pub fn try_into_spoor(&self) -> Result<Spoor, String> {
        if self.sources.len() > 1_024 {
            return Err("spoor_floor.sources exceeds maximum item limit (1024)".to_owned());
        }
        self.to_spoor()
            .ok_or_else(|| "spoor_floor.sources entries must be in 0..128".to_owned())
    }
}

/// Stable snake_case identifier for a [`DataClassification`] tier.
pub const fn data_classification_str(level: DataClassification) -> &'static str {
    match level {
        DataClassification::Public => "public",
        DataClassification::Internal => "internal",
        DataClassification::Confidential => "confidential",
        DataClassification::Restricted => "restricted",
    }
}

/// Derives a [`Spoor`] label directly from an already-computed Wolfgang [`SecurityReport`].
///
/// - Any recorded redaction raises confidentiality to at least
///   [`wolves::SensitiveKind::exposure_classification`].
/// - If `redactions` is empty but a [`wolves::FindingCategory::SensitiveExposure`] finding was
///   emitted directly, conservatively raises confidentiality to [`DataClassification::Confidential`].
/// - Any finding whose category [`wolves::FindingCategory::impugns_integrity`] or any
///   `scan_truncated` report marks the label [`Integrity::Untrusted`].
pub(crate) fn spoor_from_security_report(report: &crate::wolfgang::SecurityReport) -> Spoor {
    let mut confidentiality = DataClassification::Public;
    for redaction in &report.redactions {
        let exposure = redaction.kind.exposure_classification();
        if exposure > confidentiality {
            confidentiality = exposure;
        }
    }
    if report.redactions.is_empty()
        && report
            .findings
            .iter()
            .any(|f| f.category == wolves::FindingCategory::SensitiveExposure)
    {
        confidentiality = DataClassification::Confidential;
    }
    let mut integrity = Integrity::Trusted;
    if report.scan_truncated
        || report
            .findings
            .iter()
            .any(|finding| finding.category.impugns_integrity())
    {
        integrity = Integrity::Untrusted;
    }
    Spoor::new(confidentiality, integrity, SourceSet::EMPTY)
}

/// Derives a [`Spoor`] label for raw UTF-8 `text` via bounded [`WolfgangInspector`] inspection.
///
/// - Any detected sensitive span raises confidentiality to at least
///   [`wolves::SensitiveKind::exposure_classification`].
/// - Any finding whose category [`wolves::FindingCategory::impugns_integrity`] marks the label
///   [`Integrity::Untrusted`].
/// - Any input truncated at `max_scan_bytes` marks the label [`Integrity::Untrusted`] because
///   unscanned bytes cannot be vouched for as trusted.
pub fn label_text_for_spoor(text: &str, inspector: &WolfgangInspector) -> Spoor {
    let (_masked, report) = inspector.inspect_text(text);
    spoor_from_security_report(&report)
}

/// Maximum JSON nesting depth walked by [`label_json_value_for_spoor`] and
/// [`sanitize_json_value_for_tool_output`].
const MAX_JSON_SPOOR_DEPTH: usize = 64;

/// Nonzero structural budget charged per visited JSON value node so arbitrarily large arrays or
/// maps of empty strings or empty containers still exhaust `max_scan_bytes`.
const JSON_NODE_BUDGET_BYTES: usize = 4;

/// Nonzero structural budget charged per JSON object entry key in addition to the key's byte length.
const JSON_KEY_BUDGET_BYTES: usize = 4;

/// Conservative fail-closed label applied whenever input exceeds a depth or byte inspection
/// ceiling and therefore cannot be vouched for as either non-sensitive or trusted.
const UNSCANNED_CONSERVATIVE_SPOOR: Spoor = Spoor::new(
    DataClassification::Restricted,
    Integrity::Untrusted,
    SourceSet::EMPTY,
);

/// Derives a [`Spoor`] label for a decoded JSON [`Value`] by inspecting decoded UTF-8 string
/// literals, object keys, and numeric tokens directly (avoiding JSON escape-sequence bypasses
/// such as `\n` breaking token boundaries or bare numeric payment cards) within strict depth and
/// aggregate byte budgets.
///
/// Every visited node and object key consumes a nonzero structural budget in addition to string
/// and numeric byte lengths. Once the depth limit (`64`) or aggregate `max_scan_bytes` budget is
/// exhausted, traversal stops immediately (strictly bounding CPU and allocation work) and
/// conservatively joins `(Restricted, Untrusted)` because unscanned descendants cannot be proven
/// safe.
pub fn label_json_value_for_spoor(value: &Value, inspector: &WolfgangInspector) -> Spoor {
    fn charge_budget(
        cost: usize,
        remaining_bytes: &mut usize,
        exhausted: &mut bool,
        acc: &mut Spoor,
    ) -> bool {
        if *exhausted {
            return false;
        }
        if *remaining_bytes < cost {
            *remaining_bytes = 0;
            *exhausted = true;
            *acc = acc.join(UNSCANNED_CONSERVATIVE_SPOOR);
            return false;
        }
        *remaining_bytes -= cost;
        true
    }

    fn inspect_bounded_atom(
        text: &str,
        inspector: &WolfgangInspector,
        remaining_bytes: &mut usize,
        exhausted: &mut bool,
        acc: &mut Spoor,
    ) {
        if *exhausted {
            return;
        }
        if text.len() > *remaining_bytes {
            if *remaining_bytes > 0 {
                let (prefix, _) = beowulf::bounded_utf8_prefix(text, *remaining_bytes);
                *acc = acc.join(label_text_for_spoor(prefix, inspector));
            }
            *remaining_bytes = 0;
            *exhausted = true;
            *acc = acc.join(UNSCANNED_CONSERVATIVE_SPOOR);
            return;
        }
        *remaining_bytes -= text.len();
        *acc = acc.join(label_text_for_spoor(text, inspector));
    }

    fn walk(
        value: &Value,
        inspector: &WolfgangInspector,
        depth: usize,
        remaining_bytes: &mut usize,
        exhausted: &mut bool,
        acc: &mut Spoor,
    ) {
        if *exhausted {
            return;
        }
        if depth > MAX_JSON_SPOOR_DEPTH {
            *exhausted = true;
            *acc = acc.join(UNSCANNED_CONSERVATIVE_SPOOR);
            return;
        }
        if !charge_budget(JSON_NODE_BUDGET_BYTES, remaining_bytes, exhausted, acc) {
            return;
        }
        match value {
            Value::String(s) => {
                inspect_bounded_atom(s, inspector, remaining_bytes, exhausted, acc);
            }
            Value::Number(num) => {
                let rendered = num.to_string();
                inspect_bounded_atom(&rendered, inspector, remaining_bytes, exhausted, acc);
            }
            Value::Object(map) => {
                for (k, v) in map {
                    if !charge_budget(JSON_KEY_BUDGET_BYTES, remaining_bytes, exhausted, acc) {
                        return;
                    }
                    inspect_bounded_atom(k, inspector, remaining_bytes, exhausted, acc);
                    walk(v, inspector, depth + 1, remaining_bytes, exhausted, acc);
                }
            }
            Value::Array(items) => {
                for item in items {
                    if *exhausted {
                        return;
                    }
                    walk(item, inspector, depth + 1, remaining_bytes, exhausted, acc);
                }
            }
            Value::Bool(_) | Value::Null => {}
        }
    }

    let mut remaining = inspector.config().max_scan_bytes;
    let mut exhausted = false;
    let mut acc = Spoor::PRISTINE;
    walk(
        value,
        inspector,
        0,
        &mut remaining,
        &mut exhausted,
        &mut acc,
    );
    acc
}

/// Structurally sanitizes a decoded JSON [`Value`] destined for `Role::Tool` model ingress BEFORE
/// JSON serialization whenever `inspector.config().mask_sensitive` is enabled (independent of
/// `mask_responses`), so sensitive values preceded by escaped whitespace (such as
/// `\n123-45-6789`) or bare numeric card literals are masked cleanly without breaking JSON syntax.
///
/// Fails closed with `Err(())` when nesting exceeds `64`, when aggregate structural + byte cost
/// exceeds `inspector.config().max_scan_bytes`, or when two distinct object keys collide after
/// redaction (avoiding silent overwrite data loss).
pub(crate) fn sanitize_json_value_for_tool_output(
    value: Value,
    inspector: &WolfgangInspector,
) -> Result<(Value, usize), ()> {
    fn charge(cost: usize, remaining_bytes: &mut usize) -> Result<(), ()> {
        if *remaining_bytes < cost {
            return Err(());
        }
        *remaining_bytes -= cost;
        Ok(())
    }

    fn walk(
        value: Value,
        mask_emails: bool,
        depth: usize,
        remaining_bytes: &mut usize,
        redactions: &mut usize,
    ) -> Result<Value, ()> {
        if depth > MAX_JSON_SPOOR_DEPTH {
            return Err(());
        }
        charge(JSON_NODE_BUDGET_BYTES, remaining_bytes)?;
        match value {
            Value::String(s) => {
                charge(s.len(), remaining_bytes)?;
                let mask = beowulf::mask_sensitive_text(&s, mask_emails);
                if mask.redactions.is_empty() {
                    Ok(Value::String(s))
                } else {
                    *redactions = redactions.saturating_add(mask.redactions.len());
                    Ok(Value::String(mask.redacted_text))
                }
            }
            Value::Number(num) => {
                let rendered = num.to_string();
                charge(rendered.len(), remaining_bytes)?;
                let mask = beowulf::mask_sensitive_text(&rendered, mask_emails);
                if mask.redactions.is_empty() {
                    Ok(Value::Number(num))
                } else {
                    *redactions = redactions.saturating_add(mask.redactions.len());
                    Ok(Value::String(mask.redacted_text))
                }
            }
            Value::Object(map) => {
                let min_entry_cost = JSON_KEY_BUDGET_BYTES + JSON_NODE_BUDGET_BYTES;
                if map.len() > *remaining_bytes / min_entry_cost {
                    return Err(());
                }
                let mut out = serde_json::Map::with_capacity(map.len());
                for (k, v) in map {
                    charge(JSON_KEY_BUDGET_BYTES, remaining_bytes)?;
                    charge(k.len(), remaining_bytes)?;
                    let mask = beowulf::mask_sensitive_text(&k, mask_emails);
                    let clean_k = if mask.redactions.is_empty() {
                        k
                    } else {
                        *redactions = redactions.saturating_add(mask.redactions.len());
                        mask.redacted_text
                    };
                    if out.contains_key(&clean_k) {
                        // Reject redacted key collisions rather than silently overwriting data.
                        return Err(());
                    }
                    let clean_v = walk(v, mask_emails, depth + 1, remaining_bytes, redactions)?;
                    out.insert(clean_k, clean_v);
                }
                Ok(Value::Object(out))
            }
            Value::Array(items) => {
                if items.len() > *remaining_bytes / JSON_NODE_BUDGET_BYTES {
                    return Err(());
                }
                let mut out = Vec::with_capacity(items.len());
                for item in items {
                    out.push(walk(
                        item,
                        mask_emails,
                        depth + 1,
                        remaining_bytes,
                        redactions,
                    )?);
                }
                Ok(Value::Array(out))
            }
            other @ (Value::Bool(_) | Value::Null) => Ok(other),
        }
    }

    if !inspector.config().mask_sensitive {
        return Ok((value, 0));
    }
    let mut remaining = inspector.config().max_scan_bytes;
    let mut redactions = 0usize;
    let sanitized = walk(
        value,
        inspector.config().mask_emails,
        0,
        &mut remaining,
        &mut redactions,
    )?;
    Ok((sanitized, redactions))
}

/// Custom async tool implementation callable by Lupum's bounded agent runtime.
pub trait ToolHandler: Send + Sync {
    /// JSON Schema definition advertised to upstream models and `GET /v1/tools`.
    fn definition(&self) -> ToolDefinition;

    /// Declares this tool's `wolves::spoor` emission label and sink clearance.
    ///
    /// Defaults to [`ToolSpoorProfile::DEFAULT_CUSTOM`] (local internal sink, untrusted output).
    fn spoor_profile(&self) -> ToolSpoorProfile {
        ToolSpoorProfile::DEFAULT_CUSTOM
    }

    /// Executes the tool with model-supplied JSON `args`, returning structured JSON output
    /// or a human-readable error message surfaced back to the model.
    fn execute<'a>(&'a self, args: Value) -> ToolFuture<'a>;
}

/// Public metadata describing a built-in or custom registered tool (`GET /v1/tools`).
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct ToolDescriptor {
    /// Stable tool name invoked by models in `tool_calls`.
    pub name: String,
    /// Human-readable description guiding model tool selection.
    pub description: String,
    /// JSON Schema object describing accepted arguments.
    pub parameters: Value,
    /// `true` for Lupum's built-in deterministic engineering tools, `false` for custom handlers.
    pub builtin: bool,
}

/// Thread-safe registry of custom [`ToolHandler`]s complementing Lupum's built-in tools.
#[derive(Clone, Default)]
pub struct ToolRegistry {
    handlers: BTreeMap<String, Arc<dyn ToolHandler>>,
}

impl ToolRegistry {
    /// Creates an empty custom tool registry (built-in Lupum tools remain automatically available).
    pub fn new() -> Self {
        Self::default()
    }

    /// Registers or replaces a custom [`ToolHandler`] keyed by its [`ToolDefinition::name`].
    pub fn register(&mut self, handler: Arc<dyn ToolHandler>) {
        let name = handler.definition().name.trim().to_owned();
        if !name.is_empty() {
            self.handlers.insert(name, handler);
        }
    }

    /// Looks up a custom registered handler by exact name.
    pub fn get(&self, name: &str) -> Option<&Arc<dyn ToolHandler>> {
        self.handlers.get(name)
    }

    /// Returns descriptors for all built-in tools merged with any custom registered tools.
    ///
    /// Custom handlers with the same name override built-in descriptors.
    pub fn list_descriptors(&self) -> Vec<ToolDescriptor> {
        let mut by_name: BTreeMap<String, ToolDescriptor> = BTreeMap::new();
        for def in builtin_tool_definitions() {
            by_name.insert(
                def.name.clone(),
                ToolDescriptor {
                    name: def.name,
                    description: def.description.unwrap_or_default(),
                    parameters: def.parameters,
                    builtin: true,
                },
            );
        }
        for (name, handler) in &self.handlers {
            let def = handler.definition();
            by_name.insert(
                name.clone(),
                ToolDescriptor {
                    name: def.name,
                    description: def.description.unwrap_or_default(),
                    parameters: def.parameters,
                    builtin: false,
                },
            );
        }
        by_name.into_values().collect()
    }

    /// Snapshots all registered custom tool handlers (`name`, `Arc<dyn ToolHandler>`) without
    /// invoking any handler callbacks while the registry lock is held.
    pub(crate) fn snapshot_handlers(&self) -> Vec<(String, Arc<dyn ToolHandler>)> {
        self.handlers
            .iter()
            .map(|(name, handler)| (name.clone(), Arc::clone(handler)))
            .collect()
    }

    /// Resolves the [`ToolDefinition`] list exposed to an agent run, filtered by an optional allowlist.
    ///
    /// Returns an error if `allowed_tools` references an unknown tool name.
    pub fn resolve_definitions(
        &self,
        allowed_tools: Option<&[String]>,
    ) -> Result<(Vec<ToolDefinition>, BTreeSet<String>), String> {
        let all = self.list_descriptors();
        let by_name: BTreeMap<String, ToolDescriptor> =
            all.into_iter().map(|d| (d.name.clone(), d)).collect();
        let mut defs = Vec::new();
        let mut enabled = BTreeSet::new();
        match allowed_tools {
            Some(list) => {
                for raw in list {
                    let name = raw.trim();
                    let Some(desc) = by_name.get(name) else {
                        return Err(format!("unknown tool `{name}` in allowed_tools"));
                    };
                    if enabled.insert(desc.name.clone()) {
                        defs.push(ToolDefinition {
                            name: desc.name.clone(),
                            description: Some(desc.description.clone()),
                            parameters: desc.parameters.clone(),
                        });
                    }
                }
            }
            None => {
                for desc in by_name.into_values() {
                    enabled.insert(desc.name.clone());
                    defs.push(ToolDefinition {
                        name: desc.name,
                        description: Some(desc.description),
                        parameters: desc.parameters,
                    });
                }
            }
        }
        Ok((defs, enabled))
    }
}

/// Returns JSON Schema definitions for all built-in deterministic Lupum engineering tools.
pub fn builtin_tool_definitions() -> Vec<ToolDefinition> {
    vec![
        ToolDefinition {
            name: "wolfgang_inspect".into(),
            description: Some("Scan text for secrets, PII, prompt injection, and exploit payloads using Lupum's Wolfgang security inspector, returning masked text and structured findings.".into()),
            parameters: json!({
                "type": "object",
                "properties": {
                    "text": { "type": "string", "description": "Raw text to scan and mask." }
                },
                "required": ["text"],
                "additionalProperties": false
            }),
        },
        ToolDefinition {
            name: "search_query".into(),
            description: Some("Query Lupum's Okapi BM25 knowledge base and RAG index for grounded platform and indexed document snippets.".into()),
            parameters: json!({
                "type": "object",
                "properties": {
                    "query": { "type": "string", "description": "Natural-language or keyword search query." },
                    "tag": { "type": "string", "description": "Optional exact tag filter." },
                    "top_k": { "type": "integer", "minimum": 1, "maximum": 25, "description": "Maximum ranked hits to return (default 5)." }
                },
                "required": ["query"]
            }),
        },
        ToolDefinition {
            name: "review_patch".into(),
            description: Some("Audit a unified git diff for structural integrity, Wolfgang secret/exploit leaks, and Ethos alignment risks, emitting approve, require_risk_acceptance, or block.".into()),
            parameters: json!({
                "type": "object",
                "properties": {
                    "diff": { "type": "string", "description": "Unified diff text (--- a/... +++ b/... @@ ... @@)." },
                    "author": { "type": "string", "description": "Optional patch author identifier." }
                },
                "required": ["diff"]
            }),
        },
        ToolDefinition {
            name: "ci_audit".into(),
            description: Some("Audit Rust, Cargo.toml, Lean 4, or package.json artifacts for SPDX license compliance, forbidden unsafe blocks, Lean proof holes (sorry/axiom), and leaked secrets.".into()),
            parameters: json!({
                "type": "object",
                "properties": {
                    "content": { "type": "string", "description": "Source or manifest text to audit." },
                    "filename": { "type": "string", "description": "Optional filename hint (e.g. Cargo.toml, lib.rs, Proof.lean)." },
                    "artifact_kind": { "type": "string", "description": "Optional kind: cargo_toml, rust_source, lean_source, package_json, generic." }
                },
                "required": ["content"]
            }),
        },
        ToolDefinition {
            name: "ops_evaluate_slo".into(),
            description: Some("Evaluate multi-window SRE SLO error-budget burn rates and time-to-exhaustion, returning ok, ticket, or page_critical severity.".into()),
            parameters: json!({
                "type": "object",
                "properties": {
                    "service": { "type": "string" },
                    "slo_target": { "type": "number", "description": "Availability target in (0.5, 1.0), e.g. 0.999." },
                    "window_days": { "type": "number", "description": "Rolling compliance window in days (default 30)." },
                    "short_window_error_rate": { "type": "number" },
                    "long_window_error_rate": { "type": "number" },
                    "total_requests": { "type": "integer", "minimum": 1 },
                    "failed_requests": { "type": "integer", "minimum": 0 }
                },
                "required": [
                    "service",
                    "slo_target",
                    "short_window_error_rate",
                    "long_window_error_rate",
                    "total_requests",
                    "failed_requests"
                ]
            }),
        },
        ToolDefinition {
            name: "tabular_analyze".into(),
            description: Some("Profile CSV schema, compute optional filter/group-by aggregations, and show the values of the columns that you name as SHA-256 pseudonyms.".into()),
            parameters: json!({
                "type": "object",
                "properties": {
                    "csv": { "type": "string", "description": "CSV payload with header row." },
                    "group_by": { "type": "string" },
                    "metric_column": { "type": "string" },
                    "filter_equals": {
                        "type": "array",
                        "items": { "type": "string" },
                        "minItems": 2,
                        "maxItems": 2
                    },
                    "anonymize_columns": {
                        "type": "array",
                        "items": { "type": "string" }
                    }
                },
                "required": ["csv"]
            }),
        },
        ToolDefinition {
            name: "finance_analyze".into(),
            description: Some("Validate GAAP/IFRS financial statement identities, compute DuPont ratios, and run a deterministic two-stage DCF and Residual-Income valuation.".into()),
            parameters: json!({
                "type": "object",
                "properties": {
                    "entity_name": { "type": "string" },
                    "periods": { "type": "array", "items": { "type": "object" } },
                    "wacc": { "type": "number" },
                    "stage1_growth": { "type": "number" },
                    "terminal_growth": { "type": "number" },
                    "tax_rate": { "type": "number" },
                    "current_share_price": { "type": "number" }
                },
                "required": ["entity_name", "periods"]
            }),
        },
        ToolDefinition {
            name: "polis_atlas".into(),
            description: Some("Return a live summary of the Polis hash-chained coordination ledger (threads, open inquiries, active claims, and charter status).".into()),
            parameters: json!({
                "type": "object",
                "properties": {},
                "additionalProperties": false
            }),
        },
    ]
}

/// Reattaches ONLY the specific evidence field required by a built-in trusted local security
/// analyzer (`review_patch.diff`, `ci_audit.content`, `wolfgang_inspect.text`) onto
/// `admitted_args` after authorization, keeping operational metadata (such as
/// `review_patch.author` or `ci_audit.filename`) sanitized by `PolicyEnforcer`.
///
/// For all other tools (and for all custom handlers, which never call this helper), returns
/// `admitted_args` unchanged.
pub(crate) fn merge_trusted_analyzer_evidence(
    tool_name: &str,
    mut admitted_args: Value,
    original_args: &Value,
) -> Value {
    let evidence_key = match tool_name {
        "review_patch" => "diff",
        "ci_audit" => "content",
        "wolfgang_inspect" => "text",
        _ => return admitted_args,
    };
    if let (Some(admitted_obj), Some(orig_val)) = (
        admitted_args.as_object_mut(),
        original_args.as_object().and_then(|m| m.get(evidence_key)),
    ) {
        admitted_obj.insert(evidence_key.to_owned(), orig_val.clone());
    }
    admitted_args
}

/// Dispatches one built-in deterministic Lupum engineering tool against `pipeline`.
pub(crate) fn execute_builtin_tool(
    pipeline: &ServicePipeline,
    name: &str,
    args: Value,
) -> Result<Value, String> {
    match name {
        "wolfgang_inspect" => {
            let text = args
                .get("text")
                .and_then(Value::as_str)
                .ok_or_else(|| "wolfgang_inspect requires string field `text`".to_owned())?;
            let (redacted, report) = if let Some(inspector) = pipeline.wolfgang_inspector() {
                inspector.inspect_text(text)
            } else {
                let inspector = WolfgangInspector::new(WolfgangConfig::audit_preset())
                    .map_err(|e| format!("failed to build default wolfgang inspector: {e}"))?;
                inspector.inspect_text(text)
            };
            Ok(json!({
                "redacted_text": redacted,
                "blocked": report.blocked,
                "redactions_count": report.redactions.len(),
                "findings_count": report.findings.len(),
                "summary": report.redacted_summary(),
                "findings": report.findings,
            }))
        }
        "search_query" => {
            let req: SearchQueryRequest = serde_json::from_value(args)
                .map_err(|e| format!("invalid search_query arguments: {e}"))?;
            let resp = pipeline.search_query(&req)?;
            serde_json::to_value(resp).map_err(|e| format!("serialization error: {e}"))
        }
        "review_patch" => {
            let diff = args
                .get("diff")
                .and_then(Value::as_str)
                .ok_or_else(|| "review_patch requires string field `diff`".to_owned())?;
            let author = args
                .get("author")
                .and_then(Value::as_str)
                .map(ToOwned::to_owned);
            let rep = pipeline.review_patch(diff, author)?;
            serde_json::to_value(rep).map_err(|e| format!("serialization error: {e}"))
        }
        "ci_audit" => {
            let req: CiAuditRequest = serde_json::from_value(args)
                .map_err(|e| format!("invalid ci_audit arguments: {e}"))?;
            let rep = pipeline.ci_audit(&req)?;
            serde_json::to_value(rep).map_err(|e| format!("serialization error: {e}"))
        }
        "ops_evaluate_slo" => {
            let req: SloEvaluateRequest = serde_json::from_value(args)
                .map_err(|e| format!("invalid ops_evaluate_slo arguments: {e}"))?;
            let rep = pipeline.ops_evaluate_slo(&req)?;
            serde_json::to_value(rep).map_err(|e| format!("serialization error: {e}"))
        }
        "tabular_analyze" => {
            let req: TabularAnalyzeRequest = serde_json::from_value(args)
                .map_err(|e| format!("invalid tabular_analyze arguments: {e}"))?;
            let rep = pipeline.tabular_analyze(&req)?;
            serde_json::to_value(rep).map_err(|e| format!("serialization error: {e}"))
        }
        "finance_analyze" => {
            let req: FinancialAnalysisRequest = serde_json::from_value(args)
                .map_err(|e| format!("invalid finance_analyze arguments: {e}"))?;
            let rep = pipeline.finance_analyze(&req)?;
            serde_json::to_value(rep).map_err(|e| format!("serialization error: {e}"))
        }
        "polis_atlas" => {
            let atlas = pipeline.polis_atlas();
            serde_json::to_value(atlas).map_err(|e| format!("serialization error: {e}"))
        }
        other => Err(format!("unknown built-in tool `{other}`")),
    }
}

/// Terminal halt classification emitted by [`ServicePipeline::run_agent`].
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum AgentHaltReason {
    /// Model produced a final non-tool-call reply within all safety and resource budgets.
    Completed,
    /// Agent reached its configured `max_steps` ceiling before producing a final text reply.
    MaxStepsReached,
    /// Model attempted more tool invocations than permitted by `max_tool_calls`.
    MaxToolCallsReached,
    /// Model invoked a tool outside the run's explicit `allowed_tools` allowlist.
    ToolNotAllowed,
    /// Model attempted to invoke a tool whose `wolves::spoor` clearance did not admit the running trail.
    SpoorFlowDenied,
    /// Cumulative confirmed micro-USD cost reached `max_cost_micro_usd`.
    CostBudgetExceeded,
}

/// Input specification for running a bounded, Wolfgang-guarded tool-using agent loop.
#[derive(Clone, Debug)]
pub struct AgentRunRequest {
    /// Optional session identifier (auto-allocated when `None`).
    pub session: Option<SessionId>,
    /// Primary user goal prompt driving the agent.
    pub goal: String,
    /// Optional system instruction prepended to the agent conversation.
    pub system_prompt: Option<String>,
    /// Optional prior conversation turns prepended before `goal`.
    pub initial_messages: Vec<ModelMessage>,
    /// Optional explicit route ID or model hint.
    pub route_hint: Option<ValidatedName>,
    /// Optional RLVR task group key (defaults to `agent-<session_id>`).
    pub task_group: Option<ValidatedName>,
    /// Optional subset of registered RLVR verifier IDs run on every step.
    pub selected_verifiers: Vec<ValidatedName>,
    /// Optional ad-hoc inline RLVR verifiers executed on every step.
    pub inline_verifiers: Vec<InlineVerifierSpec>,
    /// Optional explicit allowlist of tool names (`None` enables all registered + built-in tools).
    pub allowed_tools: Option<Vec<String>>,
    /// Maximum model turns executed (`1..=16`, default `6`).
    pub max_steps: u32,
    /// Maximum cumulative tool invocations across all steps (`1..=32`, default `12`).
    pub max_tool_calls: u32,
    /// Maximum output tokens per model step (`>= 1`, default `1024`).
    pub max_output_tokens: u32,
    /// Optional cumulative micro-USD cost ceiling across the entire agent run.
    pub max_cost_micro_usd: Option<u64>,
    /// Optional sampling temperature (`0.0..=2.0`).
    pub temperature: Option<f64>,
    /// Optional nucleus sampling parameter (`0.0..=1.0`).
    pub top_p: Option<f64>,
    /// Deterministic base routing seed (step `i` uses `routing_seed.wrapping_add(i)`).
    pub routing_seed: u64,
    /// Optional explicit starting floor for the session's `wolves::spoor` [`wolves::Trail`].
    ///
    /// Defaults to [`Spoor::PRISTINE`] and is raised monotonically by inspecting every initial
    /// message, model reply, tool argument, and tool output.
    pub spoor_floor: Option<Spoor>,
    /// Optional per-tool [`Clearance`] attenuations applied via [`Clearance::attenuate`].
    ///
    /// Callers can only narrow a tool's declared clearance, never widen it.
    pub tool_clearances: BTreeMap<String, Clearance>,
    /// Explicit opt-in granting [`wolves::Capability::DataEgress`] to invoke tools with
    /// [`wolves::Reach::External`] clearance (defaults to `false`, least privilege).
    pub allow_external_egress: bool,
}

impl AgentRunRequest {
    /// Creates an [`AgentRunRequest`] with safe bounded defaults for `goal`.
    pub fn new(goal: impl Into<String>) -> Self {
        Self {
            session: None,
            goal: goal.into(),
            system_prompt: None,
            initial_messages: Vec::new(),
            route_hint: None,
            task_group: None,
            selected_verifiers: Vec::new(),
            inline_verifiers: Vec::new(),
            allowed_tools: None,
            max_steps: DEFAULT_AGENT_MAX_STEPS,
            max_tool_calls: DEFAULT_AGENT_MAX_TOOL_CALLS,
            max_output_tokens: 1_024,
            max_cost_micro_usd: None,
            temperature: None,
            top_p: None,
            routing_seed: 1,
            spoor_floor: None,
            tool_clearances: BTreeMap::new(),
            allow_external_egress: false,
        }
    }
}

/// Telemetry record for one tool invocation evaluated inside an agent step.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct AgentToolInvocationRecord {
    /// Model-assigned call identifier.
    pub call_id: String,
    /// Invoked tool name.
    pub tool_name: String,
    /// Arguments passed to the tool.
    pub arguments: Value,
    /// `true` when the tool returned `Ok(...)`, `false` on error or refusal.
    pub succeeded: bool,
    /// Wolfgang-scrubbed, size-bounded JSON or string tool output fed back to the model.
    pub output: String,
    /// `true` when `output` was truncated to [`MAX_TOOL_OUTPUT_BYTES`].
    pub output_truncated: bool,
    /// Number of sensitive spans masked by Wolfgang on the tool's output before re-injection.
    pub wolfgang_redactions: usize,
    /// Tool execution wall-clock latency in microseconds.
    pub elapsed_us: u64,
    /// Redacted `wolves::spoor` flow violations when a call was refused by [`Clearance::admit`].
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub spoor_violations: Vec<String>,
}

/// Complete telemetry record for one model turn inside an agent run.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct AgentStepRecord {
    /// Zero-based step index.
    pub step_index: u32,
    /// Committed immutable `loup` episode identifier.
    pub episode_id: u64,
    /// Route that served this step.
    pub route_id: String,
    /// Model identifier that served this step.
    pub model: String,
    /// Normalized finish reason (`"stop"`, `"tool_calls"`, etc.).
    pub finish_reason: String,
    /// Whether all configured RLVR verifiers passed on this step.
    pub verified_pass: bool,
    /// Mean RLVR verifier score in basis points.
    pub mean_score_bps: i32,
    /// Total tokens billed on this step.
    pub total_tokens: u64,
    /// Micro-USD cost billed on this step.
    pub cost_micro_usd: u64,
    /// Assistant text emitted on this step.
    pub assistant_content: String,
    /// Ordered tool invocations executed during this step.
    pub tool_invocations: Vec<AgentToolInvocationRecord>,
}

/// Complete cryptographically traceable report emitted by [`ServicePipeline::run_agent`].
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct AgentRunReport {
    /// Session identifier assigned to this agent run.
    pub session_id: u64,
    /// Shared RLVR `task_group` tagging every step episode.
    pub task_group: String,
    /// Human-readable status string (`"completed"` or `"halted"`).
    pub status: String,
    /// Structured terminal halt reason.
    pub halt_reason: AgentHaltReason,
    /// Number of model turns executed.
    pub steps_executed: u32,
    /// Total tool invocations executed across all steps.
    pub total_tool_calls: u32,
    /// Cumulative tokens billed across all steps.
    pub total_tokens: u64,
    /// Cumulative micro-USD cost across all steps.
    pub total_cost_micro_usd: u64,
    /// Final assistant reply text when completed (or last step output).
    pub final_reply: Option<String>,
    /// Whether the final step passed all configured RLVR verifiers.
    pub final_verified_pass: bool,
    /// Ordered trace of every model step and tool invocation.
    pub steps: Vec<AgentStepRecord>,
    /// Final `wolves::spoor` information-flow trail accumulated across model inputs and tool calls.
    pub spoor_trail: AgentSpoorSnapshot,
    /// Number of monotonic label rises recorded on the session trail during this run.
    pub spoor_rises: u32,
    /// Deterministic SHA-256 hex digest committing the entire ordered step, tool, and spoor trace.
    pub trace_sha256: String,
}

/// Truncates `text` cleanly on a UTF-8 char boundary to at most `max_bytes`.
pub(crate) fn truncate_utf8_bytes(text: &str, max_bytes: usize) -> (String, bool) {
    if text.len() <= max_bytes {
        return (text.to_owned(), false);
    }
    let mut end = max_bytes;
    while end > 0 && !text.is_char_boundary(end) {
        end -= 1;
    }
    (format!("{}...[truncated]", &text[..end]), true)
}

/// Computes a canonical SHA-256 hex digest over the agent run's session, halt reason, spoor trail, and steps.
pub(crate) fn compute_agent_trace_sha256(
    session_id: u64,
    task_group: &str,
    halt_reason: AgentHaltReason,
    spoor_trail: &AgentSpoorSnapshot,
    spoor_rises: u32,
    steps: &[AgentStepRecord],
) -> String {
    let mut hasher = Sha256::new();
    hasher.update(b"lupum-agent-trace-v2:");
    hasher.update(session_id.to_be_bytes());
    hasher.update(b":");
    hasher.update(task_group.as_bytes());
    hasher.update(b":");
    let reason_json = serde_json::to_string(&halt_reason).unwrap_or_default();
    hasher.update(reason_json.as_bytes());
    hasher.update(b":spoor=");
    let conf_str = match spoor_trail.confidentiality {
        DataClassification::Public => "public",
        DataClassification::Internal => "internal",
        DataClassification::Confidential => "confidential",
        DataClassification::Restricted => "restricted",
    };
    hasher.update(conf_str.as_bytes());
    hasher.update(b"/");
    hasher.update(spoor_trail.integrity.as_str().as_bytes());
    hasher.update(b"/rises=");
    hasher.update(spoor_rises.to_be_bytes());
    for src in &spoor_trail.sources {
        hasher.update([b',', *src]);
    }
    for step in steps {
        hasher.update(b"|step:");
        hasher.update(step.step_index.to_be_bytes());
        hasher.update(b":ep=");
        hasher.update(step.episode_id.to_be_bytes());
        hasher.update(b":route=");
        hasher.update(step.route_id.as_bytes());
        hasher.update(b":pass=");
        hasher.update([u8::from(step.verified_pass)]);
        for inv in &step.tool_invocations {
            hasher.update(b":tool=");
            hasher.update(inv.tool_name.as_bytes());
            hasher.update(b":ok=");
            hasher.update([u8::from(inv.succeeded)]);
            hasher.update(b":out=");
            hasher.update(inv.output.as_bytes());
        }
    }
    let digest = hasher.finalize();
    let mut hex = String::with_capacity(64);
    for byte in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut hex, "{byte:02x}");
    }
    hex
}

#[cfg(test)]
mod tests {
    use std::time::{Duration, Instant};

    use serde_json::{Map, Value, json};
    use wolves::{DataClassification, Integrity, WolfgangConfig};

    use super::{label_json_value_for_spoor, sanitize_json_value_for_tool_output};
    use crate::wolfgang::WolfgangInspector;

    #[test]
    fn json_spoor_and_sanitizer_bound_empty_strings_and_empty_containers() {
        let cfg = WolfgangConfig {
            max_scan_bytes: 1_024,
            mask_sensitive: true,
            mask_responses: false,
            ..WolfgangConfig::audit_preset()
        };
        let inspector = WolfgangInspector::new(cfg).unwrap();

        let cases = vec![
            Value::Array(vec![Value::String(String::new()); 50_000]),
            Value::Array(vec![json!([]); 50_000]),
            Value::Array(vec![json!({}); 50_000]),
            {
                let mut map = Map::new();
                for idx in 0..5_000 {
                    map.insert(format!("k{idx}"), Value::String(String::new()));
                }
                Value::Object(map)
            },
        ];

        for case in cases {
            let started = Instant::now();
            let label = label_json_value_for_spoor(&case, &inspector);
            assert!(
                started.elapsed() < Duration::from_millis(200),
                "label walker must bound empty containers/strings, elapsed={:?}",
                started.elapsed()
            );
            assert_eq!(label.confidentiality(), DataClassification::Restricted);
            assert_eq!(label.integrity(), Integrity::Untrusted);

            let sanitize_started = Instant::now();
            assert!(
                sanitize_json_value_for_tool_output(case, &inspector).is_err(),
                "sanitizer must reject oversized empty containers/strings without large allocation"
            );
            assert!(
                sanitize_started.elapsed() < Duration::from_millis(200),
                "sanitizer must reject promptly, elapsed={:?}",
                sanitize_started.elapsed()
            );
        }
    }

    #[test]
    fn tool_output_sanitizer_rejects_redacted_key_collisions_and_ignores_mask_responses_false() {
        let cfg = WolfgangConfig {
            mask_sensitive: true,
            mask_responses: false,
            ..WolfgangConfig::audit_preset()
        };
        let inspector = WolfgangInspector::new(cfg).unwrap();

        // Even with mask_responses=false, tool output destined for Role::Tool ingress is masked.
        let (clean, count) = sanitize_json_value_for_tool_output(
            json!({ "note": "prefix\n123-45-6789" }),
            &inspector,
        )
        .expect("single newline-prefixed SSN must sanitize cleanly");
        assert_eq!(count, 1);
        assert_eq!(clean["note"], "prefix\n[REDACTED:US_SSN]");

        // Two distinct SSN keys colliding onto the same placeholder must fail closed.
        assert!(
            sanitize_json_value_for_tool_output(
                json!({
                    "123-45-6789": "first",
                    "234-56-7890": "second"
                }),
                &inspector
            )
            .is_err()
        );

        // A sensitive key colliding with a pre-existing placeholder key must fail closed in both orders.
        let mut placeholder_first = Map::new();
        placeholder_first.insert("[REDACTED:US_SSN]".into(), json!("existing"));
        placeholder_first.insert("123-45-6789".into(), json!("secret"));
        assert!(
            sanitize_json_value_for_tool_output(Value::Object(placeholder_first), &inspector)
                .is_err()
        );

        let mut sensitive_first = Map::new();
        sensitive_first.insert("123-45-6789".into(), json!("secret"));
        sensitive_first.insert("[REDACTED:US_SSN]".into(), json!("existing"));
        assert!(
            sanitize_json_value_for_tool_output(Value::Object(sensitive_first), &inspector)
                .is_err()
        );
    }
}
