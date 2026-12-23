//! Bounded Anthropic Messages API HTTP/HTTPS provider adapter.

use std::collections::BTreeMap;
use std::fmt;
use std::time::{Duration, Instant};

use http::Uri;
use http::header::{ACCEPT, CONTENT_TYPE, HeaderValue};
use loup::{ChatRequest, ChatResponse, Role, RouteTarget, TokenUsage, ValidatedName};
use serde::{Deserialize, Serialize};
use tokio::sync::mpsc;

use super::{
    CompletionOptions, DuplicateCheckedUsageMap, ModelProvider, ProviderCompletion, ProviderError,
    ProviderFuture, StreamDelta, ToolCall, ToolChoice, build_no_redirect_client,
    emit_completion_deltas, fallback_token_usage, is_sse_response, read_bounded_sse_events,
    read_bounded_upstream_response, validate_common_bounds, validate_http_or_https_uri,
};

/// Configuration for [`AnthropicProvider`] targeting the Anthropic Messages API
/// (`https://api.anthropic.com/v1/messages`) or a compatible local proxy.
#[derive(Clone)]
pub struct AnthropicConfig {
    /// Validated provider registry name (e.g. `anthropic`).
    pub name: ValidatedName,
    /// Full Anthropic Messages endpoint URI (`http://` or `https://`).
    pub endpoint_uri: Uri,
    /// Anthropic API key sent in `x-api-key` (always redacted in `Debug` output).
    pub api_key: String,
    /// Value sent in the `anthropic-version` header (e.g. `"2023-06-01"`).
    pub anthropic_version: String,
    /// Hard per-request timeout.
    pub timeout: Duration,
    /// Hard upper bound on upstream response bytes.
    pub max_response_bytes: usize,
}

impl fmt::Debug for AnthropicConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AnthropicConfig")
            .field("name", &self.name)
            .field("endpoint_uri", &self.endpoint_uri)
            .field("api_key", &"<redacted>")
            .field("anthropic_version", &self.anthropic_version)
            .field("timeout", &self.timeout)
            .field("max_response_bytes", &self.max_response_bytes)
            .finish()
    }
}

/// Bounded HTTP/HTTPS provider adapter speaking the Anthropic `/v1/messages` JSON wire format.
#[derive(Clone)]
pub struct AnthropicProvider {
    config: AnthropicConfig,
    client: reqwest::Client,
}

impl AnthropicProvider {
    /// Validates `config` and constructs a no-redirect rustls-backed Anthropic adapter.
    pub fn try_new(config: AnthropicConfig) -> Result<Self, ProviderError> {
        validate_http_or_https_uri(&config.endpoint_uri, config.name.as_str())?;
        validate_common_bounds(
            config.name.as_str(),
            config.timeout,
            config.max_response_bytes,
        )?;
        if config.api_key.trim().is_empty() || HeaderValue::from_str(&config.api_key).is_err() {
            return Err(ProviderError::Rejected {
                provider: config.name.as_str().to_owned(),
                detail: "Anthropic api_key must be non-empty valid HTTP header bytes".into(),
            });
        }
        if config.anthropic_version.trim().is_empty()
            || HeaderValue::from_str(&config.anthropic_version).is_err()
        {
            return Err(ProviderError::Rejected {
                provider: config.name.as_str().to_owned(),
                detail: "anthropic_version must be non-empty valid HTTP header bytes".into(),
            });
        }
        let client = build_no_redirect_client(config.name.as_str())?;
        Ok(Self { config, client })
    }
}

#[derive(Serialize)]
struct AnthropicMessage<'a> {
    role: &'static str,
    content: &'a str,
}

#[derive(Serialize)]
struct AnthropicTool<'a> {
    name: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    description: Option<&'a str>,
    input_schema: &'a serde_json::Value,
}

#[derive(Serialize)]
struct AnthropicRequest<'a> {
    model: &'a str,
    max_tokens: u32,
    #[serde(skip_serializing_if = "Option::is_none")]
    system: Option<&'a str>,
    messages: Vec<AnthropicMessage<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    temperature: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    top_p: Option<f64>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    stop_sequences: Vec<&'a str>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    tools: Vec<AnthropicTool<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    tool_choice: Option<serde_json::Value>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    stream: bool,
}

#[derive(Deserialize)]
struct AnthropicResponse {
    content: Vec<AnthropicContentBlock>,
    #[serde(default)]
    stop_reason: Option<String>,
}

#[derive(Deserialize)]
struct AnthropicJsonUsageProbe {
    #[serde(default)]
    usage: Option<DuplicateCheckedUsageMap>,
}

#[derive(Deserialize)]
struct AnthropicSseMessageUsageProbe {
    #[serde(default)]
    usage: Option<DuplicateCheckedUsageMap>,
}

#[derive(Deserialize)]
struct AnthropicSseUsageProbe {
    #[serde(default)]
    message: Option<AnthropicSseMessageUsageProbe>,
    #[serde(default)]
    usage: Option<DuplicateCheckedUsageMap>,
}

#[derive(Deserialize)]
struct AnthropicContentBlock {
    #[serde(rename = "type")]
    kind: String,
    #[serde(default)]
    text: Option<String>,
    #[serde(default)]
    id: Option<String>,
    #[serde(default)]
    name: Option<String>,
    #[serde(default)]
    input: Option<serde_json::Value>,
}

/// Normalizes Anthropic prompt-cache and standard token counters across JSON and SSE responses.
///
/// Anthropic splits prompt tokens across `input_tokens`, `cache_creation_input_tokens`, and
/// `cache_read_input_tokens` with distinct billing multipliers. Because `RouteTarget` models only
/// standard input/output rates, we sum all three into `prompt_tokens` with checked arithmetic
/// (never understating token consumption) and keep `usage_measured = false` whenever prompt-cache
/// creation or read tokens are nonzero, counters overflow, or any counter/container is malformed.
#[derive(Default)]
struct AnthropicUsageAccumulator {
    input_tokens: Option<u64>,
    output_tokens: Option<u64>,
    saw_final_output_tokens: bool,
    cache_creation_input_tokens: Option<u64>,
    cache_read_input_tokens: Option<u64>,
    saw_nonzero_cache_tokens: bool,
    invalid_counter: bool,
    saw_billing_evidence: bool,
}

impl AnthropicUsageAccumulator {
    fn invalidate(&mut self) {
        self.invalid_counter = true;
    }

    fn note_billing_evidence(&mut self) {
        self.saw_billing_evidence = true;
    }

    fn observe_usage_map(&mut self, map: &DuplicateCheckedUsageMap, accept_output: bool) -> bool {
        if map.invalid {
            self.invalidate();
        }
        let Some(fields) = map.fields.as_ref() else {
            return false;
        };
        let mut read_opt_u64 = |key: &str| -> Option<u64> {
            let val = fields.get(key)?;
            if val.is_null() {
                return None;
            }
            if let Some(n) = val.as_u64() {
                Some(n)
            } else {
                self.invalid_counter = true;
                None
            }
        };
        let input = read_opt_u64("input_tokens");
        // Always validate `output_tokens` (even on `message_start`) so malformed or regressing
        // initial output counters invalidate certainty and valid values remain a lower bound,
        // while requiring `accept_output` (`message_delta` / JSON completion) for measured usage.
        let output = read_opt_u64("output_tokens");
        let cache_create = read_opt_u64("cache_creation_input_tokens");
        let cache_read = read_opt_u64("cache_read_input_tokens");
        drop(read_opt_u64);

        if let Some(i) = input {
            if let Some(prev) = self.input_tokens
                && i < prev
            {
                self.invalidate();
            }
            self.input_tokens = Some(self.input_tokens.map_or(i, |prev| prev.max(i)));
        }
        let mut observed_output = false;
        if let Some(o) = output {
            if let Some(prev) = self.output_tokens
                && o < prev
            {
                self.invalidate();
            }
            self.output_tokens = Some(self.output_tokens.map_or(o, |prev| prev.max(o)));
            if accept_output {
                self.saw_final_output_tokens = true;
                observed_output = true;
            }
        }
        if let Some(cc) = cache_create {
            if cc > 0 {
                self.saw_nonzero_cache_tokens = true;
            }
            if let Some(prev) = self.cache_creation_input_tokens
                && cc < prev
            {
                self.invalidate();
            }
            self.cache_creation_input_tokens = Some(
                self.cache_creation_input_tokens
                    .map_or(cc, |prev| prev.max(cc)),
            );
        }
        if let Some(cr) = cache_read {
            if cr > 0 {
                self.saw_nonzero_cache_tokens = true;
            }
            if let Some(prev) = self.cache_read_input_tokens
                && cr < prev
            {
                self.invalidate();
            }
            self.cache_read_input_tokens =
                Some(self.cache_read_input_tokens.map_or(cr, |prev| prev.max(cr)));
        }
        observed_output
    }

    fn has_billing_evidence(&self) -> bool {
        self.input_tokens.is_some_and(|n| n > 0)
            || self.output_tokens.is_some_and(|n| n > 0)
            || self.cache_creation_input_tokens.is_some_and(|n| n > 0)
            || self.cache_read_input_tokens.is_some_and(|n| n > 0)
            || self.saw_nonzero_cache_tokens
            || self.invalid_counter
            || self.saw_billing_evidence
    }

    fn resolve(self, request: &ChatRequest, content: &str) -> (TokenUsage, bool) {
        let cache_creation = self.cache_creation_input_tokens.unwrap_or(0);
        let cache_read = self.cache_read_input_tokens.unwrap_or(0);
        let total_prompt = self.input_tokens.and_then(|base| {
            base.checked_add(cache_creation)
                .and_then(|sum| sum.checked_add(cache_read))
        });
        if !self.invalid_counter
            && self.saw_final_output_tokens
            && let (Some(prompt_tokens), Some(output_tokens)) = (total_prompt, self.output_tokens)
            && prompt_tokens.checked_add(output_tokens).is_some()
        {
            // Prompt-cache writes/reads carry distinct Anthropic pricing tiers not modeled by
            // `RouteTarget`, so keep exact billing unsettled whenever either tier is nonzero.
            let exact_rate_known =
                !self.saw_nonzero_cache_tokens && cache_creation == 0 && cache_read == 0;
            return (
                TokenUsage {
                    prompt_tokens,
                    completion_tokens: output_tokens,
                    cached_tokens: cache_read,
                },
                exact_rate_known,
            );
        }
        let fallback = fallback_token_usage(request, content);
        // Preserve known reported cache/input components as overflow-safe lower bounds when
        // estimating missing counters so partial usage never undercounts reported prompt tokens.
        let known_cache_prompt = cache_creation.saturating_add(cache_read);
        let prompt_tokens = match self.input_tokens {
            Some(base) => base.saturating_add(known_cache_prompt),
            None => fallback.prompt_tokens.max(known_cache_prompt),
        };
        let completion_tokens = if self.saw_final_output_tokens {
            self.output_tokens.unwrap_or(fallback.completion_tokens)
        } else {
            self.output_tokens.map_or(fallback.completion_tokens, |o| {
                o.max(fallback.completion_tokens)
            })
        };
        (
            TokenUsage {
                prompt_tokens,
                completion_tokens,
                cached_tokens: cache_read,
            },
            false,
        )
    }
}

impl ModelProvider for AnthropicProvider {
    fn name(&self) -> &str {
        self.config.name.as_str()
    }

    fn complete<'a>(
        &'a self,
        target: &'a RouteTarget,
        request: &'a ChatRequest,
    ) -> ProviderFuture<'a, ChatResponse> {
        Box::pin(async move {
            let defaults = CompletionOptions::default();
            let comp = self
                .complete_with_options(target, request, &defaults)
                .await?;
            Ok(comp.response)
        })
    }

    fn complete_with_options<'a>(
        &'a self,
        target: &'a RouteTarget,
        request: &'a ChatRequest,
        options: &'a CompletionOptions,
    ) -> ProviderFuture<'a, ProviderCompletion> {
        Box::pin(async move {
            let start = Instant::now();
            let provider_name = self.config.name.as_str().to_owned();

            let mut system_parts = Vec::new();
            let mut owned_tool_msgs = Vec::new();
            let mut wire_messages_idx: Vec<(&'static str, Result<usize, &str>)> = Vec::new();
            for m in &request.messages {
                match m.role {
                    Role::System => system_parts.push(m.content.as_str()),
                    Role::User => wire_messages_idx.push(("user", Err(m.content.as_str()))),
                    Role::Assistant => {
                        wire_messages_idx.push(("assistant", Err(m.content.as_str())));
                    }
                    Role::Tool => {
                        let idx = owned_tool_msgs.len();
                        owned_tool_msgs.push(format!("[tool] {}", m.content));
                        wire_messages_idx.push(("user", Ok(idx)));
                    }
                }
            }
            let system_joined = if system_parts.is_empty() {
                None
            } else {
                Some(system_parts.join("\n\n"))
            };
            let mut messages: Vec<AnthropicMessage<'_>> = wire_messages_idx
                .into_iter()
                .map(|(role, src)| AnthropicMessage {
                    role,
                    content: match src {
                        Ok(i) => owned_tool_msgs[i].as_str(),
                        Err(s) => s,
                    },
                })
                .collect();
            if messages.is_empty() {
                messages.push(AnthropicMessage {
                    role: "user",
                    content: "Proceed.",
                });
            }
            let tools: Vec<AnthropicTool<'_>> = options
                .tools
                .iter()
                .map(|t| AnthropicTool {
                    name: t.name.as_str(),
                    description: t.description.as_deref(),
                    input_schema: &t.parameters,
                })
                .collect();
            let tool_choice = options.tool_choice.as_ref().map(|tc| match tc {
                ToolChoice::Auto => serde_json::json!({ "type": "auto" }),
                ToolChoice::None => serde_json::json!({ "type": "none" }),
                ToolChoice::Required => serde_json::json!({ "type": "any" }),
                ToolChoice::Tool { name } => serde_json::json!({ "type": "tool", "name": name }),
            });

            let payload = serde_json::to_vec(&AnthropicRequest {
                model: target.model.as_str(),
                max_tokens: request.max_output_tokens.max(1),
                system: system_joined.as_deref(),
                messages,
                temperature: options.temperature,
                top_p: options.top_p,
                stop_sequences: options.stop.iter().map(String::as_str).collect(),
                tools,
                tool_choice,
                stream: false,
            })
            .map_err(|err| ProviderError::Rejected {
                provider: provider_name.clone(),
                detail: format!("request serialization failed: {err}"),
            })?;

            let deadline = tokio::time::Instant::now() + self.config.timeout;
            let http_resp = tokio::time::timeout_at(
                deadline,
                self.client
                    .post(self.config.endpoint_uri.to_string())
                    .header(CONTENT_TYPE, "application/json")
                    .header("x-api-key", &self.config.api_key)
                    .header("anthropic-version", &self.config.anthropic_version)
                    .body(payload)
                    .send(),
            )
            .await
            .map_err(|_| ProviderError::IndeterminateSpend {
                provider: provider_name.clone(),
                detail: format!("upstream timed out after {:?}", self.config.timeout),
            })?
            .map_err(|err| super::classify_reqwest_send_error(&provider_name, err))?;

            let bytes = read_bounded_upstream_response(
                http_resp,
                deadline,
                self.config.max_response_bytes,
                &provider_name,
            )
            .await?;

            parse_anthropic_json_completion(&bytes, target, request, &provider_name, start)
        })
    }

    fn stream_timeout(&self) -> Duration {
        self.config.timeout
    }

    fn complete_streaming<'a>(
        &'a self,
        target: &'a RouteTarget,
        request: &'a ChatRequest,
        options: &'a CompletionOptions,
        delta_tx: mpsc::Sender<StreamDelta>,
    ) -> ProviderFuture<'a, ProviderCompletion> {
        Box::pin(async move {
            let start = Instant::now();
            let provider_name = self.config.name.as_str().to_owned();

            let mut system_parts = Vec::new();
            let mut owned_tool_msgs = Vec::new();
            let mut wire_messages_idx: Vec<(&'static str, Result<usize, &str>)> = Vec::new();
            for m in &request.messages {
                match m.role {
                    Role::System => system_parts.push(m.content.as_str()),
                    Role::User => wire_messages_idx.push(("user", Err(m.content.as_str()))),
                    Role::Assistant => {
                        wire_messages_idx.push(("assistant", Err(m.content.as_str())));
                    }
                    Role::Tool => {
                        let idx = owned_tool_msgs.len();
                        owned_tool_msgs.push(format!("[tool] {}", m.content));
                        wire_messages_idx.push(("user", Ok(idx)));
                    }
                }
            }
            let system_joined = if system_parts.is_empty() {
                None
            } else {
                Some(system_parts.join("\n\n"))
            };
            let mut messages: Vec<AnthropicMessage<'_>> = wire_messages_idx
                .into_iter()
                .map(|(role, src)| AnthropicMessage {
                    role,
                    content: match src {
                        Ok(i) => owned_tool_msgs[i].as_str(),
                        Err(s) => s,
                    },
                })
                .collect();
            if messages.is_empty() {
                messages.push(AnthropicMessage {
                    role: "user",
                    content: "Proceed.",
                });
            }
            let tools: Vec<AnthropicTool<'_>> = options
                .tools
                .iter()
                .map(|t| AnthropicTool {
                    name: t.name.as_str(),
                    description: t.description.as_deref(),
                    input_schema: &t.parameters,
                })
                .collect();
            let tool_choice = options.tool_choice.as_ref().map(|tc| match tc {
                ToolChoice::Auto => serde_json::json!({ "type": "auto" }),
                ToolChoice::None => serde_json::json!({ "type": "none" }),
                ToolChoice::Required => serde_json::json!({ "type": "any" }),
                ToolChoice::Tool { name } => serde_json::json!({ "type": "tool", "name": name }),
            });

            let payload = serde_json::to_vec(&AnthropicRequest {
                model: target.model.as_str(),
                max_tokens: request.max_output_tokens.max(1),
                system: system_joined.as_deref(),
                messages,
                temperature: options.temperature,
                top_p: options.top_p,
                stop_sequences: options.stop.iter().map(String::as_str).collect(),
                tools,
                tool_choice,
                stream: true,
            })
            .map_err(|err| ProviderError::Rejected {
                provider: provider_name.clone(),
                detail: format!("request serialization failed: {err}"),
            })?;

            let deadline = tokio::time::Instant::now() + self.config.timeout;
            let http_resp = tokio::time::timeout_at(
                deadline,
                self.client
                    .post(self.config.endpoint_uri.to_string())
                    .header(CONTENT_TYPE, "application/json")
                    .header(ACCEPT, "text/event-stream")
                    .header("x-api-key", &self.config.api_key)
                    .header("anthropic-version", &self.config.anthropic_version)
                    .body(payload)
                    .send(),
            )
            .await
            .map_err(|_| ProviderError::IndeterminateSpend {
                provider: provider_name.clone(),
                detail: format!("upstream timed out after {:?}", self.config.timeout),
            })?
            .map_err(|err| super::classify_reqwest_send_error(&provider_name, err))?;

            if !is_sse_response(&http_resp) {
                let bytes = read_bounded_upstream_response(
                    http_resp,
                    deadline,
                    self.config.max_response_bytes,
                    &provider_name,
                )
                .await?;
                let comp = parse_anthropic_json_completion(
                    &bytes,
                    target,
                    request,
                    &provider_name,
                    start,
                )?;
                emit_completion_deltas(&comp, &delta_tx, deadline, &provider_name).await?;
                return Ok(comp);
            }

            let mut acc = AnthropicStreamAccumulator::new(&provider_name);

            read_bounded_sse_events(
                http_resp,
                deadline,
                self.config.max_response_bytes,
                &provider_name,
                Some(&delta_tx),
                |ev, data, out| acc.apply_named_event(ev, data, Some(out)),
            )
            .await?;

            acc.finish(
                target,
                request,
                &provider_name,
                start,
                Some((&delta_tx, deadline)),
            )
            .await
        })
    }
}

#[derive(Default)]
struct AnthropicStreamAccumulator {
    provider_name: String,
    content: String,
    partial_tools: BTreeMap<usize, (String, String, String)>,
    stop_reason: Option<String>,
    saw_message_stop: bool,
    usage: AnthropicUsageAccumulator,
    output_seq: u64,
    measured_output_seq: u64,
}

impl AnthropicStreamAccumulator {
    fn new(provider_name: &str) -> Self {
        Self {
            provider_name: provider_name.to_owned(),
            ..Self::default()
        }
    }

    #[cfg(test)]
    fn apply_event(
        &mut self,
        data: &str,
        out_deltas: Option<&mut Vec<StreamDelta>>,
    ) -> Result<(), ProviderError> {
        self.apply_named_event("", data, out_deltas)
    }

    fn apply_named_event(
        &mut self,
        event_name: &str,
        data: &str,
        out_deltas: Option<&mut Vec<StreamDelta>>,
    ) -> Result<(), ProviderError> {
        let is_error_event = event_name.trim().eq_ignore_ascii_case("error");
        let provider = if self.provider_name.is_empty() {
            "anthropic"
        } else {
            self.provider_name.as_str()
        };
        let trimmed = data.trim();
        if trimmed.is_empty() {
            if is_error_event {
                return Err(ProviderError::IndeterminateSpend {
                    provider: provider.to_owned(),
                    detail: "upstream SSE stream emitted empty error event".to_owned(),
                });
            }
            return Ok(());
        }
        if self.saw_message_stop {
            return Err(ProviderError::IndeterminateSpend {
                provider: provider.to_owned(),
                detail: "upstream SSE stream emitted unexpected event after message_stop terminal marker"
                    .to_owned(),
            });
        }
        let Ok((val, dup_flags)) = super::parse_json_str_checking_decision_duplicates(trimmed)
        else {
            return Err(ProviderError::IndeterminateSpend {
                provider: provider.to_owned(),
                detail: if is_error_event {
                    "upstream SSE error event with unreadable payload".to_owned()
                } else {
                    "upstream SSE stream emitted malformed JSON event".to_owned()
                },
            });
        };
        if dup_flags.error_or_receipt_key {
            return Err(ProviderError::IndeterminateSpend {
                provider: provider.to_owned(),
                detail: "upstream SSE stream emitted ambiguous duplicate error fields".to_owned(),
            });
        }
        if !val.is_object() {
            return Err(ProviderError::IndeterminateSpend {
                provider: provider.to_owned(),
                detail: "upstream SSE stream emitted unsupported non-object JSON payload"
                    .to_owned(),
            });
        }
        if is_error_event || super::is_structured_error_envelope(&val) {
            if dup_flags.usage_or_counter_key || dup_flags.output_or_tool_key {
                return Err(ProviderError::IndeterminateSpend {
                    provider: provider.to_owned(),
                    detail: "upstream SSE error event emitted ambiguous duplicate usage or output fields"
                        .to_owned(),
                });
            }
            let emitted = !self.content.is_empty()
                || !self.partial_tools.is_empty()
                || self.stop_reason.is_some()
                || self.saw_message_stop
                || self.usage.has_billing_evidence()
                || super::has_output_or_tool_evidence_in_json(&val);
            return Err(super::classify_sse_error_envelope(provider, &val, emitted));
        }
        if super::has_explicit_billing_failure_or_receipt_in_json(&val) {
            return Err(ProviderError::IndeterminateSpend {
                provider: provider.to_owned(),
                detail: "upstream SSE stream emitted an unresolved billing receipt or failure code"
                    .to_owned(),
            });
        }
        if dup_flags.usage_or_counter_key || dup_flags.output_or_tool_key {
            self.usage.invalidate();
        }
        if super::has_any_billing_evidence_in_json(&val)
            || super::has_output_or_tool_evidence_in_json(&val)
        {
            self.usage.note_billing_evidence();
        }
        match val.get("type").and_then(serde_json::Value::as_str) {
            Some("message_start") => {
                match serde_json::from_str::<AnthropicSseUsageProbe>(trimmed) {
                    Ok(probe) => {
                        if let Some(u_map) = probe.message.and_then(|m| m.usage) {
                            // `message_start` reports input_tokens and cache counters; final
                            // output_tokens arrives in `message_delta`, so ignore start output_tokens.
                            let _ = self.usage.observe_usage_map(&u_map, false);
                        }
                    }
                    Err(_) => {
                        self.usage.invalidate();
                    }
                }
            }
            Some("content_block_start") => {
                let idx = val
                    .get("index")
                    .and_then(serde_json::Value::as_u64)
                    .unwrap_or(0) as usize;
                if let Some(block) = val.get("content_block")
                    && block.get("type").and_then(serde_json::Value::as_str) == Some("tool_use")
                {
                    let id = block
                        .get("id")
                        .and_then(serde_json::Value::as_str)
                        .unwrap_or("")
                        .to_owned();
                    let name = block
                        .get("name")
                        .and_then(serde_json::Value::as_str)
                        .unwrap_or("")
                        .to_owned();
                    self.partial_tools.insert(idx, (id, name, String::new()));
                    self.output_seq = self.output_seq.saturating_add(1);
                }
            }
            Some("content_block_delta") => {
                let idx = val
                    .get("index")
                    .and_then(serde_json::Value::as_u64)
                    .unwrap_or(0) as usize;
                if let Some(delta) = val.get("delta") {
                    match delta.get("type").and_then(serde_json::Value::as_str) {
                        Some("text_delta") => {
                            if let Some(text) =
                                delta.get("text").and_then(serde_json::Value::as_str)
                                && !text.is_empty()
                            {
                                self.content.push_str(text);
                                self.output_seq = self.output_seq.saturating_add(1);
                                if let Some(out) = out_deltas {
                                    out.push(StreamDelta::Text(text.to_owned()));
                                }
                            }
                        }
                        Some("input_json_delta") => {
                            if let Some(pj) = delta
                                .get("partial_json")
                                .and_then(serde_json::Value::as_str)
                                && !pj.is_empty()
                                && let Some(entry) = self.partial_tools.get_mut(&idx)
                            {
                                entry.2.push_str(pj);
                                self.output_seq = self.output_seq.saturating_add(1);
                            }
                        }
                        _ => {}
                    }
                }
            }
            Some("message_delta") => {
                if let Some(sr) = val
                    .get("delta")
                    .and_then(|d| d.get("stop_reason"))
                    .and_then(serde_json::Value::as_str)
                {
                    self.stop_reason = Some(sr.to_owned());
                }
                match serde_json::from_str::<AnthropicSseUsageProbe>(trimmed) {
                    Ok(probe) => {
                        if let Some(u_map) = probe.usage
                            && self.usage.observe_usage_map(&u_map, true)
                        {
                            self.measured_output_seq = self.output_seq;
                        }
                    }
                    Err(_) => {
                        self.usage.invalidate();
                    }
                }
            }
            Some("message_stop") => {
                self.saw_message_stop = true;
            }
            _ => {}
        }
        Ok(())
    }

    async fn finish(
        mut self,
        target: &RouteTarget,
        request: &ChatRequest,
        provider_name: &str,
        start: Instant,
        delta_sink: Option<(&mpsc::Sender<StreamDelta>, tokio::time::Instant)>,
    ) -> Result<ProviderCompletion, ProviderError> {
        let mut tool_calls = Vec::with_capacity(self.partial_tools.len());
        for (idx, (id, name, raw_json)) in self.partial_tools {
            let raw_arguments = if raw_json.trim().is_empty() {
                "{}".to_owned()
            } else {
                raw_json
            };
            let arguments = serde_json::from_str::<serde_json::Value>(&raw_arguments)
                .unwrap_or_else(|_| serde_json::Value::String(raw_arguments.clone()));
            let call = ToolCall {
                id: if id.is_empty() {
                    format!("toolu_lupum_{idx}")
                } else {
                    id
                },
                name,
                arguments,
                raw_arguments,
            };
            tool_calls.push(call);
        }
        if self.content.is_empty() && tool_calls.is_empty() {
            return Err(ProviderError::IndeterminateSpend {
                provider: provider_name.to_owned(),
                detail: "Anthropic SSE stream ended without text or tool_use blocks".to_owned(),
            });
        }
        if !self.saw_message_stop && self.stop_reason.is_none() {
            return Err(ProviderError::IndeterminateSpend {
                provider: provider_name.to_owned(),
                detail: "Anthropic SSE stream closed before stop_reason or message_stop".to_owned(),
            });
        }
        let finish_reason = match self.stop_reason.as_deref() {
            Some("tool_use") => "tool_calls".to_owned(),
            Some("max_tokens") => "length".to_owned(),
            Some("end_turn") | None => {
                if tool_calls.is_empty() {
                    "stop".to_owned()
                } else {
                    "tool_calls".to_owned()
                }
            }
            Some(other) => other.to_owned(),
        };
        if self.output_seq > self.measured_output_seq {
            self.usage.invalidate();
        }
        let (usage, usage_measured) = self.usage.resolve(request, &self.content);
        let latency_us = start.elapsed().as_micros().min(u128::from(u64::MAX)) as u64;
        if let Some((tx, deadline)) = delta_sink {
            for call in &tool_calls {
                match tokio::time::timeout_at(
                    deadline,
                    tx.send(StreamDelta::ToolCall(call.clone())),
                )
                .await
                {
                    Ok(Ok(())) => {}
                    Ok(Err(_)) => {
                        return Err(ProviderError::StreamDeliveryFailed {
                            provider: provider_name.to_owned(),
                            detail: "streaming consumer closed before final Anthropic tool call deltas were delivered"
                                .to_owned(),
                            usage,
                            usage_measured,
                        });
                    }
                    Err(_) => {
                        return Err(ProviderError::StreamDeliveryFailed {
                            provider: provider_name.to_owned(),
                            detail: "timed out delivering final Anthropic tool call deltas to streaming consumer"
                                .to_owned(),
                            usage,
                            usage_measured,
                        });
                    }
                }
            }
        }
        Ok(ProviderCompletion {
            response: ChatResponse {
                provider: target.provider.clone(),
                model: target.model.clone(),
                content: self.content,
                usage,
                latency_us,
            },
            tool_calls,
            finish_reason,
            usage_measured,
        })
    }
}

fn parse_anthropic_json_completion(
    bytes: &[u8],
    target: &RouteTarget,
    request: &ChatRequest,
    provider_name: &str,
    start: Instant,
) -> Result<ProviderCompletion, ProviderError> {
    let usage_certainty_valid =
        super::validate_success_json_completion_envelope(bytes, provider_name)?;
    let parsed: AnthropicResponse =
        serde_json::from_slice(bytes).map_err(|err| ProviderError::IndeterminateSpend {
            provider: provider_name.to_owned(),
            detail: super::format_json_parse_error("Anthropic", &err),
        })?;
    let mut text_blocks = Vec::new();
    let mut tool_calls = Vec::new();
    for (idx, block) in parsed.content.into_iter().enumerate() {
        if block.kind == "text"
            && let Some(text) = block.text
        {
            text_blocks.push(text);
        } else if block.kind == "tool_use"
            && let Some(name) = block.name
        {
            let arguments = block.input.unwrap_or_else(|| serde_json::json!({}));
            let raw_arguments =
                serde_json::to_string(&arguments).unwrap_or_else(|_| "{}".to_owned());
            tool_calls.push(ToolCall {
                id: block.id.unwrap_or_else(|| format!("toolu_lupum_{idx}")),
                name,
                arguments,
                raw_arguments,
            });
        }
    }
    if text_blocks.is_empty() && tool_calls.is_empty() {
        return Err(ProviderError::IndeterminateSpend {
            provider: provider_name.to_owned(),
            detail: "Anthropic returned neither text nor tool_use content blocks".to_owned(),
        });
    }
    let content = text_blocks.join("\n");
    let finish_reason = match parsed.stop_reason.as_deref() {
        Some("tool_use") => "tool_calls".to_owned(),
        Some("max_tokens") => "length".to_owned(),
        Some("end_turn") | None => {
            if tool_calls.is_empty() {
                "stop".to_owned()
            } else {
                "tool_calls".to_owned()
            }
        }
        Some(other) => other.to_owned(),
    };
    let mut observed = AnthropicUsageAccumulator::default();
    if !usage_certainty_valid {
        observed.invalidate();
    }
    match serde_json::from_slice::<AnthropicJsonUsageProbe>(bytes) {
        Ok(probe) => {
            if let Some(u_map) = &probe.usage {
                let _ = observed.observe_usage_map(u_map, true);
            }
        }
        Err(_) => {
            observed.invalidate();
        }
    }
    let (usage, usage_measured) = observed.resolve(request, &content);
    let latency_us = start.elapsed().as_micros().min(u128::from(u64::MAX)) as u64;
    Ok(ProviderCompletion {
        response: ChatResponse {
            provider: target.provider.clone(),
            model: target.model.clone(),
            content,
            usage,
            latency_us,
        },
        tool_calls,
        finish_reason,
        usage_measured,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use loup::{ModelMessage, RequestId, SessionId};

    fn sample_target_and_request() -> (RouteTarget, ChatRequest) {
        let target = RouteTarget {
            route_id: ValidatedName::new("anthropic-test").unwrap(),
            provider: ValidatedName::new("anthropic").unwrap(),
            model: ValidatedName::new("claude-3-5-haiku").unwrap(),
            max_context_tokens: 8192,
            cost_in_micro_usd_per_1k: 1_000,
            cost_out_micro_usd_per_1k: 2_000,
            weight: 10,
            enabled: true,
        };
        let request = ChatRequest {
            session: SessionId(2),
            request_id: RequestId(2),
            route_hint: None,
            messages: vec![ModelMessage::new(Role::User, "check anthropic usage")],
            max_output_tokens: 64,
            max_cost_micro_usd: None,
            routing_seed: 2,
            task_group: None,
            prompt_tokens_upper_bound: Some(36),
        };
        (target, request)
    }

    #[test]
    fn json_usage_requires_both_input_and_output_tokens() {
        let (target, request) = sample_target_and_request();

        let empty_usage =
            br#"{"content":[{"type":"text","text":"ok"}],"stop_reason":"end_turn","usage":{}}"#;
        let comp = parse_anthropic_json_completion(
            empty_usage,
            &target,
            &request,
            "anthropic",
            Instant::now(),
        )
        .unwrap();
        assert!(!comp.usage_measured);

        let partial_usage =
            br#"{"content":[{"type":"text","text":"ok"}],"usage":{"input_tokens":14}}"#;
        let comp = parse_anthropic_json_completion(
            partial_usage,
            &target,
            &request,
            "anthropic",
            Instant::now(),
        )
        .unwrap();
        assert!(!comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 14);

        let complete_usage =
            br#"{"content":[{"type":"text","text":"ok"}],"usage":{"input_tokens":14,"output_tokens":9}}"#;
        let comp = parse_anthropic_json_completion(
            complete_usage,
            &target,
            &request,
            "anthropic",
            Instant::now(),
        )
        .unwrap();
        assert!(comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 14);
        assert_eq!(comp.response.usage.completion_tokens, 9);
        assert_eq!(comp.response.usage.cached_tokens, 0);

        // Nonzero Anthropic cache creation/read tiers must be included in prompt_tokens and
        // treated as unmeasured because RouteTarget does not carry separate cache-tier prices.
        let cached_usage = br#"{"content":[{"type":"text","text":"ok"}],"usage":{"input_tokens":14,"output_tokens":9,"cache_creation_input_tokens":5,"cache_read_input_tokens":3}}"#;
        let comp = parse_anthropic_json_completion(
            cached_usage,
            &target,
            &request,
            "anthropic",
            Instant::now(),
        )
        .unwrap();
        assert!(!comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 22);
        assert_eq!(comp.response.usage.completion_tokens, 9);
        assert_eq!(comp.response.usage.cached_tokens, 3);
    }

    #[tokio::test]
    async fn sse_usage_requires_both_message_start_and_message_delta_counters() {
        let (target, request) = sample_target_and_request();

        // Only message_start (with placeholder output_tokens) + message_stop must NOT be treated as measured.
        let mut start_only = AnthropicStreamAccumulator::default();
        start_only.apply_event(
            r#"{"type":"message_start","message":{"usage":{"input_tokens":22,"output_tokens":1}}}"#,
            None,
        ).unwrap();
        start_only.apply_event(
            r#"{"type":"content_block_delta","index":0,"delta":{"type":"text_delta","text":"hi"}}"#,
            None,
        ).unwrap();
        start_only
            .apply_event(r#"{"type":"message_stop"}"#, None)
            .unwrap();
        let comp = start_only
            .finish(&target, &request, "anthropic", Instant::now(), None)
            .await
            .unwrap();
        assert!(!comp.usage_measured);

        // Clean EOF without `stop_reason` or `message_stop` fails with `IndeterminateSpend`.
        let mut premature = AnthropicStreamAccumulator::new("anthropic");
        premature
            .apply_event(
                r#"{"type":"message_start","message":{"usage":{"input_tokens":22}}}"#,
                None,
            )
            .unwrap();
        premature
            .apply_event(
                r#"{"type":"content_block_delta","index":0,"delta":{"type":"text_delta","text":"partial"}}"#,
                None,
            )
            .unwrap();
        assert!(matches!(
            premature
                .finish(&target, &request, "anthropic", Instant::now(), None)
                .await
                .unwrap_err(),
            ProviderError::IndeterminateSpend { .. }
        ));

        // Only message_delta without input_tokens must NOT be treated as measured.
        let mut delta_only = AnthropicStreamAccumulator::default();
        delta_only.apply_event(
            r#"{"type":"content_block_delta","index":0,"delta":{"type":"text_delta","text":"hi"}}"#,
            None,
        ).unwrap();
        delta_only.apply_event(
            r#"{"type":"message_delta","delta":{"stop_reason":"end_turn"},"usage":{"output_tokens":6}}"#,
            None,
        ).unwrap();
        let comp = delta_only
            .finish(&target, &request, "anthropic", Instant::now(), None)
            .await
            .unwrap();
        assert!(!comp.usage_measured);

        // Both message_start input_tokens and message_delta output_tokens without cache tiers -> measured.
        let mut complete = AnthropicStreamAccumulator::default();
        complete
            .apply_event(
                r#"{"type":"message_start","message":{"usage":{"input_tokens":22}}}"#,
                None,
            )
            .unwrap();
        complete.apply_event(
            r#"{"type":"content_block_delta","index":0,"delta":{"type":"text_delta","text":"hi"}}"#,
            None,
        ).unwrap();
        complete.apply_event(
            r#"{"type":"message_delta","delta":{"stop_reason":"end_turn"},"usage":{"output_tokens":6}}"#,
            None,
        ).unwrap();
        let comp = complete
            .finish(&target, &request, "anthropic", Instant::now(), None)
            .await
            .unwrap();
        assert!(comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 22);
        assert_eq!(comp.response.usage.completion_tokens, 6);
        assert_eq!(comp.response.usage.cached_tokens, 0);

        // SSE with cache_read + cache_creation normalizes full prompt_tokens (22 + 10 + 5 = 37)
        // AND keeps usage_measured=false because cache tiers have separate pricing rates.
        let mut with_cache_sse = AnthropicStreamAccumulator::default();
        with_cache_sse.apply_event(
            r#"{"type":"message_start","message":{"usage":{"input_tokens":22,"cache_creation_input_tokens":10,"cache_read_input_tokens":5}}}"#,
            None,
        ).unwrap();
        with_cache_sse.apply_event(
            r#"{"type":"content_block_delta","index":0,"delta":{"type":"text_delta","text":"hi"}}"#,
            None,
        ).unwrap();
        with_cache_sse.apply_event(
            r#"{"type":"message_delta","delta":{"stop_reason":"end_turn"},"usage":{"output_tokens":6}}"#,
            None,
        ).unwrap();
        let comp = with_cache_sse
            .finish(&target, &request, "anthropic", Instant::now(), None)
            .await
            .unwrap();
        assert!(!comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 37);
        assert_eq!(comp.response.usage.completion_tokens, 6);
        assert_eq!(comp.response.usage.cached_tokens, 5);

        // JSON with cache_creation + cache_read likewise sums full prompt_tokens and keeps unsettled.
        let cache_json = br#"{"content":[{"type":"text","text":"hi"}],"stop_reason":"end_turn","usage":{"input_tokens":20,"cache_creation_input_tokens":15,"cache_read_input_tokens":5,"output_tokens":8}}"#;
        let comp = parse_anthropic_json_completion(
            cache_json,
            &target,
            &request,
            "anthropic",
            Instant::now(),
        )
        .unwrap();
        assert!(!comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 40);
        assert_eq!(comp.response.usage.completion_tokens, 8);
        assert_eq!(comp.response.usage.cached_tokens, 5);

        // JSON where input_tokens + cache_creation overflows u64 -> unsettled.
        let overflow_json = format!(
            r#"{{"content":[{{"type":"text","text":"hi"}}],"stop_reason":"end_turn","usage":{{"input_tokens":{},"cache_creation_input_tokens":1,"output_tokens":4}}}}"#,
            u64::MAX
        );
        let comp = parse_anthropic_json_completion(
            overflow_json.as_bytes(),
            &target,
            &request,
            "anthropic",
            Instant::now(),
        )
        .unwrap();
        assert!(!comp.usage_measured);

        // Valid message_start + message_delta followed by non-object usage container -> unsettled!
        let mut bad_container = AnthropicStreamAccumulator::default();
        bad_container
            .apply_event(
                r#"{"type":"message_start","message":{"usage":{"input_tokens":22}}}"#,
                None,
            )
            .unwrap();
        bad_container.apply_event(
            r#"{"type":"content_block_delta","index":0,"delta":{"type":"text_delta","text":"hi"}}"#,
            None,
        ).unwrap();
        bad_container.apply_event(
            r#"{"type":"message_delta","delta":{"stop_reason":"end_turn"},"usage":{"output_tokens":6}}"#,
            None,
        ).unwrap();
        bad_container
            .apply_event(
                r#"{"type":"message_delta","delta":{"stop_reason":"end_turn"},"usage":"corrupt"}"#,
                None,
            )
            .unwrap();
        let comp = bad_container
            .finish(&target, &request, "anthropic", Instant::now(), None)
            .await
            .unwrap();
        assert!(!comp.usage_measured);

        // Valid intermediate usage followed by malformed JSON data frame fails closed as
        // `IndeterminateSpend` so truncated content or discarded upstream errors never succeed.
        let mut truncated = AnthropicStreamAccumulator::default();
        truncated
            .apply_event(
                r#"{"type":"message_start","message":{"usage":{"input_tokens":22}}}"#,
                None,
            )
            .unwrap();
        truncated.apply_event(
            r#"{"type":"content_block_delta","index":0,"delta":{"type":"text_delta","text":"hi"}}"#,
            None,
        ).unwrap();
        truncated.apply_event(
            r#"{"type":"message_delta","delta":{"stop_reason":"end_turn"},"usage":{"output_tokens":6}}"#,
            None,
        ).unwrap();
        let malformed_err = truncated
            .apply_event(r#"{"type":"message_delta","usage":{"output_tokens""#, None)
            .unwrap_err();
        assert!(matches!(
            malformed_err,
            ProviderError::IndeterminateSpend { .. }
        ));

        // Duplicate text/delta keys on a non-error SSE event followed by valid usage must
        // invalidate usage certainty (`usage_measured == false`).
        let mut dup_out = AnthropicStreamAccumulator::default();
        dup_out
            .apply_event(
                r#"{"type":"message_start","message":{"usage":{"input_tokens":22}}}"#,
                None,
            )
            .unwrap();
        dup_out
            .apply_event(
                r#"{"type":"content_block_delta","index":0,"delta":{"type":"text_delta","text":"first","text":"second"}}"#,
                None,
            )
            .unwrap();
        dup_out
            .apply_event(
                r#"{"type":"message_delta","delta":{"stop_reason":"end_turn"},"usage":{"output_tokens":6}}"#,
                None,
            )
            .unwrap();
        dup_out
            .apply_event(r#"{"type":"message_stop"}"#, None)
            .unwrap();
        let dup_comp = dup_out
            .finish(&target, &request, "anthropic", Instant::now(), None)
            .await
            .unwrap();
        assert!(
            !dup_comp.usage_measured,
            "duplicate text key in Anthropic SSE frame must invalidate usage_measured"
        );

        // Text delta arriving AFTER message_delta leaves final output uncovered -> unsettled!
        let mut late_delta = AnthropicStreamAccumulator::default();
        late_delta
            .apply_event(
                r#"{"type":"message_start","message":{"usage":{"input_tokens":22}}}"#,
                None,
            )
            .unwrap();
        late_delta.apply_event(
            r#"{"type":"content_block_delta","index":0,"delta":{"type":"text_delta","text":"hi"}}"#,
            None,
        ).unwrap();
        late_delta.apply_event(
            r#"{"type":"message_delta","delta":{"stop_reason":"end_turn"},"usage":{"output_tokens":6}}"#,
            None,
        ).unwrap();
        late_delta.apply_event(
            r#"{"type":"content_block_delta","index":0,"delta":{"type":"text_delta","text":" more"}}"#,
            None,
        ).unwrap();
        let comp = late_delta
            .finish(&target, &request, "anthropic", Instant::now(), None)
            .await
            .unwrap();
        assert_eq!(comp.response.content, "hi more");
        assert!(!comp.usage_measured);

        // Valid intermediate measured stream followed by duplicate top-level `usage` in a final
        // `message_delta` (with no additional output) MUST invalidate usage certainty.
        let mut dup_delta_usage = AnthropicStreamAccumulator::default();
        dup_delta_usage.apply_event(
            r#"{"type":"message_start","message":{"usage":{"input_tokens":12,"output_tokens":0}}}"#,
            None,
        ).unwrap();
        dup_delta_usage.apply_event(
            r#"{"type":"content_block_delta","index":0,"delta":{"type":"text_delta","text":"hi"}}"#,
            None,
        ).unwrap();
        dup_delta_usage.apply_event(
            r#"{"type":"message_delta","delta":{"stop_reason":"end_turn"},"usage":{"output_tokens":4}}"#,
            None,
        ).unwrap();
        dup_delta_usage.apply_event(
            r#"{"type":"message_delta","delta":{"stop_reason":"end_turn"},"usage":{"output_tokens":4},"usage":{"output_tokens":999}}"#,
            None,
        ).unwrap();
        let comp = dup_delta_usage
            .finish(&target, &request, "anthropic", Instant::now(), None)
            .await
            .unwrap();
        assert_eq!(comp.response.content, "hi");
        assert!(!comp.usage_measured);

        // Duplicate top-level `message` container in `message_start` MUST also invalidate.
        let mut dup_start_msg = AnthropicStreamAccumulator::default();
        dup_start_msg.apply_event(
            r#"{"type":"message_start","message":{"usage":{"input_tokens":12,"output_tokens":0}},"message":{"usage":{"input_tokens":999,"output_tokens":0}}}"#,
            None,
        ).unwrap();
        dup_start_msg.apply_event(
            r#"{"type":"content_block_delta","index":0,"delta":{"type":"text_delta","text":"hi"}}"#,
            None,
        ).unwrap();
        dup_start_msg.apply_event(
            r#"{"type":"message_delta","delta":{"stop_reason":"end_turn"},"usage":{"output_tokens":4}}"#,
            None,
        ).unwrap();
        let comp = dup_start_msg
            .finish(&target, &request, "anthropic", Instant::now(), None)
            .await
            .unwrap();
        assert_eq!(comp.response.content, "hi");
        assert!(!comp.usage_measured);

        // Nonzero cache_read_input_tokens in `message_start` followed by zero in `message_delta`
        // MUST preserve the 100 cached tokens AND keep `usage_measured == false`.
        let mut cache_shrink_read = AnthropicStreamAccumulator::default();
        cache_shrink_read.apply_event(
            r#"{"type":"message_start","message":{"usage":{"input_tokens":12,"cache_read_input_tokens":100,"output_tokens":0}}}"#,
            None,
        ).unwrap();
        cache_shrink_read.apply_event(
            r#"{"type":"content_block_delta","index":0,"delta":{"type":"text_delta","text":"hi"}}"#,
            None,
        ).unwrap();
        cache_shrink_read.apply_event(
            r#"{"type":"message_delta","delta":{"stop_reason":"end_turn"},"usage":{"cache_read_input_tokens":0,"output_tokens":5}}"#,
            None,
        ).unwrap();
        let comp = cache_shrink_read
            .finish(&target, &request, "anthropic", Instant::now(), None)
            .await
            .unwrap();
        assert_eq!(comp.response.content, "hi");
        assert!(!comp.usage_measured);
        assert_eq!(comp.response.usage.cached_tokens, 100);
        assert_eq!(comp.response.usage.prompt_tokens, 112);
        assert_eq!(comp.response.usage.completion_tokens, 5);

        // Same for cache_creation_input_tokens dropping from 50 to 0 in `message_delta`.
        let mut cache_shrink_create = AnthropicStreamAccumulator::default();
        cache_shrink_create.apply_event(
            r#"{"type":"message_start","message":{"usage":{"input_tokens":12,"cache_creation_input_tokens":50,"output_tokens":0}}}"#,
            None,
        ).unwrap();
        cache_shrink_create.apply_event(
            r#"{"type":"content_block_delta","index":0,"delta":{"type":"text_delta","text":"hi"}}"#,
            None,
        ).unwrap();
        cache_shrink_create.apply_event(
            r#"{"type":"message_delta","delta":{"stop_reason":"end_turn"},"usage":{"cache_creation_input_tokens":0,"output_tokens":5}}"#,
            None,
        ).unwrap();
        let comp = cache_shrink_create
            .finish(&target, &request, "anthropic", Instant::now(), None)
            .await
            .unwrap();
        assert_eq!(comp.response.content, "hi");
        assert!(!comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 62);
        assert_eq!(comp.response.usage.completion_tokens, 5);
    }

    #[test]
    fn json_malformed_usage_preserves_content_as_unmeasured() {
        let (target, request) = sample_target_and_request();
        let payload = br#"{"content":[{"type":"text","text":"kept-claude"}],"stop_reason":"end_turn","usage":{"input_tokens":14,"output_tokens":"bad"}}"#;
        let comp = parse_anthropic_json_completion(
            payload,
            &target,
            &request,
            "anthropic",
            Instant::now(),
        )
        .expect("malformed Anthropic usage must preserve usable completion");
        assert_eq!(comp.response.content, "kept-claude");
        assert!(!comp.usage_measured);

        // Duplicate required counter keys in JSON must preserve content and stay unmeasured!
        let dup_payload = br#"{"content":[{"type":"text","text":"dup-claude"}],"stop_reason":"end_turn","usage":{"input_tokens":1000,"input_tokens":1,"output_tokens":2}}"#;
        let comp = parse_anthropic_json_completion(
            dup_payload,
            &target,
            &request,
            "anthropic",
            Instant::now(),
        )
        .expect("duplicate Anthropic usage keys must preserve completion");
        assert_eq!(comp.response.content, "dup-claude");
        assert!(!comp.usage_measured);

        // Duplicate top-level `usage` containers in JSON MUST preserve usable completion content
        // with `usage_measured == false` rather than returning ProviderError::Transient.
        let dup_top_usage = br#"{"content":[{"type":"text","text":"dup-claude-container"}],"stop_reason":"end_turn","usage":{"input_tokens":14,"output_tokens":6},"usage":{"input_tokens":1,"output_tokens":1}}"#;
        let comp = parse_anthropic_json_completion(
            dup_top_usage,
            &target,
            &request,
            "anthropic",
            Instant::now(),
        )
        .expect("duplicate top-level Anthropic usage container must preserve usable completion");
        assert_eq!(comp.response.content, "dup-claude-container");
        assert!(!comp.usage_measured);
    }

    #[test]
    fn json_parse_error_redacts_upstream_values_and_stays_bounded() {
        let (target, request) = sample_target_and_request();
        let secret = format!("sk-ant-SUPERSECRET-{}", "Y".repeat(1024));
        let bad_payload = format!(r#"{{"content":"{secret}"}}"#);
        let err = parse_anthropic_json_completion(
            bad_payload.as_bytes(),
            &target,
            &request,
            "anthropic",
            Instant::now(),
        )
        .unwrap_err();
        let msg = err.to_string();
        assert!(
            !msg.contains("SUPERSECRET"),
            "must not leak raw upstream value: {msg}"
        );
        assert!(
            msg.contains("data error at line 1"),
            "unexpected diagnostic: {msg}"
        );
        assert!(
            msg.len() <= 160,
            "parse diagnostic must stay bounded: {msg}"
        );
    }

    #[test]
    fn partial_usage_preserves_reported_cache_lower_bound_when_input_tokens_missing() {
        let (target, request) = sample_target_and_request();
        let payload = br#"{"content":[{"type":"text","text":"ok"}],"stop_reason":"end_turn","usage":{"cache_read_input_tokens":10000,"output_tokens":5}}"#;
        let comp = parse_anthropic_json_completion(
            payload,
            &target,
            &request,
            "anthropic",
            Instant::now(),
        )
        .unwrap();
        assert!(!comp.usage_measured);
        assert_eq!(comp.response.usage.cached_tokens, 10_000);
        assert_eq!(comp.response.usage.prompt_tokens, 10_000);
        assert_eq!(comp.response.usage.completion_tokens, 5);

        // Combined cache_creation + cache_read without input_tokens preserves full sum lower bound.
        let both_cache = br#"{"content":[{"type":"text","text":"ok"}],"stop_reason":"end_turn","usage":{"cache_creation_input_tokens":4000,"cache_read_input_tokens":6000,"output_tokens":5}}"#;
        let comp2 = parse_anthropic_json_completion(
            both_cache,
            &target,
            &request,
            "anthropic",
            Instant::now(),
        )
        .unwrap();
        assert!(!comp2.usage_measured);
        assert_eq!(comp2.response.usage.prompt_tokens, 10_000);
        assert_eq!(comp2.response.usage.cached_tokens, 6_000);
    }

    #[tokio::test]
    async fn message_start_malformed_and_regressing_output_tokens_invalidate_certainty() {
        let (target, request) = sample_target_and_request();

        // 1. Malformed `output_tokens` on `message_start` invalidates certainty even when a
        //    later `message_delta` reports valid `output_tokens`.
        let mut malformed_start = AnthropicStreamAccumulator::new("anthropic");
        malformed_start
            .apply_event(
                r#"{"type":"message_start","message":{"usage":{"input_tokens":22,"output_tokens":"invalid"}}}"#,
                None,
            )
            .unwrap();
        malformed_start
            .apply_event(
                r#"{"type":"content_block_delta","index":0,"delta":{"type":"text_delta","text":"hi"}}"#,
                None,
            )
            .unwrap();
        malformed_start
            .apply_event(
                r#"{"type":"message_delta","delta":{"stop_reason":"end_turn"},"usage":{"output_tokens":6}}"#,
                None,
            )
            .unwrap();
        malformed_start
            .apply_event(r#"{"type":"message_stop"}"#, None)
            .unwrap();
        let comp_malformed = malformed_start
            .finish(&target, &request, "anthropic", Instant::now(), None)
            .await
            .unwrap();
        assert!(
            !comp_malformed.usage_measured,
            "malformed message_start output_tokens must invalidate usage_measured"
        );
        assert_eq!(comp_malformed.response.usage.prompt_tokens, 22);
        assert_eq!(comp_malformed.response.usage.completion_tokens, 6);

        // 2. Regressing `output_tokens` (`message_start` 10 -> `message_delta` 6) invalidates
        //    certainty and retains the larger lower bound (10).
        let mut regressing_start = AnthropicStreamAccumulator::new("anthropic");
        regressing_start
            .apply_event(
                r#"{"type":"message_start","message":{"usage":{"input_tokens":22,"output_tokens":10}}}"#,
                None,
            )
            .unwrap();
        regressing_start
            .apply_event(
                r#"{"type":"content_block_delta","index":0,"delta":{"type":"text_delta","text":"hi"}}"#,
                None,
            )
            .unwrap();
        regressing_start
            .apply_event(
                r#"{"type":"message_delta","delta":{"stop_reason":"end_turn"},"usage":{"output_tokens":6}}"#,
                None,
            )
            .unwrap();
        regressing_start
            .apply_event(r#"{"type":"message_stop"}"#, None)
            .unwrap();
        let comp_regress = regressing_start
            .finish(&target, &request, "anthropic", Instant::now(), None)
            .await
            .unwrap();
        assert!(
            !comp_regress.usage_measured,
            "regressing output_tokens across message_start -> message_delta must invalidate usage_measured"
        );
        assert_eq!(comp_regress.response.usage.prompt_tokens, 22);
        assert_eq!(comp_regress.response.usage.completion_tokens, 10);

        // 3. Monotonic valid `output_tokens` (`message_start` 1 -> `message_delta` 6) stays measured.
        let mut valid_start = AnthropicStreamAccumulator::new("anthropic");
        valid_start
            .apply_event(
                r#"{"type":"message_start","message":{"usage":{"input_tokens":22,"output_tokens":1}}}"#,
                None,
            )
            .unwrap();
        valid_start
            .apply_event(
                r#"{"type":"content_block_delta","index":0,"delta":{"type":"text_delta","text":"hi"}}"#,
                None,
            )
            .unwrap();
        valid_start
            .apply_event(
                r#"{"type":"message_delta","delta":{"stop_reason":"end_turn"},"usage":{"output_tokens":6}}"#,
                None,
            )
            .unwrap();
        valid_start
            .apply_event(r#"{"type":"message_stop"}"#, None)
            .unwrap();
        let comp_valid = valid_start
            .finish(&target, &request, "anthropic", Instant::now(), None)
            .await
            .unwrap();
        assert!(
            comp_valid.usage_measured,
            "monotonic message_start -> message_delta output_tokens must remain measured"
        );
        assert_eq!(comp_valid.response.usage.prompt_tokens, 22);
        assert_eq!(comp_valid.response.usage.completion_tokens, 6);
    }
}
