//! Bounded OpenAI-compatible HTTP/HTTPS provider adapter (OpenAI, vLLM, Ollama, llama.cpp).

use std::collections::BTreeMap;
use std::fmt;
use std::time::{Duration, Instant};

use http::Uri;
use http::header::{ACCEPT, AUTHORIZATION, CONTENT_TYPE, HeaderValue};
use loup::{ChatRequest, ChatResponse, Role, RouteTarget, ValidatedName};
use serde::{Deserialize, Serialize};
use tokio::sync::mpsc;

use super::{
    CompletionOptions, DuplicateCheckedUsageMap, ModelProvider, ObservedUsage, ProviderCompletion,
    ProviderError, ProviderFuture, ResponseFormat, StreamDelta, ToolCall, ToolChoice,
    emit_completion_deltas, is_sse_response, read_bounded_sse_events,
    read_bounded_upstream_response,
};

/// Configuration for [`OpenAiCompatibleProvider`] targeting OpenAI-compatible HTTPS APIs,
/// vLLM, Ollama, llama.cpp, or local HTTP proxies.
#[derive(Clone)]
pub struct OpenAiCompatibleConfig {
    /// Validated provider registry name (e.g. `openai`, `vllm`, `ollama`, `openai-proxy`).
    pub name: ValidatedName,
    /// Full chat-completions endpoint URI (e.g. `https://api.openai.com/v1/chat/completions`
    /// or `http://127.0.0.1:11434/v1/chat/completions`).
    pub endpoint_uri: Uri,
    /// Optional bearer token (always redacted in `Debug` output).
    pub bearer_token: Option<String>,
    /// Hard per-request timeout.
    pub timeout: Duration,
    /// Hard upper bound on upstream response bytes.
    pub max_response_bytes: usize,
}

impl fmt::Debug for OpenAiCompatibleConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("OpenAiCompatibleConfig")
            .field("name", &self.name)
            .field("endpoint_uri", &self.endpoint_uri)
            .field(
                "bearer_token",
                &self.bearer_token.as_ref().map(|_| "<redacted>"),
            )
            .field("timeout", &self.timeout)
            .field("max_response_bytes", &self.max_response_bytes)
            .finish()
    }
}

/// Bounded HTTP/HTTPS provider adapter speaking the OpenAI `/v1/chat/completions` JSON wire format.
///
/// Uses `rustls` with WebPKI roots for `https://` endpoints and refuses HTTP redirects
/// (`redirect::Policy::none()`) to prevent bearer-token leakage or SSRF hops.
#[derive(Clone)]
pub struct OpenAiCompatibleProvider {
    config: OpenAiCompatibleConfig,
    client: reqwest::Client,
    reach: wolves::Reach,
}

impl OpenAiCompatibleProvider {
    /// Validates `config` (`http://` or `https://` URI with explicit authority) and builds the adapter.
    pub fn try_new(config: OpenAiCompatibleConfig) -> Result<Self, ProviderError> {
        if !matches!(config.endpoint_uri.scheme_str(), Some("http" | "https"))
            || config.endpoint_uri.authority().is_none()
        {
            return Err(ProviderError::Rejected {
                provider: config.name.as_str().to_owned(),
                detail:
                    "OpenAiCompatibleProvider requires an http:// or https:// URI with explicit host"
                        .into(),
            });
        }
        if config.timeout.is_zero() {
            return Err(ProviderError::Rejected {
                provider: config.name.as_str().to_owned(),
                detail: "OpenAiCompatibleProvider requires a non-zero timeout".into(),
            });
        }
        if config.max_response_bytes == 0 {
            return Err(ProviderError::Rejected {
                provider: config.name.as_str().to_owned(),
                detail: "OpenAiCompatibleProvider requires max_response_bytes > 0".into(),
            });
        }
        if let Some(token) = &config.bearer_token
            && HeaderValue::from_str(&format!("Bearer {token}")).is_err()
        {
            return Err(ProviderError::Rejected {
                provider: config.name.as_str().to_owned(),
                detail: "bearer token contains invalid HTTP header bytes".into(),
            });
        }
        let client = reqwest::Client::builder()
            .redirect(reqwest::redirect::Policy::none())
            .no_proxy()
            .build()
            .map_err(|err| ProviderError::Rejected {
                provider: config.name.as_str().to_owned(),
                detail: format!("failed to construct HTTP/TLS client: {err}"),
            })?;
        Ok(Self {
            config,
            client,
            reach: wolves::Reach::External,
        })
    }

    /// Declares whether this OpenAI-compatible endpoint is inside (`Reach::Local`, e.g. local
    /// Ollama/vLLM) or outside (`Reach::External`, the default) the trust boundary.
    pub const fn with_reach(mut self, reach: wolves::Reach) -> Self {
        self.reach = reach;
        self
    }
}

#[derive(Serialize)]
struct OpenAiMessage<'a> {
    role: &'static str,
    content: &'a str,
}

#[derive(Serialize)]
struct OpenAiToolFunction<'a> {
    name: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    description: Option<&'a str>,
    parameters: &'a serde_json::Value,
}

#[derive(Serialize)]
struct OpenAiToolSpec<'a> {
    #[serde(rename = "type")]
    kind: &'static str,
    function: OpenAiToolFunction<'a>,
}

#[derive(Serialize)]
struct OpenAiStreamOptions {
    include_usage: bool,
}

#[derive(Serialize)]
struct OpenAiRequest<'a> {
    model: &'a str,
    messages: Vec<OpenAiMessage<'a>>,
    max_tokens: u32,
    #[serde(skip_serializing_if = "Option::is_none")]
    temperature: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    top_p: Option<f64>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    stop: Vec<&'a str>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    tools: Vec<OpenAiToolSpec<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    tool_choice: Option<serde_json::Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    response_format: Option<serde_json::Value>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    stream: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    stream_options: Option<OpenAiStreamOptions>,
}

#[derive(Deserialize)]
struct OpenAiResponse {
    choices: Vec<OpenAiChoice>,
}

#[derive(Deserialize)]
struct LupumProvenanceProbe {
    #[serde(default)]
    usage_measured: Option<bool>,
}

#[derive(Deserialize)]
struct OpenAiSseUsageProbe {
    #[serde(default)]
    usage: Option<DuplicateCheckedUsageMap>,
    #[serde(default)]
    lupum: Option<LupumProvenanceProbe>,
}

#[derive(Deserialize)]
struct OpenAiChoice {
    message: OpenAiChoiceMessage,
    #[serde(default)]
    finish_reason: Option<String>,
}

#[derive(Deserialize)]
struct OpenAiChoiceMessage {
    #[serde(default)]
    content: Option<String>,
    #[serde(default)]
    tool_calls: Option<Vec<OpenAiWireToolCall>>,
}

#[derive(Deserialize)]
struct OpenAiWireToolCall {
    #[serde(default)]
    id: String,
    function: OpenAiWireToolFunction,
}

#[derive(Deserialize)]
struct OpenAiWireToolFunction {
    name: String,
    #[serde(default)]
    arguments: String,
}

impl ModelProvider for OpenAiCompatibleProvider {
    fn name(&self) -> &str {
        self.config.name.as_str()
    }

    fn reach(&self) -> wolves::Reach {
        self.reach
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
            let wire_messages: Vec<OpenAiMessage<'_>> = request
                .messages
                .iter()
                .map(|m| OpenAiMessage {
                    role: match m.role {
                        Role::System => "system",
                        Role::User => "user",
                        Role::Assistant => "assistant",
                        Role::Tool => "tool",
                    },
                    content: m.content.as_str(),
                })
                .collect();
            let tools: Vec<OpenAiToolSpec<'_>> = options
                .tools
                .iter()
                .map(|t| OpenAiToolSpec {
                    kind: "function",
                    function: OpenAiToolFunction {
                        name: t.name.as_str(),
                        description: t.description.as_deref(),
                        parameters: &t.parameters,
                    },
                })
                .collect();
            let tool_choice = options.tool_choice.as_ref().map(|tc| match tc {
                ToolChoice::Auto => serde_json::json!("auto"),
                ToolChoice::None => serde_json::json!("none"),
                ToolChoice::Required => serde_json::json!("required"),
                ToolChoice::Tool { name } => serde_json::json!({
                    "type": "function",
                    "function": { "name": name }
                }),
            });
            let response_format = options.response_format.as_ref().map(|rf| match rf {
                ResponseFormat::Text => serde_json::json!({ "type": "text" }),
                ResponseFormat::JsonObject => serde_json::json!({ "type": "json_object" }),
                ResponseFormat::JsonSchema {
                    name,
                    schema,
                    strict,
                } => serde_json::json!({
                    "type": "json_schema",
                    "json_schema": {
                        "name": name,
                        "schema": schema,
                        "strict": strict,
                    }
                }),
            });
            let payload = serde_json::to_vec(&OpenAiRequest {
                model: target.model.as_str(),
                messages: wire_messages,
                max_tokens: request.max_output_tokens,
                temperature: options.temperature,
                top_p: options.top_p,
                stop: options.stop.iter().map(String::as_str).collect(),
                tools,
                tool_choice,
                response_format,
                stream: false,
                stream_options: None,
            })
            .map_err(|err| ProviderError::Rejected {
                provider: provider_name.clone(),
                detail: format!("request serialization failed: {err}"),
            })?;

            let mut req_builder = self
                .client
                .post(self.config.endpoint_uri.to_string())
                .header(CONTENT_TYPE, "application/json")
                .body(payload);
            if let Some(token) = &self.config.bearer_token {
                req_builder = req_builder.header(AUTHORIZATION, format!("Bearer {token}"));
            }

            let deadline = tokio::time::Instant::now() + self.config.timeout;
            let http_resp = tokio::time::timeout_at(deadline, req_builder.send())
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

            parse_openai_json_completion(&bytes, target, request, &provider_name, start)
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
            let wire_messages: Vec<OpenAiMessage<'_>> = request
                .messages
                .iter()
                .map(|m| OpenAiMessage {
                    role: match m.role {
                        Role::System => "system",
                        Role::User => "user",
                        Role::Assistant => "assistant",
                        Role::Tool => "tool",
                    },
                    content: m.content.as_str(),
                })
                .collect();
            let tools: Vec<OpenAiToolSpec<'_>> = options
                .tools
                .iter()
                .map(|t| OpenAiToolSpec {
                    kind: "function",
                    function: OpenAiToolFunction {
                        name: t.name.as_str(),
                        description: t.description.as_deref(),
                        parameters: &t.parameters,
                    },
                })
                .collect();
            let tool_choice = options.tool_choice.as_ref().map(|tc| match tc {
                ToolChoice::Auto => serde_json::json!("auto"),
                ToolChoice::None => serde_json::json!("none"),
                ToolChoice::Required => serde_json::json!("required"),
                ToolChoice::Tool { name } => serde_json::json!({
                    "type": "function",
                    "function": { "name": name }
                }),
            });
            let response_format = options.response_format.as_ref().map(|rf| match rf {
                ResponseFormat::Text => serde_json::json!({ "type": "text" }),
                ResponseFormat::JsonObject => serde_json::json!({ "type": "json_object" }),
                ResponseFormat::JsonSchema {
                    name,
                    schema,
                    strict,
                } => serde_json::json!({
                    "type": "json_schema",
                    "json_schema": {
                        "name": name,
                        "schema": schema,
                        "strict": strict,
                    }
                }),
            });
            let payload = serde_json::to_vec(&OpenAiRequest {
                model: target.model.as_str(),
                messages: wire_messages,
                max_tokens: request.max_output_tokens,
                temperature: options.temperature,
                top_p: options.top_p,
                stop: options.stop.iter().map(String::as_str).collect(),
                tools,
                tool_choice,
                response_format,
                stream: true,
                stream_options: Some(OpenAiStreamOptions {
                    include_usage: true,
                }),
            })
            .map_err(|err| ProviderError::Rejected {
                provider: provider_name.clone(),
                detail: format!("request serialization failed: {err}"),
            })?;

            let mut req_builder = self
                .client
                .post(self.config.endpoint_uri.to_string())
                .header(CONTENT_TYPE, "application/json")
                .header(ACCEPT, "text/event-stream")
                .body(payload);
            if let Some(token) = &self.config.bearer_token {
                req_builder = req_builder.header(AUTHORIZATION, format!("Bearer {token}"));
            }

            let deadline = tokio::time::Instant::now() + self.config.timeout;
            let http_resp = tokio::time::timeout_at(deadline, req_builder.send())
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
                let comp =
                    parse_openai_json_completion(&bytes, target, request, &provider_name, start)?;
                emit_completion_deltas(&comp, &delta_tx, deadline, &provider_name).await?;
                return Ok(comp);
            }

            let mut acc = OpenAiStreamAccumulator::new(&provider_name);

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
struct OpenAiStreamAccumulator {
    provider_name: String,
    content: String,
    partial_tools: BTreeMap<usize, (String, String, String)>,
    finish_reason: Option<String>,
    saw_done: bool,
    usage: ObservedUsage,
    output_seq: u64,
    measured_output_seq: u64,
}

impl OpenAiStreamAccumulator {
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
            "openai"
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
        if self.saw_done {
            return Err(ProviderError::IndeterminateSpend {
                provider: provider.to_owned(),
                detail: "upstream SSE stream emitted unexpected event after [DONE] terminal marker"
                    .to_owned(),
            });
        }
        if !is_error_event && trimmed == "[DONE]" {
            self.saw_done = true;
            return Ok(());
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
                || self.finish_reason.is_some()
                || self.saw_done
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
        // Apply output deltas BEFORE observing usage on the same chunk so a chunk carrying both
        // final content and covering usage advances `measured_output_seq` to match `output_seq`,
        // while subsequent content deltas with missing/null usage leave `output_seq > measured_output_seq`.
        // Reject malformed non-null output-bearing fields fail-closed with `IndeterminateSpend`
        // while still accepting legitimate usage-only (`choices: []` / absent / null) and nullable chunks.
        if let Some(raw_choices) = val.get("choices")
            && !raw_choices.is_null()
        {
            let Some(arr) = raw_choices.as_array() else {
                return Err(ProviderError::IndeterminateSpend {
                    provider: self.provider_name.clone(),
                    detail: "OpenAI SSE chunk `choices` must be a JSON array".to_owned(),
                });
            };
            for item in arr {
                if !item.is_object() {
                    return Err(ProviderError::IndeterminateSpend {
                        provider: self.provider_name.clone(),
                        detail: "OpenAI SSE chunk `choices` element must be a JSON object"
                            .to_owned(),
                    });
                }
            }
            if let Some(choice) = arr.first() {
                if let Some(raw_fr) = choice.get("finish_reason")
                    && !raw_fr.is_null()
                {
                    let Some(fr) = raw_fr.as_str() else {
                        return Err(ProviderError::IndeterminateSpend {
                            provider: self.provider_name.clone(),
                            detail: "OpenAI SSE chunk `finish_reason` must be a string".to_owned(),
                        });
                    };
                    self.finish_reason = Some(fr.to_owned());
                }
                if let Some(raw_delta) = choice.get("delta")
                    && !raw_delta.is_null()
                {
                    let Some(delta) = raw_delta.as_object() else {
                        return Err(ProviderError::IndeterminateSpend {
                            provider: self.provider_name.clone(),
                            detail: "OpenAI SSE chunk `delta` must be a JSON object".to_owned(),
                        });
                    };
                    if let Some(raw_content) = delta.get("content")
                        && !raw_content.is_null()
                    {
                        let Some(text) = raw_content.as_str() else {
                            return Err(ProviderError::IndeterminateSpend {
                                provider: self.provider_name.clone(),
                                detail: "OpenAI SSE chunk `delta.content` must be a string"
                                    .to_owned(),
                            });
                        };
                        if !text.is_empty() {
                            self.content.push_str(text);
                            self.output_seq = self.output_seq.saturating_add(1);
                            if let Some(out) = out_deltas {
                                out.push(StreamDelta::Text(text.to_owned()));
                            }
                        }
                    }
                    if let Some(raw_tcs) = delta.get("tool_calls")
                        && !raw_tcs.is_null()
                    {
                        let Some(tcs) = raw_tcs.as_array() else {
                            return Err(ProviderError::IndeterminateSpend {
                                provider: self.provider_name.clone(),
                                detail: "OpenAI SSE chunk `delta.tool_calls` must be a JSON array"
                                    .to_owned(),
                            });
                        };
                        for tc in tcs {
                            let Some(tc_obj) = tc.as_object() else {
                                return Err(ProviderError::IndeterminateSpend {
                                    provider: self.provider_name.clone(),
                                    detail: "OpenAI SSE chunk `delta.tool_calls` entry must be a JSON object"
                                        .to_owned(),
                                });
                            };
                            let idx = match tc_obj.get("index") {
                                None | Some(serde_json::Value::Null) => 0usize,
                                Some(raw_idx) => {
                                    let Some(n) = raw_idx.as_u64() else {
                                        return Err(ProviderError::IndeterminateSpend {
                                            provider: self.provider_name.clone(),
                                            detail: "OpenAI SSE chunk tool_call `index` must be a non-negative integer"
                                                .to_owned(),
                                        });
                                    };
                                    usize::try_from(n).map_err(|_| {
                                        ProviderError::IndeterminateSpend {
                                            provider: self.provider_name.clone(),
                                            detail: "OpenAI SSE chunk tool_call `index` overflowed platform usize"
                                                .to_owned(),
                                        }
                                    })?
                                }
                            };
                            let entry = self.partial_tools.entry(idx).or_default();
                            let mut mutated = false;
                            if let Some(raw_id) = tc_obj.get("id")
                                && !raw_id.is_null()
                            {
                                let Some(id) = raw_id.as_str() else {
                                    return Err(ProviderError::IndeterminateSpend {
                                        provider: self.provider_name.clone(),
                                        detail: "OpenAI SSE chunk tool_call `id` must be a string"
                                            .to_owned(),
                                    });
                                };
                                if !id.is_empty() {
                                    entry.0 = id.to_owned();
                                    mutated = true;
                                }
                            }
                            if let Some(raw_func) = tc_obj.get("function")
                                && !raw_func.is_null()
                            {
                                let Some(func) = raw_func.as_object() else {
                                    return Err(ProviderError::IndeterminateSpend {
                                        provider: self.provider_name.clone(),
                                        detail: "OpenAI SSE chunk tool_call `function` must be a JSON object"
                                            .to_owned(),
                                    });
                                };
                                if let Some(raw_name) = func.get("name")
                                    && !raw_name.is_null()
                                {
                                    let Some(name) = raw_name.as_str() else {
                                        return Err(ProviderError::IndeterminateSpend {
                                            provider: self.provider_name.clone(),
                                            detail: "OpenAI SSE chunk tool_call `function.name` must be a string"
                                                .to_owned(),
                                        });
                                    };
                                    if !name.is_empty() {
                                        entry.1.push_str(name);
                                        mutated = true;
                                    }
                                }
                                if let Some(raw_args) = func.get("arguments")
                                    && !raw_args.is_null()
                                {
                                    let Some(args) = raw_args.as_str() else {
                                        return Err(ProviderError::IndeterminateSpend {
                                            provider: self.provider_name.clone(),
                                            detail: "OpenAI SSE chunk tool_call `function.arguments` must be a string"
                                                .to_owned(),
                                        });
                                    };
                                    if !args.is_empty() {
                                        entry.2.push_str(args);
                                        mutated = true;
                                    }
                                }
                            }
                            if mutated {
                                self.output_seq = self.output_seq.saturating_add(1);
                            }
                        }
                    }
                }
            }
        }
        match serde_json::from_str::<OpenAiSseUsageProbe>(trimmed) {
            Ok(probe) => {
                // Observe valid reported counters independently of `lupum.usage_measured` so
                // chained unmeasured estimates (including counts above local bounds) are preserved
                // rather than overwritten by smaller local heuristics, then invalidate certainty.
                if let Some(u_map) = &probe.usage
                    && self.usage.observe_openai_usage_map(u_map)
                {
                    self.measured_output_seq = self.output_seq;
                }
                if probe.lupum.and_then(|l| l.usage_measured) == Some(false) {
                    self.usage.invalidate();
                }
            }
            Err(_) => {
                self.usage.invalidate();
            }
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
        for (idx, (id, name, raw_arguments)) in self.partial_tools {
            let resolved_id = if id.is_empty() {
                format!("call_openai_{idx}")
            } else {
                id
            };
            let arguments = serde_json::from_str::<serde_json::Value>(&raw_arguments)
                .unwrap_or_else(|_| serde_json::Value::String(raw_arguments.clone()));
            let call = ToolCall {
                id: resolved_id,
                name,
                arguments,
                raw_arguments,
            };
            tool_calls.push(call);
        }
        if self.content.is_empty() && tool_calls.is_empty() {
            return Err(ProviderError::IndeterminateSpend {
                provider: provider_name.to_owned(),
                detail: "OpenAI SSE stream ended without content or tool_calls".to_owned(),
            });
        }
        if !self.saw_done && self.finish_reason.is_none() {
            return Err(ProviderError::IndeterminateSpend {
                provider: provider_name.to_owned(),
                detail: "OpenAI SSE stream closed before finish_reason or [DONE]".to_owned(),
            });
        }
        let final_finish = self.finish_reason.unwrap_or_else(|| {
            if tool_calls.is_empty() {
                "stop".to_owned()
            } else {
                "tool_calls".to_owned()
            }
        });
        if self.output_seq > self.measured_output_seq {
            self.usage.invalidate();
        }
        let (final_usage, usage_measured) = self.usage.resolve(request, &self.content);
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
                            detail: "streaming consumer closed before final OpenAI tool call deltas were delivered"
                                .to_owned(),
                            usage: final_usage,
                            usage_measured,
                        });
                    }
                    Err(_) => {
                        return Err(ProviderError::StreamDeliveryFailed {
                            provider: provider_name.to_owned(),
                            detail: "timed out delivering final OpenAI tool call deltas to streaming consumer"
                                .to_owned(),
                            usage: final_usage,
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
                usage: final_usage,
                latency_us,
            },
            tool_calls,
            finish_reason: final_finish,
            usage_measured,
        })
    }
}

fn parse_openai_json_completion(
    bytes: &[u8],
    target: &RouteTarget,
    request: &ChatRequest,
    provider_name: &str,
    start: Instant,
) -> Result<ProviderCompletion, ProviderError> {
    let usage_certainty_valid =
        super::validate_success_json_completion_envelope(bytes, provider_name)?;
    let parsed: OpenAiResponse =
        serde_json::from_slice(bytes).map_err(|err| ProviderError::IndeterminateSpend {
            provider: provider_name.to_owned(),
            detail: super::format_json_parse_error("OpenAI", &err),
        })?;
    let choice =
        parsed
            .choices
            .into_iter()
            .next()
            .ok_or_else(|| ProviderError::IndeterminateSpend {
                provider: provider_name.to_owned(),
                detail: "upstream returned empty choices".to_owned(),
            })?;
    let tool_calls: Vec<ToolCall> = choice
        .message
        .tool_calls
        .unwrap_or_default()
        .into_iter()
        .enumerate()
        .map(|(idx, tc)| {
            let id = if tc.id.is_empty() {
                format!("call_openai_{idx}")
            } else {
                tc.id
            };
            let arguments = serde_json::from_str::<serde_json::Value>(&tc.function.arguments)
                .unwrap_or_else(|_| serde_json::Value::String(tc.function.arguments.clone()));
            ToolCall {
                id,
                name: tc.function.name,
                arguments,
                raw_arguments: tc.function.arguments,
            }
        })
        .collect();
    let content = match choice.message.content {
        Some(text) => text,
        None if !tool_calls.is_empty() => String::new(),
        None => {
            return Err(ProviderError::IndeterminateSpend {
                provider: provider_name.to_owned(),
                detail: "upstream returned choice with neither content nor tool_calls".to_owned(),
            });
        }
    };
    let finish_reason = choice.finish_reason.unwrap_or_else(|| {
        if tool_calls.is_empty() {
            "stop".to_owned()
        } else {
            "tool_calls".to_owned()
        }
    });
    let mut observed = ObservedUsage::default();
    if !usage_certainty_valid {
        observed.invalidate();
    }
    match serde_json::from_slice::<OpenAiSseUsageProbe>(bytes) {
        Ok(probe) => {
            if let Some(u_map) = &probe.usage {
                observed.observe_openai_usage_map(u_map);
            }
            if probe.lupum.and_then(|l| l.usage_measured) == Some(false) {
                observed.invalidate();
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
            route_id: ValidatedName::new("openai-test").unwrap(),
            provider: ValidatedName::new("openai").unwrap(),
            model: ValidatedName::new("gpt-4o-mini").unwrap(),
            max_context_tokens: 8192,
            cost_in_micro_usd_per_1k: 1_000,
            cost_out_micro_usd_per_1k: 2_000,
            weight: 10,
            enabled: true,
        };
        let request = ChatRequest {
            session: SessionId(1),
            request_id: RequestId(1),
            route_hint: None,
            messages: vec![ModelMessage::new(Role::User, "check usage")],
            max_output_tokens: 64,
            max_cost_micro_usd: None,
            routing_seed: 1,
            task_group: None,
            prompt_tokens_upper_bound: Some(40),
        };
        (target, request)
    }

    #[test]
    fn json_usage_requires_both_prompt_and_completion_counters() {
        let (target, request) = sample_target_and_request();

        let empty_usage = br#"{"choices":[{"message":{"content":null,"tool_calls":[{"id":"call_1","function":{"name":"run_sql","arguments":"{\"q\":\"ok\"}"}}]},"finish_reason":"tool_calls"}],"usage":{}}"#;
        let comp =
            parse_openai_json_completion(empty_usage, &target, &request, "openai", Instant::now())
                .unwrap();
        assert!(!comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 40);

        let partial_usage =
            br#"{"choices":[{"message":{"content":"ok"}}],"usage":{"prompt_tokens":19}}"#;
        let comp = parse_openai_json_completion(
            partial_usage,
            &target,
            &request,
            "openai",
            Instant::now(),
        )
        .unwrap();
        assert!(!comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 19);

        let complete_usage = br#"{"choices":[{"message":{"content":"ok"}}],"usage":{"prompt_tokens":19,"completion_tokens":7}}"#;
        let comp = parse_openai_json_completion(
            complete_usage,
            &target,
            &request,
            "openai",
            Instant::now(),
        )
        .unwrap();
        assert!(comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 19);
        assert_eq!(comp.response.usage.completion_tokens, 7);
    }

    #[tokio::test]
    async fn sse_usage_requires_both_counters_and_rejects_partial_or_malformed() {
        let (target, request) = sample_target_and_request();

        let mut partial = OpenAiStreamAccumulator::default();
        partial
            .apply_event(
                r#"{"choices":[{"delta":{"content":"hi"},"finish_reason":"stop"}],"usage":{"prompt_tokens":11}}"#,
                None,
            )
            .unwrap();
        let comp = partial
            .finish(&target, &request, "openai", Instant::now(), None)
            .await
            .unwrap();
        assert!(!comp.usage_measured);

        let mut malformed = OpenAiStreamAccumulator::default();
        malformed.apply_event(
            r#"{"choices":[{"delta":{"content":"hi"},"finish_reason":"stop"}],"usage":{"prompt_tokens":11,"completion_tokens":-5}}"#,
            None,
        ).unwrap();
        let comp = malformed
            .finish(&target, &request, "openai", Instant::now(), None)
            .await
            .unwrap();
        assert!(!comp.usage_measured);

        let mut complete = OpenAiStreamAccumulator::default();
        complete.apply_event(
            r#"{"choices":[{"delta":{"content":"hi"},"finish_reason":"stop"}],"usage":{"prompt_tokens":11,"completion_tokens":4}}"#,
            None,
        ).unwrap();
        let comp = complete
            .finish(&target, &request, "openai", Instant::now(), None)
            .await
            .unwrap();
        assert!(comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 11);
        assert_eq!(comp.response.usage.completion_tokens, 4);

        // Valid intermediate usage followed by non-object usage container -> unsettled!
        let mut bad_container = OpenAiStreamAccumulator::default();
        bad_container.apply_event(
            r#"{"choices":[{"delta":{"content":"hi"}}],"usage":{"prompt_tokens":11,"completion_tokens":4}}"#,
            None,
        ).unwrap();
        bad_container.apply_event(
            r#"{"choices":[{"delta":{"content":" more"},"finish_reason":"stop"}],"usage":"corrupt"}"#,
            None,
        ).unwrap();
        let comp = bad_container
            .finish(&target, &request, "openai", Instant::now(), None)
            .await
            .unwrap();
        assert!(!comp.usage_measured);

        // JSON with inconsistent total_tokens (10 + 5 != 999) -> unsettled.
        let bad_total_json = br#"{"choices":[{"message":{"content":"hi"},"finish_reason":"stop"}],"usage":{"prompt_tokens":10,"completion_tokens":5,"total_tokens":999}}"#;
        let comp = parse_openai_json_completion(
            bad_total_json,
            &target,
            &request,
            "openai",
            Instant::now(),
        )
        .unwrap();
        assert!(!comp.usage_measured);

        // SSE with inconsistent total_tokens -> unsettled.
        let mut bad_total_sse = OpenAiStreamAccumulator::default();
        bad_total_sse.apply_event(
            r#"{"choices":[{"delta":{"content":"hi"},"finish_reason":"stop"}],"usage":{"prompt_tokens":10,"completion_tokens":5,"total_tokens":999}}"#,
            None,
        ).unwrap();
        let comp = bad_total_sse
            .finish(&target, &request, "openai", Instant::now(), None)
            .await
            .unwrap();
        assert!(!comp.usage_measured);

        // SSE with malformed total_tokens -> unsettled.
        let mut malformed_total_sse = OpenAiStreamAccumulator::default();
        malformed_total_sse.apply_event(
            r#"{"choices":[{"delta":{"content":"hi"},"finish_reason":"stop"}],"usage":{"prompt_tokens":10,"completion_tokens":5,"total_tokens":"bad"}}"#,
            None,
        ).unwrap();
        let comp = malformed_total_sse
            .finish(&target, &request, "openai", Instant::now(), None)
            .await
            .unwrap();
        assert!(!comp.usage_measured);

        // SSE with valid intermediate usage followed by malformed JSON data frame fails closed as
        // `IndeterminateSpend` so truncated content or discarded upstream errors never succeed.
        let mut truncated_frame = OpenAiStreamAccumulator::default();
        truncated_frame.apply_event(
            r#"{"choices":[{"delta":{"content":"hi"}}],"usage":{"prompt_tokens":10,"completion_tokens":5,"total_tokens":15}}"#,
            None,
        ).unwrap();
        let malformed_err = truncated_frame
            .apply_event(r#"{"choices":[{"delta":{"content":"cut""#, None)
            .unwrap_err();
        assert!(matches!(
            malformed_err,
            ProviderError::IndeterminateSpend { .. }
        ));

        // Duplicate output/tool keys on a non-error SSE event followed by valid usage must
        // invalidate usage certainty (`usage_measured == false`).
        let mut dup_output_sse = OpenAiStreamAccumulator::default();
        dup_output_sse
            .apply_event(
                r#"{"choices":[{"delta":{"content":"first"}}],"choices":[{"delta":{"content":"second"},"finish_reason":"stop"}],"usage":{"prompt_tokens":10,"completion_tokens":5,"total_tokens":15}}"#,
                None,
            )
            .unwrap();
        dup_output_sse.apply_event("[DONE]", None).unwrap();
        let dup_comp = dup_output_sse
            .finish(&target, &request, "openai", Instant::now(), None)
            .await
            .unwrap();
        assert!(
            !dup_comp.usage_measured,
            "duplicate choices key in SSE frame must invalidate usage_measured"
        );

        // Clean EOF at an event boundary right after a measured intermediate chunk with NEITHER
        // `finish_reason` NOR `[DONE]` MUST fail with `IndeterminateSpend` instead of synthesizing
        // `stop` with `usage_measured == true`.
        let mut premature_eof = OpenAiStreamAccumulator::new("openai");
        premature_eof
            .apply_event(
                r#"{"choices":[{"delta":{"content":"partial"}}],"usage":{"prompt_tokens":10,"completion_tokens":5,"total_tokens":15}}"#,
                None,
            )
            .unwrap();
        let premature_err = premature_eof
            .finish(&target, &request, "openai", Instant::now(), None)
            .await
            .unwrap_err();
        assert!(
            matches!(premature_err, ProviderError::IndeterminateSpend { .. }),
            "clean EOF without finish_reason or [DONE] must fail as IndeterminateSpend: {premature_err:?}"
        );

        // SSE with measured chunk followed by extra text chunk with missing usage -> unsettled!
        let mut uncovered_missing = OpenAiStreamAccumulator::default();
        uncovered_missing.apply_event(
            r#"{"choices":[{"delta":{"content":"part1"}}],"usage":{"prompt_tokens":10,"completion_tokens":3,"total_tokens":13}}"#,
            None,
        ).unwrap();
        uncovered_missing
            .apply_event(
                r#"{"choices":[{"delta":{"content":" part2"},"finish_reason":"stop"}]}"#,
                None,
            )
            .unwrap();
        let comp = uncovered_missing
            .finish(&target, &request, "openai", Instant::now(), None)
            .await
            .unwrap();
        assert_eq!(comp.response.content, "part1 part2");
        assert!(!comp.usage_measured);

        // SSE with measured chunk followed by extra text chunk with `usage: null` -> unsettled!
        let mut uncovered_null = OpenAiStreamAccumulator::default();
        uncovered_null.apply_event(
            r#"{"choices":[{"delta":{"content":"part1"}}],"usage":{"prompt_tokens":10,"completion_tokens":3,"total_tokens":13}}"#,
            None,
        ).unwrap();
        uncovered_null.apply_event(
            r#"{"choices":[{"delta":{"content":" part2"},"finish_reason":"stop"}],"usage":null}"#,
            None,
        ).unwrap();
        let comp = uncovered_null
            .finish(&target, &request, "openai", Instant::now(), None)
            .await
            .unwrap();
        assert_eq!(comp.response.content, "part1 part2");
        assert!(!comp.usage_measured);

        // SSE with content chunks followed by a final usage-only chunk -> measured!
        let mut usage_only_final = OpenAiStreamAccumulator::default();
        usage_only_final
            .apply_event(r#"{"choices":[{"delta":{"content":"part1"}}]}"#, None)
            .unwrap();
        usage_only_final.apply_event(
            r#"{"choices":[{"delta":{"content":" part2"},"finish_reason":"stop"}],"usage":null}"#,
            None,
        ).unwrap();
        usage_only_final.apply_event(
            r#"{"choices":[],"usage":{"prompt_tokens":10,"completion_tokens":6,"total_tokens":16}}"#,
            None,
        ).unwrap();
        let comp = usage_only_final
            .finish(&target, &request, "openai", Instant::now(), None)
            .await
            .unwrap();
        assert_eq!(comp.response.content, "part1 part2");
        assert!(comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 10);
        assert_eq!(comp.response.usage.completion_tokens, 6);

        // Valid intermediate measured chunk followed by conflicting duplicate top-level `usage`
        // keys with no additional output MUST invalidate usage certainty.
        let mut sse_dup_container = OpenAiStreamAccumulator::default();
        sse_dup_container.apply_event(
            r#"{"choices":[{"delta":{"content":"hello"},"finish_reason":"stop"}],"usage":{"prompt_tokens":10,"completion_tokens":4,"total_tokens":14}}"#,
            None,
        ).unwrap();
        sse_dup_container.apply_event(
            r#"{"usage":{"prompt_tokens":10,"completion_tokens":4,"total_tokens":14},"usage":{"prompt_tokens":999,"completion_tokens":999,"total_tokens":1998}}"#,
            None,
        ).unwrap();
        let comp = sse_dup_container
            .finish(&target, &request, "openai", Instant::now(), None)
            .await
            .unwrap();
        assert_eq!(comp.response.content, "hello");
        assert!(!comp.usage_measured);

        // Decreasing cumulative counters followed by an internally consistent final usage frame
        // MUST permanently invalidate measurement and preserve conservative observed counts.
        let mut sse_regressed = OpenAiStreamAccumulator::default();
        sse_regressed.apply_event(
            r#"{"choices":[{"delta":{"content":"hi"}}],"usage":{"prompt_tokens":10,"completion_tokens":50,"total_tokens":60}}"#,
            None,
        ).unwrap();
        sse_regressed.apply_event(
            r#"{"choices":[{"delta":{},"finish_reason":"stop"}],"usage":{"prompt_tokens":10,"completion_tokens":1,"total_tokens":11}}"#,
            None,
        ).unwrap();
        let comp = sse_regressed
            .finish(&target, &request, "openai", Instant::now(), None)
            .await
            .unwrap();
        assert_eq!(comp.response.content, "hi");
        assert!(!comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 10);
        assert_eq!(comp.response.usage.completion_tokens, 50);
    }

    #[test]
    fn json_malformed_optional_usage_preserves_content_as_unmeasured() {
        let (target, request) = sample_target_and_request();
        for bad_usage in [
            r#"{"prompt_tokens":10,"completion_tokens":5,"total_tokens":"bad"}"#,
            r#"{"prompt_tokens":10,"completion_tokens":5,"total_tokens":-1}"#,
            r#""not-an-object""#,
        ] {
            let payload = format!(
                r#"{{"choices":[{{"message":{{"content":"preserved-reply"}},"finish_reason":"stop"}}],"usage":{bad_usage}}}"#
            );
            let comp = parse_openai_json_completion(
                payload.as_bytes(),
                &target,
                &request,
                "openai",
                Instant::now(),
            )
            .expect("malformed billing metadata must preserve usable completion content");
            assert_eq!(comp.response.content, "preserved-reply");
            assert!(!comp.usage_measured);
        }

        // Duplicate required counter keys in JSON must preserve content and stay unmeasured!
        let dup_json = br#"{"choices":[{"message":{"content":"dup-reply"},"finish_reason":"stop"}],"usage":{"prompt_tokens":1000,"prompt_tokens":1,"completion_tokens":2,"total_tokens":3}}"#;
        let comp =
            parse_openai_json_completion(dup_json, &target, &request, "openai", Instant::now())
                .expect("duplicate usage keys must preserve completion content");
        assert_eq!(comp.response.content, "dup-reply");
        assert!(!comp.usage_measured);

        // Duplicate top-level `usage` containers in JSON MUST preserve usable completion content
        // with `usage_measured == false` rather than returning ProviderError::Transient.
        let dup_top_usage = br#"{"choices":[{"message":{"content":"dup-container-reply"},"finish_reason":"stop"}],"usage":{"prompt_tokens":10,"completion_tokens":5,"total_tokens":15},"usage":{"prompt_tokens":1,"completion_tokens":1,"total_tokens":2}}"#;
        let comp = parse_openai_json_completion(
            dup_top_usage,
            &target,
            &request,
            "openai",
            Instant::now(),
        )
        .expect("duplicate top-level usage container must preserve usable completion");
        assert_eq!(comp.response.content, "dup-container-reply");
        assert!(!comp.usage_measured);
    }

    #[test]
    fn json_parse_error_redacts_upstream_values_and_stays_bounded() {
        let (target, request) = sample_target_and_request();
        let secret = format!("sk-live-SUPERSECRET-{}", "X".repeat(1024));
        let bad_payload = format!(r#"{{"choices":"{secret}"}}"#);
        let err = parse_openai_json_completion(
            bad_payload.as_bytes(),
            &target,
            &request,
            "openai",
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

    #[tokio::test]
    async fn sse_error_envelopes_fail_cleanly_before_and_after_deltas_and_honor_unmeasured_lupum_meta()
     {
        let (target, request) = sample_target_and_request();

        // 1. Error after emitted text delta MUST NOT synthesize a successful `stop` completion;
        //    it must fail with `ProviderError::IndeterminateSpend` (non-retryable).
        let mut after_delta = OpenAiStreamAccumulator::new("openai");
        after_delta
            .apply_event(
                r#"{"choices":[{"delta":{"content":"partial text"}}]}"#,
                None,
            )
            .unwrap();
        let err = after_delta
            .apply_event(
                r#"{"error":{"code":"billed_dispatch_failed","message":"storage append failed with sk-proj-secret0123456789abcdef012345","retryable":false,"billed":{"session_id":7,"request_id":1,"billed_tokens":15,"billed_cost_micro_usd":10}}}"#,
                None,
            )
            .unwrap_err();
        assert!(
            matches!(err, ProviderError::IndeterminateSpend { .. }),
            "post-delta SSE billing error must classify as IndeterminateSpend: {err:?}"
        );
        assert!(!err.is_retryable());
        let detail = err.to_string();
        assert!(!detail.contains("sk-proj-secret0123456789abcdef012345"));
        assert!(detail.contains("billed_dispatch_failed"));

        // 2. Non-retryable error BEFORE any delta (e.g. ingress Wolfgang security block) fails
        //    as `ProviderError::Rejected` rather than a retryable empty-stream error.
        let mut before_delta = OpenAiStreamAccumulator::new("openai");
        let pre_err = before_delta
            .apply_event(
                r#"{"error":{"code":"security_policy_blocked","message":"blocked at ingress","retryable":false}}"#,
                None,
            )
            .unwrap_err();
        assert!(
            matches!(pre_err, ProviderError::Rejected { .. }),
            "pre-delta non-retryable SSE error must classify as Rejected: {pre_err:?}"
        );
        assert!(!pre_err.is_retryable());

        // 3. Pre-delta post-dispatch security block carrying a `billed` receipt classifies as
        //    `ProviderError::IndeterminateSpend` (non-retryable).
        let mut pre_billed = OpenAiStreamAccumulator::new("openai");
        let pre_billed_err = pre_billed
            .apply_event(
                r#"{"error":{"code":"security_policy_blocked","message":"blocked tool args","retryable":false,"billed":{"session_id":8,"request_id":1,"billed_tokens":20,"billed_cost_micro_usd":12}}}"#,
                None,
            )
            .unwrap_err();
        assert!(matches!(
            pre_billed_err,
            ProviderError::IndeterminateSpend { .. }
        ));

        // 4. Explicit `lupum.usage_measured: false` marks usage unmeasured while PRESERVING valid
        //    reported usage counters (including counts above local prompt/completion bounds) in
        //    both JSON and SSE.
        let json_unmeasured = br#"{"choices":[{"message":{"content":"chained-json"},"finish_reason":"stop"}],"usage":{"prompt_tokens":5000,"completion_tokens":1200,"total_tokens":6200},"lupum":{"usage_measured":false}}"#;
        let json_comp = parse_openai_json_completion(
            json_unmeasured,
            &target,
            &request,
            "openai",
            Instant::now(),
        )
        .unwrap();
        assert_eq!(json_comp.response.content, "chained-json");
        assert!(!json_comp.usage_measured);
        assert_eq!(json_comp.response.usage.prompt_tokens, 5000);
        assert_eq!(json_comp.response.usage.completion_tokens, 1200);

        let mut sse_unmeasured = OpenAiStreamAccumulator::new("openai");
        sse_unmeasured
            .apply_event(r#"{"choices":[{"delta":{"content":"chained-sse"}}]}"#, None)
            .unwrap();
        sse_unmeasured
            .apply_event(
                r#"{"choices":[{"delta":{},"finish_reason":"stop"}],"usage":{"prompt_tokens":5000,"completion_tokens":1200,"total_tokens":6200},"lupum":{"usage_measured":false}}"#,
                None,
            )
            .unwrap();
        let sse_comp = sse_unmeasured
            .finish(&target, &request, "openai", Instant::now(), None)
            .await
            .unwrap();
        assert_eq!(sse_comp.response.content, "chained-sse");
        assert!(!sse_comp.usage_measured);
        assert_eq!(sse_comp.response.usage.prompt_tokens, 5000);
        assert_eq!(sse_comp.response.usage.completion_tokens, 1200);

        // 5. Explicit `event: error` with `data: [DONE]` after partial output takes precedence
        //    over the completion sentinel and fails closed as IndeterminateSpend.
        let mut err_done = OpenAiStreamAccumulator::new("openai");
        err_done
            .apply_named_event(
                "",
                r#"{"choices":[{"delta":{"content":"partial-before-err-done"}}]}"#,
                None,
            )
            .unwrap();
        let err_done_res = err_done
            .apply_named_event("error", "[DONE]", None)
            .unwrap_err();
        assert!(
            matches!(err_done_res, ProviderError::IndeterminateSpend { .. }),
            "event: error with data: [DONE] must fail closed as IndeterminateSpend: {err_done_res:?}"
        );
    }
}
