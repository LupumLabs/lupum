//! Bounded Google Gemini `generateContent` / `streamGenerateContent` HTTP/HTTPS adapter.

use std::fmt;
use std::time::{Duration, Instant};

use http::header::{ACCEPT, CONTENT_TYPE, HeaderValue};
use http::{StatusCode, Uri};
use loup::{ChatRequest, ChatResponse, Role, RouteTarget, TokenUsage, ValidatedName};
use serde::{Deserialize, Serialize};
use tokio::sync::mpsc;

use super::{
    CompletionOptions, DuplicateCheckedUsageMap, ModelProvider, ProviderCompletion, ProviderError,
    ProviderFuture, ResponseFormat, StreamDelta, ToolCall, ToolChoice, build_no_redirect_client,
    emit_completion_deltas, fallback_token_usage, is_sse_response, read_bounded_sse_events,
    read_bounded_upstream_response, validate_common_bounds, validate_http_or_https_uri,
};

/// Configuration for [`GeminiProvider`] targeting the Gemini `generateContent` API
/// (`https://generativelanguage.googleapis.com/v1beta`) or a compatible local proxy.
#[derive(Clone)]
pub struct GeminiConfig {
    /// Validated provider registry name (e.g. `gemini`).
    pub name: ValidatedName,
    /// Base API URI (`http://` or `https://`), without trailing `/models/...`.
    pub base_uri: Uri,
    /// Gemini API key sent strictly in `x-goog-api-key` header (redacted in `Debug` output).
    pub api_key: String,
    /// Hard per-request timeout.
    pub timeout: Duration,
    /// Hard upper bound on upstream response bytes.
    pub max_response_bytes: usize,
}

impl fmt::Debug for GeminiConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GeminiConfig")
            .field("name", &self.name)
            .field("base_uri", &self.base_uri)
            .field("api_key", &"<redacted>")
            .field("timeout", &self.timeout)
            .field("max_response_bytes", &self.max_response_bytes)
            .finish()
    }
}

/// Bounded HTTP/HTTPS provider adapter speaking the Gemini `models/{model}:generateContent` API.
#[derive(Clone)]
pub struct GeminiProvider {
    config: GeminiConfig,
    client: reqwest::Client,
}

impl GeminiProvider {
    /// Validates `config` and constructs a no-redirect rustls-backed Gemini adapter.
    pub fn try_new(config: GeminiConfig) -> Result<Self, ProviderError> {
        validate_http_or_https_uri(&config.base_uri, config.name.as_str())?;
        validate_common_bounds(
            config.name.as_str(),
            config.timeout,
            config.max_response_bytes,
        )?;
        if config.api_key.trim().is_empty() || HeaderValue::from_str(&config.api_key).is_err() {
            return Err(ProviderError::Rejected {
                provider: config.name.as_str().to_owned(),
                detail: "Gemini api_key must be non-empty valid HTTP header bytes".into(),
            });
        }
        let client = build_no_redirect_client(config.name.as_str())?;
        Ok(Self { config, client })
    }
}

/// Validates that a Gemini model identifier is a single safe URL path segment (no `/`, `:`, or
/// `..` traversal) before interpolating into `{base}/models/{model}:generateContent`.
fn validate_gemini_model_segment(provider: &str, model: &str) -> Result<(), ProviderError> {
    let valid = !model.is_empty()
        && model != "."
        && model != ".."
        && !model.contains("..")
        && !model.contains('/')
        && model
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'));
    if !valid {
        return Err(ProviderError::Rejected {
            provider: provider.to_owned(),
            detail:
                "Gemini model identifier must be a single path segment without '/', ':', or '..'"
                    .into(),
        });
    }
    Ok(())
}

#[derive(Serialize)]
struct GeminiPart<'a> {
    text: &'a str,
}

#[derive(Serialize)]
struct GeminiContent<'a> {
    #[serde(skip_serializing_if = "Option::is_none")]
    role: Option<&'static str>,
    parts: Vec<GeminiPart<'a>>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct GeminiGenerationConfig<'a> {
    max_output_tokens: u32,
    #[serde(skip_serializing_if = "Option::is_none")]
    temperature: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    top_p: Option<f64>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    stop_sequences: Vec<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    response_mime_type: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    response_schema: Option<&'a serde_json::Value>,
}

#[derive(Serialize)]
struct GeminiFunctionDeclaration<'a> {
    name: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    description: Option<&'a str>,
    parameters: &'a serde_json::Value,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct GeminiToolBundle<'a> {
    function_declarations: Vec<GeminiFunctionDeclaration<'a>>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct GeminiRequest<'a> {
    #[serde(skip_serializing_if = "Option::is_none")]
    system_instruction: Option<GeminiContent<'a>>,
    contents: Vec<GeminiContent<'a>>,
    generation_config: GeminiGenerationConfig<'a>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    tools: Vec<GeminiToolBundle<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    tool_config: Option<serde_json::Value>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct GeminiResponse {
    #[serde(default)]
    candidates: Vec<GeminiCandidate>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct GeminiSseUsageProbe {
    #[serde(default)]
    usage_metadata: Option<DuplicateCheckedUsageMap>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct GeminiCandidate {
    #[serde(default)]
    content: Option<GeminiCandidateContent>,
    #[serde(default)]
    finish_reason: Option<String>,
}

#[derive(Deserialize)]
struct GeminiCandidateContent {
    #[serde(default)]
    parts: Vec<GeminiResponsePart>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct GeminiFunctionCall {
    name: String,
    #[serde(default)]
    args: Option<serde_json::Value>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct GeminiResponsePart {
    #[serde(default)]
    text: Option<String>,
    #[serde(default)]
    function_call: Option<GeminiFunctionCall>,
}

/// Accumulates and validates Gemini `usageMetadata` across JSON and SSE responses,
/// incorporating billable thinking and tool-use prompt tokens with checked arithmetic
/// and failing closed (`usage_measured = false`) whenever `totalTokenCount` disagrees
/// with the accounted token sum or any counter overflows / is malformed.
#[derive(Default)]
struct GeminiUsageAccumulator {
    prompt_tokens: Option<u64>,
    tool_use_prompt_tokens: Option<u64>,
    candidates_tokens: Option<u64>,
    thoughts_tokens: Option<u64>,
    cached_tokens: u64,
    total_tokens: Option<u64>,
    invalid_counter: bool,
    saw_billing_evidence: bool,
}

impl GeminiUsageAccumulator {
    fn invalidate(&mut self) {
        self.invalid_counter = true;
    }

    fn note_billing_evidence(&mut self) {
        self.saw_billing_evidence = true;
    }

    fn observe_usage_map(&mut self, map: &DuplicateCheckedUsageMap) -> bool {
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
        let prompt = read_opt_u64("promptTokenCount");
        let tool_use_prompt = read_opt_u64("toolUsePromptTokenCount");
        let observed_candidates = read_opt_u64("candidatesTokenCount");
        let thoughts = read_opt_u64("thoughtsTokenCount");
        let cached = read_opt_u64("cachedContentTokenCount");
        let total = read_opt_u64("totalTokenCount");

        if let Some(p) = prompt {
            if let Some(prev) = self.prompt_tokens
                && p < prev
            {
                self.invalidate();
            }
            self.prompt_tokens = Some(self.prompt_tokens.map_or(p, |prev| prev.max(p)));
        }
        if let Some(tp) = tool_use_prompt {
            if let Some(prev) = self.tool_use_prompt_tokens
                && tp < prev
            {
                self.invalidate();
            }
            self.tool_use_prompt_tokens =
                Some(self.tool_use_prompt_tokens.map_or(tp, |prev| prev.max(tp)));
        }
        if let Some(c) = observed_candidates {
            if let Some(prev) = self.candidates_tokens
                && c < prev
            {
                self.invalidate();
            }
            self.candidates_tokens = Some(self.candidates_tokens.map_or(c, |prev| prev.max(c)));
        }
        if let Some(th) = thoughts {
            if let Some(prev) = self.thoughts_tokens
                && th < prev
            {
                self.invalidate();
            }
            self.thoughts_tokens = Some(self.thoughts_tokens.map_or(th, |prev| prev.max(th)));
        }
        if let Some(cc) = cached {
            if cc < self.cached_tokens {
                self.invalidate();
            }
            self.cached_tokens = self.cached_tokens.max(cc);
        }
        if let Some(tot) = total {
            if let Some(prev) = self.total_tokens
                && tot < prev
            {
                self.invalidate();
            }
            self.total_tokens = Some(self.total_tokens.map_or(tot, |prev| prev.max(tot)));
        }
        observed_candidates.is_some()
    }

    fn has_billing_evidence(&self) -> bool {
        self.prompt_tokens.is_some_and(|n| n > 0)
            || self.tool_use_prompt_tokens.is_some_and(|n| n > 0)
            || self.candidates_tokens.is_some_and(|n| n > 0)
            || self.thoughts_tokens.is_some_and(|n| n > 0)
            || self.cached_tokens > 0
            || self.total_tokens.is_some_and(|n| n > 0)
            || self.invalid_counter
            || self.saw_billing_evidence
    }

    fn resolve(self, request: &ChatRequest, content: &str) -> (TokenUsage, bool) {
        if !self.invalid_counter
            && let (Some(base_prompt), Some(base_candidates)) =
                (self.prompt_tokens, self.candidates_tokens)
            && let Some(effective_prompt) =
                base_prompt.checked_add(self.tool_use_prompt_tokens.unwrap_or(0))
            && self.cached_tokens <= effective_prompt
            && let Some(effective_completion) =
                base_candidates.checked_add(self.thoughts_tokens.unwrap_or(0))
            && let Some(accounted_total) = effective_prompt.checked_add(effective_completion)
            && self
                .total_tokens
                .is_none_or(|reported| reported == accounted_total)
        {
            return (
                TokenUsage {
                    prompt_tokens: effective_prompt,
                    completion_tokens: effective_completion,
                    cached_tokens: self.cached_tokens,
                },
                true,
            );
        }
        let fallback = fallback_token_usage(request, content);
        let tool_use = self.tool_use_prompt_tokens.unwrap_or(0);
        let thoughts = self.thoughts_tokens.unwrap_or(0);
        // Preserve known reported tool-use, cache, and thoughts components as overflow-safe lower
        // bounds when base counters are missing while retaining `usage_measured = false`.
        let prompt_tokens = match self.prompt_tokens {
            Some(p) => p.saturating_add(tool_use).max(self.cached_tokens),
            None => fallback.prompt_tokens.max(tool_use).max(self.cached_tokens),
        };
        let completion_tokens = match self.candidates_tokens {
            Some(c) => c.saturating_add(thoughts),
            None => fallback.completion_tokens.max(thoughts),
        };
        (
            TokenUsage {
                prompt_tokens,
                completion_tokens,
                cached_tokens: self.cached_tokens,
            },
            false,
        )
    }
}

impl ModelProvider for GeminiProvider {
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
            validate_gemini_model_segment(&provider_name, target.model.as_str())?;

            let mut system_parts = Vec::new();
            let mut contents = Vec::new();
            for m in &request.messages {
                match m.role {
                    Role::System => system_parts.push(GeminiPart {
                        text: m.content.as_str(),
                    }),
                    Role::User | Role::Tool => contents.push(GeminiContent {
                        role: Some("user"),
                        parts: vec![GeminiPart {
                            text: m.content.as_str(),
                        }],
                    }),
                    Role::Assistant => contents.push(GeminiContent {
                        role: Some("model"),
                        parts: vec![GeminiPart {
                            text: m.content.as_str(),
                        }],
                    }),
                }
            }
            if contents.is_empty() {
                contents.push(GeminiContent {
                    role: Some("user"),
                    parts: vec![GeminiPart { text: "Proceed." }],
                });
            }
            let system_instruction = if system_parts.is_empty() {
                None
            } else {
                Some(GeminiContent {
                    role: None,
                    parts: system_parts,
                })
            };
            let (response_mime_type, response_schema) = match options.response_format.as_ref() {
                Some(ResponseFormat::JsonObject) => (Some("application/json"), None),
                Some(ResponseFormat::JsonSchema { schema, .. }) => {
                    (Some("application/json"), Some(schema))
                }
                _ => (None, None),
            };
            let tools = if options.tools.is_empty() {
                Vec::new()
            } else {
                vec![GeminiToolBundle {
                    function_declarations: options
                        .tools
                        .iter()
                        .map(|t| GeminiFunctionDeclaration {
                            name: t.name.as_str(),
                            description: t.description.as_deref(),
                            parameters: &t.parameters,
                        })
                        .collect(),
                }]
            };
            let tool_config = options.tool_choice.as_ref().map(|tc| match tc {
                ToolChoice::Auto => serde_json::json!({
                    "functionCallingConfig": { "mode": "AUTO" }
                }),
                ToolChoice::None => serde_json::json!({
                    "functionCallingConfig": { "mode": "NONE" }
                }),
                ToolChoice::Required => serde_json::json!({
                    "functionCallingConfig": { "mode": "ANY" }
                }),
                ToolChoice::Tool { name } => serde_json::json!({
                    "functionCallingConfig": {
                        "mode": "ANY",
                        "allowedFunctionNames": [name]
                    }
                }),
            });

            let payload = serde_json::to_vec(&GeminiRequest {
                system_instruction,
                contents,
                generation_config: GeminiGenerationConfig {
                    max_output_tokens: request.max_output_tokens.max(1),
                    temperature: options.temperature,
                    top_p: options.top_p,
                    stop_sequences: options.stop.iter().map(String::as_str).collect(),
                    response_mime_type,
                    response_schema,
                },
                tools,
                tool_config,
            })
            .map_err(|err| ProviderError::Rejected {
                provider: provider_name.clone(),
                detail: format!("request serialization failed: {err}"),
            })?;

            let base = self.config.base_uri.to_string();
            let endpoint = format!(
                "{}/models/{}:generateContent",
                base.trim_end_matches('/'),
                target.model.as_str()
            );
            let deadline = tokio::time::Instant::now() + self.config.timeout;
            self.send_generate_content_until(
                &endpoint,
                payload,
                deadline,
                target,
                request,
                &provider_name,
                start,
            )
            .await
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
            validate_gemini_model_segment(&provider_name, target.model.as_str())?;

            let mut system_parts = Vec::new();
            let mut contents = Vec::new();
            for m in &request.messages {
                match m.role {
                    Role::System => system_parts.push(GeminiPart {
                        text: m.content.as_str(),
                    }),
                    Role::User | Role::Tool => contents.push(GeminiContent {
                        role: Some("user"),
                        parts: vec![GeminiPart {
                            text: m.content.as_str(),
                        }],
                    }),
                    Role::Assistant => contents.push(GeminiContent {
                        role: Some("model"),
                        parts: vec![GeminiPart {
                            text: m.content.as_str(),
                        }],
                    }),
                }
            }
            if contents.is_empty() {
                contents.push(GeminiContent {
                    role: Some("user"),
                    parts: vec![GeminiPart { text: "Proceed." }],
                });
            }
            let system_instruction = if system_parts.is_empty() {
                None
            } else {
                Some(GeminiContent {
                    role: None,
                    parts: system_parts,
                })
            };
            let (response_mime_type, response_schema) = match options.response_format.as_ref() {
                Some(ResponseFormat::JsonObject) => (Some("application/json"), None),
                Some(ResponseFormat::JsonSchema { schema, .. }) => {
                    (Some("application/json"), Some(schema))
                }
                _ => (None, None),
            };
            let tools = if options.tools.is_empty() {
                Vec::new()
            } else {
                vec![GeminiToolBundle {
                    function_declarations: options
                        .tools
                        .iter()
                        .map(|t| GeminiFunctionDeclaration {
                            name: t.name.as_str(),
                            description: t.description.as_deref(),
                            parameters: &t.parameters,
                        })
                        .collect(),
                }]
            };
            let tool_config = options.tool_choice.as_ref().map(|tc| match tc {
                ToolChoice::Auto => serde_json::json!({
                    "functionCallingConfig": { "mode": "AUTO" }
                }),
                ToolChoice::None => serde_json::json!({
                    "functionCallingConfig": { "mode": "NONE" }
                }),
                ToolChoice::Required => serde_json::json!({
                    "functionCallingConfig": { "mode": "ANY" }
                }),
                ToolChoice::Tool { name } => serde_json::json!({
                    "functionCallingConfig": {
                        "mode": "ANY",
                        "allowedFunctionNames": [name]
                    }
                }),
            });

            let payload = serde_json::to_vec(&GeminiRequest {
                system_instruction,
                contents,
                generation_config: GeminiGenerationConfig {
                    max_output_tokens: request.max_output_tokens.max(1),
                    temperature: options.temperature,
                    top_p: options.top_p,
                    stop_sequences: options.stop.iter().map(String::as_str).collect(),
                    response_mime_type,
                    response_schema,
                },
                tools,
                tool_config,
            })
            .map_err(|err| ProviderError::Rejected {
                provider: provider_name.clone(),
                detail: format!("request serialization failed: {err}"),
            })?;

            let base = self.config.base_uri.to_string();
            let stream_endpoint = format!(
                "{}/models/{}:streamGenerateContent?alt=sse",
                base.trim_end_matches('/'),
                target.model.as_str()
            );
            let fallback_endpoint = format!(
                "{}/models/{}:generateContent",
                base.trim_end_matches('/'),
                target.model.as_str()
            );
            let deadline = tokio::time::Instant::now() + self.config.timeout;
            let http_resp = tokio::time::timeout_at(
                deadline,
                self.client
                    .post(&stream_endpoint)
                    .header(CONTENT_TYPE, "application/json")
                    .header(ACCEPT, "text/event-stream")
                    .header("x-goog-api-key", &self.config.api_key)
                    .body(payload.clone())
                    .send(),
            )
            .await
            .map_err(|_| ProviderError::IndeterminateSpend {
                provider: provider_name.clone(),
                detail: format!("upstream timed out after {:?}", self.config.timeout),
            })?
            .map_err(|err| super::classify_reqwest_send_error(&provider_name, err))?;

            if matches!(
                http_resp.status(),
                StatusCode::NOT_FOUND | StatusCode::METHOD_NOT_ALLOWED
            ) {
                super::ensure_unsupported_streaming_endpoint_fallback(
                    http_resp,
                    deadline,
                    self.config.max_response_bytes,
                    &provider_name,
                )
                .await?;
                let comp = self
                    .send_generate_content_until(
                        &fallback_endpoint,
                        payload,
                        deadline,
                        target,
                        request,
                        &provider_name,
                        start,
                    )
                    .await?;
                emit_completion_deltas(&comp, &delta_tx, deadline, &provider_name).await?;
                return Ok(comp);
            }

            if !is_sse_response(&http_resp) {
                let bytes = read_bounded_upstream_response(
                    http_resp,
                    deadline,
                    self.config.max_response_bytes,
                    &provider_name,
                )
                .await?;
                let comp =
                    parse_gemini_json_completion(&bytes, target, request, &provider_name, start)?;
                emit_completion_deltas(&comp, &delta_tx, deadline, &provider_name).await?;
                return Ok(comp);
            }

            let mut acc = GeminiStreamAccumulator::new(&provider_name);

            read_bounded_sse_events(
                http_resp,
                deadline,
                self.config.max_response_bytes,
                &provider_name,
                Some(&delta_tx),
                |ev, data, out| acc.apply_named_event(ev, data, Some(out)),
            )
            .await?;

            acc.finish(target, request, &provider_name, start)
        })
    }
}

impl GeminiProvider {
    #[allow(clippy::too_many_arguments)]
    async fn send_generate_content_until(
        &self,
        endpoint: &str,
        payload: Vec<u8>,
        deadline: tokio::time::Instant,
        target: &RouteTarget,
        request: &ChatRequest,
        provider_name: &str,
        start: Instant,
    ) -> Result<ProviderCompletion, ProviderError> {
        if tokio::time::Instant::now() >= deadline {
            return Err(ProviderError::PreDispatchConnect {
                provider: provider_name.to_owned(),
                detail: format!(
                    "request timeout budget {:?} exhausted before non-streaming compatibility fallback dispatch",
                    self.config.timeout
                ),
            });
        }
        let http_resp = tokio::time::timeout_at(
            deadline,
            self.client
                .post(endpoint)
                .header(CONTENT_TYPE, "application/json")
                .header("x-goog-api-key", &self.config.api_key)
                .body(payload)
                .send(),
        )
        .await
        .map_err(|_| ProviderError::IndeterminateSpend {
            provider: provider_name.to_owned(),
            detail: format!("upstream timed out after {:?}", self.config.timeout),
        })?
        .map_err(|err| super::classify_reqwest_send_error(provider_name, err))?;

        let bytes = read_bounded_upstream_response(
            http_resp,
            deadline,
            self.config.max_response_bytes,
            provider_name,
        )
        .await?;

        parse_gemini_json_completion(&bytes, target, request, provider_name, start)
    }
}

#[derive(Default)]
struct GeminiStreamAccumulator {
    provider_name: String,
    content: String,
    tool_calls: Vec<ToolCall>,
    cand_finish: Option<String>,
    usage: GeminiUsageAccumulator,
    output_seq: u64,
    measured_output_seq: u64,
}

impl GeminiStreamAccumulator {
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
        mut out_deltas: Option<&mut Vec<StreamDelta>>,
    ) -> Result<(), ProviderError> {
        let is_error_event = event_name.trim().eq_ignore_ascii_case("error");
        let provider = if self.provider_name.is_empty() {
            "gemini"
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
                || !self.tool_calls.is_empty()
                || self.cand_finish.is_some()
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
        // Process candidate content and tool deltas BEFORE usageMetadata on the same event so
        // covering final usage advances `measured_output_seq` to `output_seq`, while later
        // content deltas with missing/null usage leave `output_seq > measured_output_seq`.
        // Distinguish metadata-only events (`candidates` absent, null, or empty) from malformed
        // candidate structures so corrupt parts/functionCalls never vanish silently.
        if let Some(cands_val) = val.get("candidates")
            && !cands_val.is_null()
        {
            let Some(arr) = cands_val.as_array() else {
                return Err(ProviderError::IndeterminateSpend {
                    provider: provider.to_owned(),
                    detail: "upstream Gemini SSE event emitted non-array candidates field"
                        .to_owned(),
                });
            };
            for (cand_idx, cand_val) in arr.iter().enumerate() {
                let Ok(cand) = serde_json::from_value::<GeminiCandidate>(cand_val.clone()) else {
                    return Err(ProviderError::IndeterminateSpend {
                        provider: provider.to_owned(),
                        detail: "upstream Gemini SSE event emitted malformed candidate object"
                            .to_owned(),
                    });
                };
                if cand_idx > 0 {
                    continue;
                }
                if let Some(fr) = cand.finish_reason {
                    self.cand_finish = Some(fr);
                }
                if let Some(parts) = cand.content.map(|c| c.parts) {
                    for part in parts {
                        if let Some(text) = part.text
                            && !text.is_empty()
                        {
                            self.content.push_str(&text);
                            self.output_seq = self.output_seq.saturating_add(1);
                            if let Some(out) = out_deltas.as_deref_mut() {
                                out.push(StreamDelta::Text(text));
                            }
                        }
                        if let Some(fc) = part.function_call {
                            let idx = self.tool_calls.len();
                            let arguments = fc.args.unwrap_or_else(|| serde_json::json!({}));
                            let raw_arguments = serde_json::to_string(&arguments)
                                .unwrap_or_else(|_| "{}".to_owned());
                            let call = ToolCall {
                                id: format!("call_gemini_{idx}"),
                                name: fc.name,
                                arguments,
                                raw_arguments,
                            };
                            if let Some(out) = out_deltas.as_deref_mut() {
                                out.push(StreamDelta::ToolCall(call.clone()));
                            }
                            self.tool_calls.push(call);
                            self.output_seq = self.output_seq.saturating_add(1);
                        }
                    }
                }
            }
        }
        match serde_json::from_str::<GeminiSseUsageProbe>(trimmed) {
            Ok(probe) => {
                if let Some(u_map) = &probe.usage_metadata
                    && self.usage.observe_usage_map(u_map)
                {
                    self.measured_output_seq = self.output_seq;
                }
            }
            Err(_) => {
                self.usage.invalidate();
            }
        }
        Ok(())
    }

    fn finish(
        mut self,
        target: &RouteTarget,
        request: &ChatRequest,
        provider_name: &str,
        start: Instant,
    ) -> Result<ProviderCompletion, ProviderError> {
        if self.content.is_empty() && self.tool_calls.is_empty() {
            return Err(ProviderError::IndeterminateSpend {
                provider: provider_name.to_owned(),
                detail: "Gemini SSE stream ended without text or functionCall parts".to_owned(),
            });
        }
        if self.cand_finish.is_none() {
            return Err(ProviderError::IndeterminateSpend {
                provider: provider_name.to_owned(),
                detail: "Gemini SSE stream closed before candidate finishReason".to_owned(),
            });
        }
        let finish_reason = if !self.tool_calls.is_empty() {
            "tool_calls".to_owned()
        } else {
            match self.cand_finish.as_deref() {
                Some("MAX_TOKENS") => "length".to_owned(),
                Some("STOP") | None => "stop".to_owned(),
                Some(other) => other.to_ascii_lowercase(),
            }
        };
        if self.output_seq > self.measured_output_seq {
            self.usage.invalidate();
        }
        let (final_usage, usage_measured) = self.usage.resolve(request, &self.content);
        let latency_us = start.elapsed().as_micros().min(u128::from(u64::MAX)) as u64;
        Ok(ProviderCompletion {
            response: ChatResponse {
                provider: target.provider.clone(),
                model: target.model.clone(),
                content: self.content,
                usage: final_usage,
                latency_us,
            },
            tool_calls: self.tool_calls,
            finish_reason,
            usage_measured,
        })
    }
}

fn parse_gemini_json_completion(
    bytes: &[u8],
    target: &RouteTarget,
    request: &ChatRequest,
    provider_name: &str,
    start: Instant,
) -> Result<ProviderCompletion, ProviderError> {
    let usage_certainty_valid =
        super::validate_success_json_completion_envelope(bytes, provider_name)?;
    let parsed: GeminiResponse =
        serde_json::from_slice(bytes).map_err(|err| ProviderError::IndeterminateSpend {
            provider: provider_name.to_owned(),
            detail: super::format_json_parse_error("Gemini", &err),
        })?;
    let candidate = parsed.candidates.into_iter().next();
    let mut text_parts = Vec::new();
    let mut tool_calls = Vec::new();
    let cand_finish = candidate.as_ref().and_then(|c| c.finish_reason.clone());
    if let Some(parts) = candidate.and_then(|c| c.content).map(|c| c.parts) {
        for (idx, part) in parts.into_iter().enumerate() {
            if let Some(text) = part.text {
                text_parts.push(text);
            }
            if let Some(fc) = part.function_call {
                let arguments = fc.args.unwrap_or_else(|| serde_json::json!({}));
                let raw_arguments =
                    serde_json::to_string(&arguments).unwrap_or_else(|_| "{}".to_owned());
                tool_calls.push(ToolCall {
                    id: format!("call_gemini_{idx}"),
                    name: fc.name,
                    arguments,
                    raw_arguments,
                });
            }
        }
    }
    if text_parts.is_empty() && tool_calls.is_empty() {
        return Err(ProviderError::IndeterminateSpend {
            provider: provider_name.to_owned(),
            detail: "Gemini returned neither text nor functionCall parts".to_owned(),
        });
    }
    let content = text_parts.join("\n");
    let finish_reason = if !tool_calls.is_empty() {
        "tool_calls".to_owned()
    } else {
        match cand_finish.as_deref() {
            Some("MAX_TOKENS") => "length".to_owned(),
            Some("STOP") | None => "stop".to_owned(),
            Some(other) => other.to_ascii_lowercase(),
        }
    };
    let mut observed = GeminiUsageAccumulator::default();
    if !usage_certainty_valid {
        observed.invalidate();
    }
    match serde_json::from_slice::<GeminiSseUsageProbe>(bytes) {
        Ok(probe) => {
            if let Some(u_map) = &probe.usage_metadata {
                observed.observe_usage_map(u_map);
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
            route_id: ValidatedName::new("gemini-test").unwrap(),
            provider: ValidatedName::new("gemini").unwrap(),
            model: ValidatedName::new("gemini-2.5-flash").unwrap(),
            max_context_tokens: 8192,
            cost_in_micro_usd_per_1k: 1_000,
            cost_out_micro_usd_per_1k: 2_000,
            weight: 10,
            enabled: true,
        };
        let request = ChatRequest {
            session: SessionId(3),
            request_id: RequestId(3),
            route_hint: None,
            messages: vec![ModelMessage::new(Role::User, "check gemini usage")],
            max_output_tokens: 64,
            max_cost_micro_usd: None,
            routing_seed: 3,
            task_group: None,
            prompt_tokens_upper_bound: Some(32),
        };
        (target, request)
    }

    #[test]
    fn json_usage_requires_both_prompt_and_candidate_token_counts() {
        let (target, request) = sample_target_and_request();

        let empty_usage = br#"{"candidates":[{"content":{"parts":[{"text":"ok"}]},"finishReason":"STOP"}],"usageMetadata":{}}"#;
        let comp =
            parse_gemini_json_completion(empty_usage, &target, &request, "gemini", Instant::now())
                .unwrap();
        assert!(!comp.usage_measured);

        let partial_usage = br#"{"candidates":[{"content":{"parts":[{"text":"ok"}]}}],"usageMetadata":{"promptTokenCount":17}}"#;
        let comp = parse_gemini_json_completion(
            partial_usage,
            &target,
            &request,
            "gemini",
            Instant::now(),
        )
        .unwrap();
        assert!(!comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 17);

        let complete_usage = br#"{"candidates":[{"content":{"parts":[{"text":"ok"}]}}],"usageMetadata":{"promptTokenCount":17,"candidatesTokenCount":8,"cachedContentTokenCount":2}}"#;
        let comp = parse_gemini_json_completion(
            complete_usage,
            &target,
            &request,
            "gemini",
            Instant::now(),
        )
        .unwrap();
        assert!(comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 17);
        assert_eq!(comp.response.usage.completion_tokens, 8);
        assert_eq!(comp.response.usage.cached_tokens, 2);
    }

    #[test]
    fn sse_usage_requires_both_counters_across_chunks() {
        let (target, request) = sample_target_and_request();

        let mut partial = GeminiStreamAccumulator::default();
        partial.apply_event(
            r#"{"candidates":[{"content":{"parts":[{"text":"hi"}]},"finishReason":"STOP"}],"usageMetadata":{"promptTokenCount":15}}"#,
            None,
        ).unwrap();
        let comp = partial
            .finish(&target, &request, "gemini", Instant::now())
            .unwrap();
        assert!(!comp.usage_measured);

        // Clean EOF after a measured intermediate chunk without `finishReason` fails as IndeterminateSpend.
        let mut premature = GeminiStreamAccumulator::new("gemini");
        premature
            .apply_event(
                r#"{"candidates":[{"content":{"parts":[{"text":"partial"}]}}],"usageMetadata":{"promptTokenCount":15,"candidatesTokenCount":5,"totalTokenCount":20}}"#,
                None,
            )
            .unwrap();
        assert!(matches!(
            premature
                .finish(&target, &request, "gemini", Instant::now())
                .unwrap_err(),
            ProviderError::IndeterminateSpend { .. }
        ));

        let mut complete = GeminiStreamAccumulator::default();
        complete.apply_event(
            r#"{"candidates":[{"content":{"parts":[{"text":"hi"}]}}],"usageMetadata":{"promptTokenCount":15}}"#,
            None,
        ).unwrap();
        complete.apply_event(
            r#"{"candidates":[{"finishReason":"STOP"}],"usageMetadata":{"promptTokenCount":15,"candidatesTokenCount":5}}"#,
            None,
        ).unwrap();
        let comp = complete
            .finish(&target, &request, "gemini", Instant::now())
            .unwrap();
        assert!(comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 15);
        assert_eq!(comp.response.usage.completion_tokens, 5);

        // A subsequent event with a malformed billing counter must invalidate usage_measured
        // without discarding candidate text emitted in that event.
        let mut valid_then_malformed = GeminiStreamAccumulator::default();
        valid_then_malformed.apply_event(
            r#"{"candidates":[{"content":{"parts":[{"text":"hello "}]}}],"usageMetadata":{"promptTokenCount":15,"candidatesTokenCount":5}}"#,
            None,
        ).unwrap();
        valid_then_malformed.apply_event(
            r#"{"candidates":[{"content":{"parts":[{"text":"world"}]},"finishReason":"STOP"}],"usageMetadata":{"promptTokenCount":15,"candidatesTokenCount":-1}}"#,
            None,
        ).unwrap();
        let comp = valid_then_malformed
            .finish(&target, &request, "gemini", Instant::now())
            .unwrap();
        assert_eq!(comp.response.content, "hello world");
        assert!(!comp.usage_measured);
    }

    #[test]
    fn json_parse_error_redacts_upstream_values_and_stays_bounded() {
        let (target, request) = sample_target_and_request();
        let secret = format!("AIza-SUPERSECRET-{}", "Z".repeat(1024));
        let bad_payload = format!(r#"{{"candidates":"{secret}"}}"#);
        let err = parse_gemini_json_completion(
            bad_payload.as_bytes(),
            &target,
            &request,
            "gemini",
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
    fn json_and_sse_usage_account_for_thinking_tokens_and_validate_total_token_count() {
        let (target, request) = sample_target_and_request();

        // JSON with thoughtsTokenCount reconciling with totalTokenCount -> measured with full billable total.
        let with_thinking = br#"{"candidates":[{"content":{"parts":[{"text":"answer"}]},"finishReason":"STOP"}],"usageMetadata":{"promptTokenCount":20,"candidatesTokenCount":10,"thoughtsTokenCount":35,"totalTokenCount":65}}"#;
        let comp = parse_gemini_json_completion(
            with_thinking,
            &target,
            &request,
            "gemini",
            Instant::now(),
        )
        .unwrap();
        assert!(comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 20);
        assert_eq!(comp.response.usage.completion_tokens, 45);

        // JSON where totalTokenCount exceeds accounted sum (unmodeled billable tokens) -> unsettled!
        let unmodeled_total = br#"{"candidates":[{"content":{"parts":[{"text":"answer"}]},"finishReason":"STOP"}],"usageMetadata":{"promptTokenCount":20,"candidatesTokenCount":10,"thoughtsTokenCount":5,"totalTokenCount":99}}"#;
        let comp = parse_gemini_json_completion(
            unmodeled_total,
            &target,
            &request,
            "gemini",
            Instant::now(),
        )
        .unwrap();
        assert!(!comp.usage_measured);

        // JSON where candidates + thoughts overflows u64 -> unsettled!
        let overflow_json = format!(
            r#"{{"candidates":[{{"content":{{"parts":[{{"text":"answer"}}]}},"finishReason":"STOP"}}],"usageMetadata":{{"promptTokenCount":1,"candidatesTokenCount":{},"thoughtsTokenCount":1}}}}"#,
            u64::MAX
        );
        let comp = parse_gemini_json_completion(
            overflow_json.as_bytes(),
            &target,
            &request,
            "gemini",
            Instant::now(),
        )
        .unwrap();
        assert!(!comp.usage_measured);

        // SSE with thoughtsTokenCount matching totalTokenCount -> measured.
        let mut sse_ok = GeminiStreamAccumulator::default();
        sse_ok.apply_event(
            r#"{"candidates":[{"content":{"parts":[{"text":"ok"}]},"finishReason":"STOP"}],"usageMetadata":{"promptTokenCount":15,"candidatesTokenCount":5,"thoughtsTokenCount":30,"totalTokenCount":50}}"#,
            None,
        ).unwrap();
        let comp = sse_ok
            .finish(&target, &request, "gemini", Instant::now())
            .unwrap();
        assert!(comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 15);
        assert_eq!(comp.response.usage.completion_tokens, 35);

        // SSE where totalTokenCount disagrees with accounted sum -> unsettled.
        let mut sse_bad = GeminiStreamAccumulator::default();
        sse_bad.apply_event(
            r#"{"candidates":[{"content":{"parts":[{"text":"ok"}]},"finishReason":"STOP"}],"usageMetadata":{"promptTokenCount":15,"candidatesTokenCount":5,"totalTokenCount":80}}"#,
            None,
        ).unwrap();
        let comp = sse_bad
            .finish(&target, &request, "gemini", Instant::now())
            .unwrap();
        assert!(!comp.usage_measured);

        // SSE with valid intermediate usage followed by non-object usageMetadata -> unsettled!
        let mut sse_bad_container = GeminiStreamAccumulator::default();
        sse_bad_container.apply_event(
            r#"{"candidates":[{"content":{"parts":[{"text":"part1"}]}}],"usageMetadata":{"promptTokenCount":15,"candidatesTokenCount":5,"totalTokenCount":20}}"#,
            None,
        ).unwrap();
        sse_bad_container.apply_event(
            r#"{"candidates":[{"content":{"parts":[{"text":" part2"}]},"finishReason":"STOP"}],"usageMetadata":"corrupt"}"#,
            None,
        ).unwrap();
        let comp = sse_bad_container
            .finish(&target, &request, "gemini", Instant::now())
            .unwrap();
        assert!(!comp.usage_measured);

        // SSE with valid intermediate usage followed by malformed JSON data frame fails closed as
        // `IndeterminateSpend` so truncated content or discarded upstream errors never succeed.
        let mut sse_truncated = GeminiStreamAccumulator::default();
        sse_truncated.apply_event(
            r#"{"candidates":[{"content":{"parts":[{"text":"part1"}]},"finishReason":"STOP"}],"usageMetadata":{"promptTokenCount":15,"candidatesTokenCount":5,"totalTokenCount":20}}"#,
            None,
        ).unwrap();
        let malformed_err = sse_truncated
            .apply_event(r#"{"candidates":[{"content":{"parts":[{"text":"cut""#, None)
            .unwrap_err();
        assert!(matches!(
            malformed_err,
            ProviderError::IndeterminateSpend { .. }
        ));

        // Duplicate candidates/parts keys on a non-error SSE event followed by valid usage must
        // invalidate usage certainty (`usage_measured == false`).
        let mut sse_dup_out = GeminiStreamAccumulator::default();
        sse_dup_out
            .apply_event(
                r#"{"candidates":[{"content":{"parts":[{"text":"first"}]}}],"candidates":[{"content":{"parts":[{"text":"second"}]},"finishReason":"STOP"}],"usageMetadata":{"promptTokenCount":15,"candidatesTokenCount":5,"totalTokenCount":20}}"#,
                None,
            )
            .unwrap();
        let dup_comp = sse_dup_out
            .finish(&target, &request, "gemini", Instant::now())
            .unwrap();
        assert!(
            !dup_comp.usage_measured,
            "duplicate candidates key in Gemini SSE frame must invalidate usage_measured"
        );

        // SSE with measured chunk followed by extra text + STOP with missing usageMetadata -> unsettled!
        let mut sse_uncovered_missing = GeminiStreamAccumulator::default();
        sse_uncovered_missing.apply_event(
            r#"{"candidates":[{"content":{"parts":[{"text":"part1"}]}}],"usageMetadata":{"promptTokenCount":15,"candidatesTokenCount":5,"totalTokenCount":20}}"#,
            None,
        ).unwrap();
        sse_uncovered_missing.apply_event(
            r#"{"candidates":[{"content":{"parts":[{"text":" part2"}]},"finishReason":"STOP"}]}"#,
            None,
        ).unwrap();
        let comp = sse_uncovered_missing
            .finish(&target, &request, "gemini", Instant::now())
            .unwrap();
        assert_eq!(comp.response.content, "part1 part2");
        assert!(!comp.usage_measured);

        // SSE with measured chunk followed by extra text + STOP with usageMetadata: null -> unsettled!
        let mut sse_uncovered_null = GeminiStreamAccumulator::default();
        sse_uncovered_null.apply_event(
            r#"{"candidates":[{"content":{"parts":[{"text":"part1"}]}}],"usageMetadata":{"promptTokenCount":15,"candidatesTokenCount":5,"totalTokenCount":20}}"#,
            None,
        ).unwrap();
        sse_uncovered_null.apply_event(
            r#"{"candidates":[{"content":{"parts":[{"text":" part2"}]},"finishReason":"STOP"}],"usageMetadata":null}"#,
            None,
        ).unwrap();
        let comp = sse_uncovered_null
            .finish(&target, &request, "gemini", Instant::now())
            .unwrap();
        assert_eq!(comp.response.content, "part1 part2");
        assert!(!comp.usage_measured);

        // SSE with final text chunk followed by a usage-only chunk -> measured!
        let mut sse_usage_only_final = GeminiStreamAccumulator::default();
        sse_usage_only_final
            .apply_event(
                r#"{"candidates":[{"content":{"parts":[{"text":"part1"}]}}]}"#,
                None,
            )
            .unwrap();
        sse_usage_only_final.apply_event(
            r#"{"candidates":[{"content":{"parts":[{"text":" part2"}]},"finishReason":"STOP"}],"usageMetadata":null}"#,
            None,
        ).unwrap();
        sse_usage_only_final.apply_event(
            r#"{"usageMetadata":{"promptTokenCount":15,"candidatesTokenCount":9,"totalTokenCount":24}}"#,
            None,
        ).unwrap();
        let comp = sse_usage_only_final
            .finish(&target, &request, "gemini", Instant::now())
            .unwrap();
        assert_eq!(comp.response.content, "part1 part2");
        assert!(comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 15);
        assert_eq!(comp.response.usage.completion_tokens, 9);

        // JSON with malformed totalTokenCount preserves content and marks usage_measured=false.
        let malformed_json = br#"{"candidates":[{"content":{"parts":[{"text":"kept-gemini"}]},"finishReason":"STOP"}],"usageMetadata":{"promptTokenCount":15,"candidatesTokenCount":5,"totalTokenCount":"bad"}}"#;
        let comp = parse_gemini_json_completion(
            malformed_json,
            &target,
            &request,
            "gemini",
            Instant::now(),
        )
        .expect("malformed Gemini usageMetadata must preserve usable completion");
        assert_eq!(comp.response.content, "kept-gemini");
        assert!(!comp.usage_measured);

        // Duplicate required counter keys in JSON and SSE must preserve content and stay unmeasured!
        let dup_json = br#"{"candidates":[{"content":{"parts":[{"text":"dup-gemini"}]},"finishReason":"STOP"}],"usageMetadata":{"promptTokenCount":1000,"promptTokenCount":1,"candidatesTokenCount":2,"totalTokenCount":3}}"#;
        let comp =
            parse_gemini_json_completion(dup_json, &target, &request, "gemini", Instant::now())
                .expect("duplicate Gemini usage keys must preserve completion");
        assert_eq!(comp.response.content, "dup-gemini");
        assert!(!comp.usage_measured);

        let mut dup_sse = GeminiStreamAccumulator::default();
        dup_sse.apply_event(
            r#"{"candidates":[{"content":{"parts":[{"text":"dup-sse"}]},"finishReason":"STOP"}],"usageMetadata":{"promptTokenCount":1000,"promptTokenCount":1,"candidatesTokenCount":2,"totalTokenCount":3}}"#,
            None,
        ).unwrap();
        let comp = dup_sse
            .finish(&target, &request, "gemini", Instant::now())
            .unwrap();
        assert_eq!(comp.response.content, "dup-sse");
        assert!(!comp.usage_measured);

        // Valid intermediate measured chunk followed by conflicting duplicate top-level
        // `usageMetadata` keys with no additional output MUST invalidate usage certainty.
        let mut dup_container_sse = GeminiStreamAccumulator::default();
        dup_container_sse.apply_event(
            r#"{"candidates":[{"content":{"parts":[{"text":"hello"}]},"finishReason":"STOP"}],"usageMetadata":{"promptTokenCount":12,"candidatesTokenCount":5,"totalTokenCount":17}}"#,
            None,
        ).unwrap();
        dup_container_sse.apply_event(
            r#"{"usageMetadata":{"promptTokenCount":12,"candidatesTokenCount":5,"totalTokenCount":17},"usageMetadata":{"promptTokenCount":999,"candidatesTokenCount":999,"totalTokenCount":1998}}"#,
            None,
        ).unwrap();
        let comp = dup_container_sse
            .finish(&target, &request, "gemini", Instant::now())
            .unwrap();
        assert_eq!(comp.response.content, "hello");
        assert!(!comp.usage_measured);

        // Duplicate top-level `usageMetadata` containers in JSON MUST preserve usable completion
        // content with `usage_measured == false` rather than returning ProviderError::Transient.
        let dup_top_json = br#"{"candidates":[{"content":{"parts":[{"text":"dup-gemini-container"}]},"finishReason":"STOP"}],"usageMetadata":{"promptTokenCount":12,"candidatesTokenCount":5,"totalTokenCount":17},"usageMetadata":{"promptTokenCount":1,"candidatesTokenCount":1,"totalTokenCount":2}}"#;
        let comp =
            parse_gemini_json_completion(dup_top_json, &target, &request, "gemini", Instant::now())
                .expect("duplicate top-level Gemini usageMetadata must preserve usable completion");
        assert_eq!(comp.response.content, "dup-gemini-container");
        assert!(!comp.usage_measured);

        // Decreasing cumulative counters followed by an internally consistent final usage frame
        // MUST permanently invalidate measurement and preserve conservative observed counts.
        let mut regressed_sse = GeminiStreamAccumulator::default();
        regressed_sse.apply_event(
            r#"{"candidates":[{"content":{"parts":[{"text":"hi"}]}}],"usageMetadata":{"promptTokenCount":10,"candidatesTokenCount":50,"totalTokenCount":60}}"#,
            None,
        ).unwrap();
        regressed_sse.apply_event(
            r#"{"candidates":[{"finishReason":"STOP"}],"usageMetadata":{"promptTokenCount":10,"candidatesTokenCount":1,"totalTokenCount":11}}"#,
            None,
        ).unwrap();
        let comp = regressed_sse
            .finish(&target, &request, "gemini", Instant::now())
            .unwrap();
        assert_eq!(comp.response.content, "hi");
        assert!(!comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 10);
        assert_eq!(comp.response.usage.completion_tokens, 50);

        // `cachedContentTokenCount` exceeding effective prompt tokens contradicts `TokenUsage`
        // semantics and MUST resolve as unmeasured in both JSON and SSE paths.
        let bad_cached_json = br#"{"candidates":[{"content":{"parts":[{"text":"cached-gt-prompt"}]},"finishReason":"STOP"}],"usageMetadata":{"promptTokenCount":5,"candidatesTokenCount":1,"totalTokenCount":6,"cachedContentTokenCount":9}}"#;
        let comp = parse_gemini_json_completion(
            bad_cached_json,
            &target,
            &request,
            "gemini",
            Instant::now(),
        )
        .unwrap();
        assert_eq!(comp.response.content, "cached-gt-prompt");
        assert!(
            !comp.usage_measured,
            "JSON cachedContentTokenCount > effective prompt must not be classified as measured"
        );

        let mut bad_cached_sse = GeminiStreamAccumulator::default();
        bad_cached_sse.apply_event(
            r#"{"candidates":[{"content":{"parts":[{"text":"sse-cached-gt-prompt"}]},"finishReason":"STOP"}],"usageMetadata":{"promptTokenCount":5,"candidatesTokenCount":1,"totalTokenCount":6,"cachedContentTokenCount":9}}"#,
            None,
        ).unwrap();
        let comp = bad_cached_sse
            .finish(&target, &request, "gemini", Instant::now())
            .unwrap();
        assert_eq!(comp.response.content, "sse-cached-gt-prompt");
        assert!(
            !comp.usage_measured,
            "SSE cachedContentTokenCount > effective prompt must not be classified as measured"
        );
    }

    #[test]
    fn partial_usage_preserves_thoughts_and_tool_use_lower_bounds_when_base_counters_missing() {
        let (target, request) = sample_target_and_request();
        let payload = br#"{"candidates":[{"content":{"parts":[{"text":"ok"}]},"finishReason":"STOP"}],"usageMetadata":{"thoughtsTokenCount":8000,"toolUsePromptTokenCount":5000}}"#;
        let comp =
            parse_gemini_json_completion(payload, &target, &request, "gemini", Instant::now())
                .unwrap();
        assert!(!comp.usage_measured);
        assert_eq!(comp.response.usage.prompt_tokens, 5_000);
        assert_eq!(comp.response.usage.completion_tokens, 8_000);
    }

    #[tokio::test]
    async fn gemini_rejects_traversal_and_colon_in_model_segment_before_dispatch() {
        for ok in [
            "gemini-2.5-flash",
            "gemini-2.5-pro-preview-03-25",
            "gemini-1.5-pro-002",
        ] {
            assert!(validate_gemini_model_segment("gemini", ok).is_ok(), "{ok}");
        }
        let provider = GeminiProvider::try_new(GeminiConfig {
            name: ValidatedName::new("gemini").unwrap(),
            base_uri: "http://127.0.0.1:9/v1beta".parse().unwrap(),
            api_key: "test-key".to_owned(),
            timeout: Duration::from_secs(2),
            max_response_bytes: 64 * 1024,
        })
        .unwrap();
        let (base_target, request) = sample_target_and_request();
        let options = CompletionOptions::default();

        for bad in [
            "../files",
            "../../v1/other",
            "gemini-2.5-flash/extra",
            "gemini-2.5-flash:embedContent",
        ] {
            assert!(
                validate_gemini_model_segment("gemini", bad).is_err(),
                "{bad}"
            );
            let mut target = base_target.clone();
            target.model = ValidatedName::new(bad).unwrap();
            let err = provider
                .complete_with_options(&target, &request, &options)
                .await
                .expect_err("non-streaming must reject invalid model segment");
            assert!(
                matches!(err, ProviderError::Rejected { .. }),
                "{bad}: {err:?}"
            );

            let (tx, _rx) = mpsc::channel(4);
            let err = provider
                .complete_streaming(&target, &request, &options, tx)
                .await
                .expect_err("streaming must reject invalid model segment");
            assert!(
                matches!(err, ProviderError::Rejected { .. }),
                "{bad}: {err:?}"
            );
        }
    }
}
