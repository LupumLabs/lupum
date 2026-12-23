//! Pluggable model provider transport boundary, deterministic local provider,
//! and bounded OpenAI-compatible HTTP/HTTPS provider adapter.

use std::collections::BTreeMap;
use std::fmt;
use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use http::header::CONTENT_TYPE;
use http::{StatusCode, Uri};
use loup::{ChatRequest, ChatResponse, RouteTarget, RoutingPolicy, TokenUsage};
use serde::{Deserialize, Serialize};
use tokio::sync::mpsc;

mod anthropic;
mod gemini;
mod local;
mod openai;

pub use anthropic::{AnthropicConfig, AnthropicProvider};
pub use gemini::{GeminiConfig, GeminiProvider};
pub use local::DeterministicLocalProvider;
pub use openai::{OpenAiCompatibleConfig, OpenAiCompatibleProvider};

/// Boxed future alias for object-safe [`ModelProvider`] implementations.
pub type ProviderFuture<'a, T> =
    Pin<Box<dyn Future<Output = Result<T, ProviderError>> + Send + 'a>>;

/// Typed model-backend transport failures mapped cleanly at the HTTP boundary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProviderError {
    /// Route targeted a provider name not registered with this gateway.
    UnknownProvider(String),
    /// Upstream backend rejected or timed out transiently (eligible for fallback routing).
    Transient {
        /// Provider name.
        provider: String,
        /// Redacted diagnostic detail.
        detail: String,
    },
    /// Upstream rejected the request permanently (e.g. invalid parameters or auth).
    Rejected {
        /// Provider name.
        provider: String,
        /// Redacted diagnostic detail.
        detail: String,
    },
    /// Upstream connection could not be established prior to HTTP request transmission.
    ///
    /// Proven pre-dispatch failure: safe to fall back, retry, or settle as `NoSpend` without
    /// reserving pending billing reconciliation capacity.
    PreDispatchConnect {
        /// Provider name.
        provider: String,
        /// Redacted diagnostic detail.
        detail: String,
    },
    /// Upstream provider may already have executed and billed the request (for example:
    /// post-connect timeout, HTTP 200 response/SSE body timeout or transport failure,
    /// mid-stream error after output deltas, or malformed/empty HTTP 200 payload).
    ///
    /// Automatic fallback or client replay could duplicate billable work; spend must be
    /// treated as indeterminate.
    IndeterminateSpend {
        /// Provider name.
        provider: String,
        /// Redacted diagnostic detail.
        detail: String,
    },
    /// Upstream provider completed the request, but delivering buffered streaming deltas to the
    /// downstream consumer stalled or encountered a closed receiver.
    ///
    /// Preserves the upstream response's reported [`TokenUsage`] and `usage_measured` flag so
    /// callers can record an exact confirmed billing receipt instead of collapsing into
    /// [`Self::IndeterminateSpend`] whenever spend was measured upstream.
    StreamDeliveryFailed {
        /// Provider name.
        provider: String,
        /// Redacted diagnostic detail.
        detail: String,
        /// Token usage reported by the completed upstream response.
        usage: TokenUsage,
        /// Whether `usage` was directly measured by the upstream provider.
        usage_measured: bool,
    },
}

impl ProviderError {
    /// Returns `true` when the gateway router may safely try the next deterministic fallback route.
    pub const fn is_retryable(&self) -> bool {
        matches!(
            self,
            Self::Transient { .. } | Self::PreDispatchConnect { .. }
        )
    }

    /// Returns `true` when the failure is proven to have occurred before any HTTP request
    /// reached an upstream provider (unregistered provider or TCP connection failure).
    pub const fn is_proven_pre_dispatch(&self) -> bool {
        matches!(
            self,
            Self::UnknownProvider(_) | Self::PreDispatchConnect { .. }
        )
    }

    /// Returns `true` when the failure occurred after HTTP dispatch or HTTP 200 response
    /// receipt without confirmed measured usage so upstream spend is indeterminate.
    pub const fn is_indeterminate_spend(&self) -> bool {
        matches!(
            self,
            Self::IndeterminateSpend { .. }
                | Self::StreamDeliveryFailed {
                    usage_measured: false,
                    ..
                }
        )
    }
}

impl fmt::Display for ProviderError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownProvider(name) => write!(f, "no model provider registered for {name:?}"),
            Self::Transient { provider, detail } => {
                write!(f, "transient provider error from {provider}: {detail}")
            }
            Self::PreDispatchConnect { provider, detail } => {
                write!(f, "pre-dispatch connection error to {provider}: {detail}")
            }
            Self::Rejected { provider, detail } => {
                write!(f, "provider {provider} rejected request: {detail}")
            }
            Self::IndeterminateSpend { provider, detail } => {
                write!(
                    f,
                    "post-dispatch indeterminate provider error from {provider}: {detail}"
                )
            }
            Self::StreamDeliveryFailed {
                provider, detail, ..
            } => {
                write!(
                    f,
                    "post-completion stream delivery error from {provider}: {detail}"
                )
            }
        }
    }
}

impl std::error::Error for ProviderError {}

/// Provider-agnostic function/tool declaration exposed to model backends.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ToolDefinition {
    /// Function identifier (e.g. `"get_weather"`, `"search_code"`).
    pub name: String,
    /// Optional natural-language description of what the tool does.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub description: Option<String>,
    /// JSON Schema object describing the function's arguments.
    #[serde(default = "default_tool_parameters")]
    pub parameters: serde_json::Value,
}

fn default_tool_parameters() -> serde_json::Value {
    serde_json::json!({ "type": "object", "properties": {} })
}

/// Controls how a model may invoke declared [`ToolDefinition`]s.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ToolChoice {
    /// Model decides whether to reply with text or invoke a tool.
    Auto,
    /// Disable tool invocation even when tools are declared.
    None,
    /// Require the model to invoke at least one declared tool.
    Required,
    /// Force the model to invoke one specific declared tool by `name`.
    Tool {
        /// Exact tool name matching a declared [`ToolDefinition::name`].
        name: String,
    },
}

impl<'de> Deserialize<'de> for ToolChoice {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = serde_json::Value::deserialize(deserializer)?;
        match &raw {
            serde_json::Value::String(s) => match s.as_str() {
                "auto" => Ok(Self::Auto),
                "none" => Ok(Self::None),
                "required" | "any" => Ok(Self::Required),
                other => Err(serde::de::Error::custom(format!(
                    "unsupported tool_choice {other:?}; expected auto, none, required, or object"
                ))),
            },
            serde_json::Value::Object(map) => {
                if let Some(kind) = map.get("kind").and_then(serde_json::Value::as_str) {
                    return match kind {
                        "auto" => Ok(Self::Auto),
                        "none" => Ok(Self::None),
                        "required" | "any" => Ok(Self::Required),
                        "tool" => {
                            let name = map
                                .get("name")
                                .and_then(serde_json::Value::as_str)
                                .ok_or_else(|| {
                                    serde::de::Error::custom("tool_choice kind=tool requires name")
                                })?;
                            Ok(Self::Tool {
                                name: name.to_owned(),
                            })
                        }
                        other => Err(serde::de::Error::custom(format!(
                            "unsupported tool_choice kind {other:?}"
                        ))),
                    };
                }
                if let Some(ty) = map.get("type").and_then(serde_json::Value::as_str) {
                    return match ty {
                        "auto" => Ok(Self::Auto),
                        "none" => Ok(Self::None),
                        "required" | "any" => Ok(Self::Required),
                        "function" => {
                            let name = map
                                .get("function")
                                .and_then(|f| f.get("name"))
                                .and_then(serde_json::Value::as_str)
                                .ok_or_else(|| {
                                    serde::de::Error::custom(
                                        "OpenAI tool_choice type=function requires function.name",
                                    )
                                })?;
                            Ok(Self::Tool {
                                name: name.to_owned(),
                            })
                        }
                        "tool" => {
                            let name = map
                                .get("name")
                                .and_then(serde_json::Value::as_str)
                                .ok_or_else(|| {
                                    serde::de::Error::custom(
                                        "Anthropic tool_choice type=tool requires name",
                                    )
                                })?;
                            Ok(Self::Tool {
                                name: name.to_owned(),
                            })
                        }
                        other => Err(serde::de::Error::custom(format!(
                            "unsupported tool_choice type {other:?}"
                        ))),
                    };
                }
                Err(serde::de::Error::custom(
                    "tool_choice object must specify `kind` or `type`",
                ))
            }
            _ => Err(serde::de::Error::custom(
                "tool_choice must be a string or object",
            )),
        }
    }
}

/// Structured output constraint translated across OpenAI, Anthropic, and Gemini.
#[derive(Clone, Debug, PartialEq, Serialize)]
#[serde(tag = "type", rename_all = "snake_case")]
pub enum ResponseFormat {
    /// Unconstrained UTF-8 text (default).
    Text,
    /// Require the model output to be a valid JSON object.
    JsonObject,
    /// Require the model output to conform to a named JSON Schema.
    JsonSchema {
        /// Schema identifier.
        name: String,
        /// JSON Schema definition.
        schema: serde_json::Value,
        /// Whether to request strict schema enforcement when supported upstream.
        #[serde(default)]
        strict: bool,
    },
}

impl<'de> Deserialize<'de> for ResponseFormat {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let raw = serde_json::Value::deserialize(deserializer)?;
        let Some(obj) = raw.as_object() else {
            return Err(serde::de::Error::custom(
                "response_format must be an object",
            ));
        };
        let Some(ty) = obj.get("type").and_then(serde_json::Value::as_str) else {
            return Err(serde::de::Error::custom(
                "response_format requires a `type` field",
            ));
        };
        match ty {
            "text" => Ok(Self::Text),
            "json_object" => Ok(Self::JsonObject),
            "json_schema" => {
                // Accept both flat `{type, name, schema, strict}` and OpenAI nested
                // `{type: "json_schema", json_schema: {name, schema, strict}}`.
                let inner = obj
                    .get("json_schema")
                    .and_then(serde_json::Value::as_object)
                    .unwrap_or(obj);
                let name = inner
                    .get("name")
                    .and_then(serde_json::Value::as_str)
                    .unwrap_or("lupum_schema")
                    .to_owned();
                let schema = inner.get("schema").cloned().ok_or_else(|| {
                    serde::de::Error::custom("json_schema response_format requires `schema`")
                })?;
                let strict = inner
                    .get("strict")
                    .and_then(serde_json::Value::as_bool)
                    .unwrap_or(false);
                Ok(Self::JsonSchema {
                    name,
                    schema,
                    strict,
                })
            }
            other => Err(serde::de::Error::custom(format!(
                "unsupported response_format type {other:?}"
            ))),
        }
    }
}

/// Normalized tool/function invocation returned by any provider (OpenAI, Anthropic, Gemini, local).
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct ToolCall {
    /// Provider-assigned or synthesized call identifier.
    pub id: String,
    /// Invoked tool/function name.
    pub name: String,
    /// Parsed JSON arguments object (falls back to JSON string when upstream emitted non-JSON).
    pub arguments: serde_json::Value,
    /// Raw JSON string representation of the arguments for exact OpenAI wire fidelity.
    pub raw_arguments: String,
}

/// Per-request sampling, tool-calling, and structured-output parameters forwarded to providers.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct CompletionOptions {
    /// Optional sampling temperature (`0.0..=2.0`).
    pub temperature: Option<f64>,
    /// Optional nucleus sampling parameter (`0.0..=1.0`).
    pub top_p: Option<f64>,
    /// Optional stop sequences (at most 8).
    pub stop: Vec<String>,
    /// Declared callable tools (at most 64).
    pub tools: Vec<ToolDefinition>,
    /// Tool selection mode when `tools` is non-empty.
    pub tool_choice: Option<ToolChoice>,
    /// Structured output format constraint.
    pub response_format: Option<ResponseFormat>,
}

impl CompletionOptions {
    /// Returns `true` when no sampling, tool, or response-format options are set.
    pub fn is_empty(&self) -> bool {
        self.temperature.is_none()
            && self.top_p.is_none()
            && self.stop.is_empty()
            && self.tools.is_empty()
            && self.tool_choice.is_none()
            && self.response_format.is_none()
    }

    /// Validates all numeric bounds and tool declarations upfront.
    pub fn validate(&self) -> Result<(), String> {
        if let Some(t) = self.temperature
            && (!t.is_finite() || !(0.0..=2.0).contains(&t))
        {
            return Err("temperature must be a finite number in 0.0..=2.0".to_owned());
        }
        if let Some(p) = self.top_p
            && (!p.is_finite() || !(0.0..=1.0).contains(&p))
        {
            return Err("top_p must be a finite number in 0.0..=1.0".to_owned());
        }
        if self.stop.len() > 8 {
            return Err("at most 8 stop sequences may be specified".to_owned());
        }
        if self.tools.len() > 64 {
            return Err("at most 64 tools may be declared per request".to_owned());
        }
        let mut names = std::collections::BTreeSet::new();
        for tool in &self.tools {
            let trimmed = tool.name.trim();
            if trimmed.is_empty() || trimmed.len() > 128 || trimmed.chars().any(char::is_control) {
                return Err(format!("invalid tool name {:?}", tool.name));
            }
            if !names.insert(trimmed.to_owned()) {
                return Err(format!("duplicate tool name `{trimmed}`"));
            }
        }
        if let Some(ToolChoice::Tool { ref name }) = self.tool_choice
            && !self.tools.is_empty()
            && !names.contains(name.as_str())
        {
            return Err(format!("tool_choice references undeclared tool `{name}`"));
        }
        Ok(())
    }
}

/// Incremental token or tool-call delta emitted during live upstream streaming.
#[derive(Clone, Debug, PartialEq)]
pub enum StreamDelta {
    /// Incremental UTF-8 text chunk streamed directly from the model provider.
    Text(String),
    /// Completed structured tool invocation emitted by the model.
    ToolCall(ToolCall),
}

/// Complete provider response uniting the verified [`ChatResponse`] with any [`ToolCall`]s.
#[derive(Clone, Debug)]
pub struct ProviderCompletion {
    /// Core `loup` response recorded into the immutable RLVR episode.
    pub response: ChatResponse,
    /// Structured tool invocations emitted by the model (empty on pure text replies).
    pub tool_calls: Vec<ToolCall>,
    /// Normalized finish reason (`"stop"`, `"tool_calls"`, `"length"`, etc.).
    pub finish_reason: String,
    /// `true` iff `response.usage` was directly reported by the provider rather than estimated
    /// via local fallback heuristics.
    pub usage_measured: bool,
}

/// Async model transport boundary isolating network I/O from `lupum`.
pub trait ModelProvider: Send + Sync {
    /// Stable provider identifier matching [`RouteTarget::provider`].
    fn name(&self) -> &str;

    /// Trust boundary crossed by this provider (`Local` for in-process or explicitly local
    /// self-hosted backends; defaults fail-closed to `External`).
    fn reach(&self) -> wolves::Reach {
        wolves::Reach::External
    }

    /// Executes a normalized completion against `target`.
    fn complete<'a>(
        &'a self,
        target: &'a RouteTarget,
        request: &'a ChatRequest,
    ) -> ProviderFuture<'a, ChatResponse>;

    /// Executes a completion with tool-calling, structured-output, and sampling [`CompletionOptions`].
    ///
    /// Defaults to delegating to [`Self::complete`] with empty `tool_calls` and
    /// `usage_measured: false` because [`ChatResponse`] carries no measurement provenance;
    /// providers that guarantee authoritative upstream usage must override this method.
    fn complete_with_options<'a>(
        &'a self,
        target: &'a RouteTarget,
        request: &'a ChatRequest,
        _options: &'a CompletionOptions,
    ) -> ProviderFuture<'a, ProviderCompletion> {
        Box::pin(async move {
            let response = self.complete(target, request).await?;
            Ok(ProviderCompletion {
                response,
                tool_calls: Vec::new(),
                finish_reason: "stop".to_owned(),
                usage_measured: false,
            })
        })
    }

    /// Maximum wall-clock timeout budget for streaming delta delivery on this provider.
    fn stream_timeout(&self) -> Duration {
        Duration::from_secs(30)
    }

    /// Executes a streaming completion, emitting incremental [`StreamDelta`]s onto `delta_tx` as
    /// tokens arrive from upstream while returning the complete assembled [`ProviderCompletion`].
    ///
    /// Defaults to delegating to [`Self::complete_with_options`] and forwarding the full output as
    /// deltas so custom provider implementations remain source-compatible.
    fn complete_streaming<'a>(
        &'a self,
        target: &'a RouteTarget,
        request: &'a ChatRequest,
        options: &'a CompletionOptions,
        delta_tx: mpsc::Sender<StreamDelta>,
    ) -> ProviderFuture<'a, ProviderCompletion> {
        Box::pin(async move {
            let comp = self.complete_with_options(target, request, options).await?;
            if !comp.response.content.is_empty() {
                let _ = delta_tx
                    .send(StreamDelta::Text(comp.response.content.clone()))
                    .await;
            }
            for call in &comp.tool_calls {
                let _ = delta_tx.send(StreamDelta::ToolCall(call.clone())).await;
            }
            Ok(comp)
        })
    }
}

/// Per-route attempt outcome recorded during fallback dispatch for circuit-breaker and latency tracking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RouteAttemptTelemetry {
    /// Route identifier attempted.
    pub route_id: String,
    /// Wall-clock latency of this attempt in microseconds.
    pub latency_us: u64,
    /// `true` when this route returned a successful completion.
    pub succeeded: bool,
    /// `true` when the attempt failed with a transient/retryable error that counts toward circuit trips.
    pub retryable_failure: bool,
    /// `true` when a registered provider was actually dispatched (as opposed to an unregistered
    /// provider lookup error that made zero upstream calls).
    pub dispatched_provider: bool,
    /// `true` when the attempt failed after dispatch with ambiguous/indeterminate upstream spend.
    pub indeterminate_spend: bool,
    /// `true` when the attempt is proven to have failed before reaching any upstream provider
    /// (unregistered provider or pre-dispatch TCP connection refusal).
    pub proven_pre_dispatch: bool,
}

/// Registry dispatching routed requests to named [`ModelProvider`] adapters.
#[derive(Clone, Default)]
pub struct ProviderRegistry {
    providers: BTreeMap<String, Arc<dyn ModelProvider>>,
}

impl ProviderRegistry {
    /// Creates an empty provider registry.
    pub fn new() -> Self {
        Self::default()
    }

    /// Registers a provider adapter under its [`ModelProvider::name`].
    pub fn register(&mut self, provider: Arc<dyn ModelProvider>) {
        self.providers.insert(provider.name().to_owned(), provider);
    }

    /// Looks up a registered provider by name.
    pub fn get(&self, name: &str) -> Option<&Arc<dyn ModelProvider>> {
        self.providers.get(name)
    }

    /// Returns the trust-boundary [`wolves::Reach`] of `name`, failing closed to
    /// [`wolves::Reach::External`] when `name` is not registered.
    pub fn provider_reach(&self, name: &str) -> wolves::Reach {
        self.providers
            .get(name)
            .map_or(wolves::Reach::External, |provider| provider.reach())
    }

    /// Completes `request` on `primary`, falling through `fallbacks` on retryable errors.
    pub async fn complete_with_fallback(
        &self,
        primary: &RouteTarget,
        fallbacks: &[RouteTarget],
        request: &ChatRequest,
    ) -> Result<(RouteTarget, ChatResponse), ProviderError> {
        let (target, completion) = self
            .complete_with_fallback_options(
                primary,
                fallbacks,
                request,
                &CompletionOptions::default(),
            )
            .await?;
        Ok((target, completion.response))
    }

    /// Completes `request` with [`CompletionOptions`] on `primary`, falling through `fallbacks`
    /// on retryable errors.
    pub async fn complete_with_fallback_options(
        &self,
        primary: &RouteTarget,
        fallbacks: &[RouteTarget],
        request: &ChatRequest,
        options: &CompletionOptions,
    ) -> Result<(RouteTarget, ProviderCompletion), ProviderError> {
        self.complete_with_fallback_options_traced(primary, fallbacks, request, options)
            .await
            .0
    }

    /// Completes `request` with [`CompletionOptions`] while returning per-candidate attempt telemetry.
    pub async fn complete_with_fallback_options_traced(
        &self,
        primary: &RouteTarget,
        fallbacks: &[RouteTarget],
        request: &ChatRequest,
        options: &CompletionOptions,
    ) -> (
        Result<(RouteTarget, ProviderCompletion), ProviderError>,
        Vec<RouteAttemptTelemetry>,
    ) {
        let mut last_err = None;
        let mut attempts = Vec::with_capacity(1 + fallbacks.len());
        for candidate in std::iter::once(primary).chain(fallbacks.iter()) {
            let started = Instant::now();
            let Some(provider) = self.get(candidate.provider.as_str()) else {
                attempts.push(RouteAttemptTelemetry {
                    route_id: candidate.route_id.as_str().to_owned(),
                    latency_us: started.elapsed().as_micros().min(u128::from(u64::MAX)) as u64,
                    succeeded: false,
                    retryable_failure: true,
                    dispatched_provider: false,
                    indeterminate_spend: false,
                    proven_pre_dispatch: true,
                });
                last_err = Some(ProviderError::UnknownProvider(
                    candidate.provider.as_str().to_owned(),
                ));
                continue;
            };
            match provider
                .complete_with_options(candidate, request, options)
                .await
            {
                Ok(resp) => {
                    attempts.push(RouteAttemptTelemetry {
                        route_id: candidate.route_id.as_str().to_owned(),
                        latency_us: started.elapsed().as_micros().min(u128::from(u64::MAX)) as u64,
                        succeeded: true,
                        retryable_failure: false,
                        dispatched_provider: true,
                        indeterminate_spend: false,
                        proven_pre_dispatch: false,
                    });
                    return (Ok((candidate.clone(), resp)), attempts);
                }
                Err(err) if err.is_retryable() => {
                    let pre_dispatch = err.is_proven_pre_dispatch();
                    attempts.push(RouteAttemptTelemetry {
                        route_id: candidate.route_id.as_str().to_owned(),
                        latency_us: started.elapsed().as_micros().min(u128::from(u64::MAX)) as u64,
                        succeeded: false,
                        retryable_failure: true,
                        dispatched_provider: !pre_dispatch,
                        indeterminate_spend: false,
                        proven_pre_dispatch: pre_dispatch,
                    });
                    last_err = Some(err);
                }
                Err(err) => {
                    let indeterminate = err.is_indeterminate_spend();
                    attempts.push(RouteAttemptTelemetry {
                        route_id: candidate.route_id.as_str().to_owned(),
                        latency_us: started.elapsed().as_micros().min(u128::from(u64::MAX)) as u64,
                        succeeded: false,
                        retryable_failure: indeterminate,
                        dispatched_provider: true,
                        indeterminate_spend: indeterminate,
                        proven_pre_dispatch: false,
                    });
                    return (Err(err), attempts);
                }
            }
        }
        (
            Err(last_err.unwrap_or_else(|| {
                ProviderError::UnknownProvider(primary.provider.as_str().to_owned())
            })),
            attempts,
        )
    }

    /// Streams `request` with [`CompletionOptions`] on `primary`, falling through `fallbacks`
    /// on retryable errors only when no delta has been emitted to `delta_tx` yet.
    pub async fn complete_with_fallback_streaming(
        &self,
        primary: &RouteTarget,
        fallbacks: &[RouteTarget],
        request: &ChatRequest,
        options: &CompletionOptions,
        delta_tx: mpsc::Sender<StreamDelta>,
    ) -> Result<(RouteTarget, ProviderCompletion), ProviderError> {
        self.complete_with_fallback_streaming_traced(primary, fallbacks, request, options, delta_tx)
            .await
            .0
    }

    /// Streams `request` with [`CompletionOptions`] while returning per-candidate attempt telemetry.
    pub async fn complete_with_fallback_streaming_traced(
        &self,
        primary: &RouteTarget,
        fallbacks: &[RouteTarget],
        request: &ChatRequest,
        options: &CompletionOptions,
        delta_tx: mpsc::Sender<StreamDelta>,
    ) -> (
        Result<(RouteTarget, ProviderCompletion), ProviderError>,
        Vec<RouteAttemptTelemetry>,
    ) {
        let mut last_err = None;
        let mut attempts = Vec::with_capacity(1 + fallbacks.len());
        for candidate in std::iter::once(primary).chain(fallbacks.iter()) {
            let started = Instant::now();
            let Some(provider) = self.get(candidate.provider.as_str()) else {
                attempts.push(RouteAttemptTelemetry {
                    route_id: candidate.route_id.as_str().to_owned(),
                    latency_us: started.elapsed().as_micros().min(u128::from(u64::MAX)) as u64,
                    succeeded: false,
                    retryable_failure: true,
                    dispatched_provider: false,
                    indeterminate_spend: false,
                    proven_pre_dispatch: true,
                });
                last_err = Some(ProviderError::UnknownProvider(
                    candidate.provider.as_str().to_owned(),
                ));
                continue;
            };
            let attempt_deadline = tokio::time::Instant::now() + provider.stream_timeout();
            let emitted_any = Arc::new(AtomicBool::new(false));
            let emitted_flag = Arc::clone(&emitted_any);
            let (cand_tx, mut cand_rx) = mpsc::channel::<StreamDelta>(32);
            let (stop_tx, mut stop_rx) = tokio::sync::oneshot::channel::<()>();
            let fwd_tx = delta_tx.clone();
            let mut forwarder = tokio::spawn(async move {
                loop {
                    let delta = tokio::select! {
                        biased;
                        maybe = cand_rx.recv() => match maybe {
                            Some(d) => d,
                            None => return true,
                        },
                        _ = &mut stop_rx => {
                            if cand_rx.try_recv().is_ok() {
                                emitted_flag.store(true, Ordering::SeqCst);
                            }
                            return false;
                        }
                    };
                    emitted_flag.store(true, Ordering::SeqCst);
                    tokio::select! {
                        biased;
                        _ = &mut stop_rx => return false,
                        sent = tokio::time::timeout_at(attempt_deadline, fwd_tx.send(delta)) => {
                            match sent {
                                Ok(Ok(())) => {}
                                Ok(Err(_)) | Err(_) => return false,
                            }
                        }
                    }
                }
            });
            let mut result = provider
                .complete_streaming(candidate, request, options, cand_tx)
                .await;
            if result.is_err() {
                // Signal `forwarder` to stop blocking on `fwd_tx` while still observing whether
                // any delta was buffered in `cand_rx` before the provider returned `Err`.
                let _ = stop_tx.send(());
                let _ = forwarder.await;
            } else {
                // Keep `stop_tx` alive while awaiting `forwarder` so dropping it does not
                // prematurely resolve `stop_rx` and cancel draining buffered deltas.
                let delivery_failed =
                    match tokio::time::timeout_at(attempt_deadline, &mut forwarder).await {
                        Ok(Ok(true)) => false,
                        Ok(Ok(false)) | Ok(Err(_)) => true,
                        Err(_) => {
                            forwarder.abort();
                            let _ = forwarder.await;
                            true
                        }
                    };
                drop(stop_tx);
                if delivery_failed && let Ok(resp) = result {
                    result = Err(ProviderError::StreamDeliveryFailed {
                        provider: candidate.provider.as_str().to_owned(),
                        detail:
                            "streaming consumer stalled or closed while forwarding buffered SSE deltas"
                                .to_owned(),
                        usage: resp.response.usage,
                        usage_measured: resp.usage_measured,
                    });
                }
            }
            let latency_us = started.elapsed().as_micros().min(u128::from(u64::MAX)) as u64;
            match result {
                Ok(resp) => {
                    attempts.push(RouteAttemptTelemetry {
                        route_id: candidate.route_id.as_str().to_owned(),
                        latency_us,
                        succeeded: true,
                        retryable_failure: false,
                        dispatched_provider: true,
                        indeterminate_spend: false,
                        proven_pre_dispatch: false,
                    });
                    return (Ok((candidate.clone(), resp)), attempts);
                }
                Err(err) if err.is_retryable() && !emitted_any.load(Ordering::SeqCst) => {
                    let pre_dispatch = err.is_proven_pre_dispatch();
                    attempts.push(RouteAttemptTelemetry {
                        route_id: candidate.route_id.as_str().to_owned(),
                        latency_us,
                        succeeded: false,
                        retryable_failure: true,
                        dispatched_provider: !pre_dispatch,
                        indeterminate_spend: false,
                        proven_pre_dispatch: pre_dispatch,
                    });
                    last_err = Some(err);
                }
                Err(err) => {
                    if matches!(err, ProviderError::StreamDeliveryFailed { .. }) {
                        attempts.push(RouteAttemptTelemetry {
                            route_id: candidate.route_id.as_str().to_owned(),
                            latency_us,
                            succeeded: false,
                            retryable_failure: false,
                            dispatched_provider: true,
                            indeterminate_spend: err.is_indeterminate_spend(),
                            proven_pre_dispatch: false,
                        });
                        return (Err(err), attempts);
                    }
                    let emitted = emitted_any.load(Ordering::SeqCst);
                    let indeterminate = err.is_indeterminate_spend() || emitted;
                    attempts.push(RouteAttemptTelemetry {
                        route_id: candidate.route_id.as_str().to_owned(),
                        latency_us,
                        succeeded: false,
                        retryable_failure: err.is_retryable() || indeterminate,
                        dispatched_provider: true,
                        indeterminate_spend: indeterminate,
                        proven_pre_dispatch: false,
                    });
                    // Convert any failure after emitted partial output to `IndeterminateSpend` so
                    // callers of `complete_with_fallback_streaming` never observe `is_retryable() == true`
                    // after receiving partial deltas.
                    let final_err = if emitted && !err.is_indeterminate_spend() {
                        ProviderError::IndeterminateSpend {
                            provider: candidate.provider.as_str().to_owned(),
                            detail: format!(
                                "streaming provider failed after emitting partial output: {err}"
                            ),
                        }
                    } else {
                        err
                    };
                    return (Err(final_err), attempts);
                }
            }
        }
        (
            Err(last_err.unwrap_or_else(|| {
                ProviderError::UnknownProvider(primary.provider.as_str().to_owned())
            })),
            attempts,
        )
    }
}

pub(super) fn is_sse_response(resp: &reqwest::Response) -> bool {
    resp.headers()
        .get(CONTENT_TYPE)
        .and_then(|v| v.to_str().ok())
        .is_some_and(|ct| ct.to_ascii_lowercase().contains("text/event-stream"))
}

pub(super) async fn emit_completion_deltas(
    comp: &ProviderCompletion,
    delta_tx: &mpsc::Sender<StreamDelta>,
    deadline: tokio::time::Instant,
    provider_name: &str,
) -> Result<(), ProviderError> {
    if !comp.response.content.is_empty() {
        match tokio::time::timeout_at(
            deadline,
            delta_tx.send(StreamDelta::Text(comp.response.content.clone())),
        )
        .await
        {
            Ok(Ok(())) => {}
            Ok(Err(_)) => {
                return Err(ProviderError::StreamDeliveryFailed {
                    provider: provider_name.to_owned(),
                    detail:
                        "streaming consumer closed before fallback completion deltas were delivered"
                            .to_owned(),
                    usage: comp.response.usage,
                    usage_measured: comp.usage_measured,
                });
            }
            Err(_) => {
                return Err(ProviderError::StreamDeliveryFailed {
                    provider: provider_name.to_owned(),
                    detail: "timed out delivering fallback completion deltas to streaming consumer"
                        .to_owned(),
                    usage: comp.response.usage,
                    usage_measured: comp.usage_measured,
                });
            }
        }
    }
    for call in &comp.tool_calls {
        match tokio::time::timeout_at(deadline, delta_tx.send(StreamDelta::ToolCall(call.clone())))
            .await
        {
            Ok(Ok(())) => {}
            Ok(Err(_)) => {
                return Err(ProviderError::StreamDeliveryFailed {
                    provider: provider_name.to_owned(),
                    detail:
                        "streaming consumer closed before fallback tool call deltas were delivered"
                            .to_owned(),
                    usage: comp.response.usage,
                    usage_measured: comp.usage_measured,
                });
            }
            Err(_) => {
                return Err(ProviderError::StreamDeliveryFailed {
                    provider: provider_name.to_owned(),
                    detail: "timed out delivering fallback tool call deltas to streaming consumer"
                        .to_owned(),
                    usage: comp.response.usage,
                    usage_measured: comp.usage_measured,
                });
            }
        }
    }
    Ok(())
}

async fn flush_sse_deltas(
    delta_tx: Option<&mpsc::Sender<StreamDelta>>,
    pending_deltas: &mut Vec<StreamDelta>,
    deadline: tokio::time::Instant,
    provider_name: &str,
) -> Result<(), ProviderError> {
    if let Some(tx) = delta_tx {
        for delta in pending_deltas.drain(..) {
            match tokio::time::timeout_at(deadline, tx.send(delta)).await {
                Ok(Ok(())) => {}
                Ok(Err(_)) => {
                    return Err(ProviderError::IndeterminateSpend {
                        provider: provider_name.to_owned(),
                        detail: "streaming consumer closed before upstream SSE stream completed"
                            .to_owned(),
                    });
                }
                Err(_) => {
                    return Err(ProviderError::IndeterminateSpend {
                        provider: provider_name.to_owned(),
                        detail: "timed out forwarding upstream SSE delta to streaming consumer"
                            .to_owned(),
                    });
                }
            }
        }
    } else {
        pending_deltas.clear();
    }
    Ok(())
}

pub(super) async fn read_bounded_sse_events<F>(
    mut http_resp: reqwest::Response,
    deadline: tokio::time::Instant,
    max_response_bytes: usize,
    provider_name: &str,
    delta_tx: Option<&mpsc::Sender<StreamDelta>>,
    mut on_event: F,
) -> Result<(), ProviderError>
where
    F: FnMut(&str, &str, &mut Vec<StreamDelta>) -> Result<(), ProviderError>,
{
    const MAX_SSE_LINE_BYTES: usize = 64 * 1024;
    let status = http_resp.status();
    if !status.is_success() {
        return Err(classify_non_success_upstream_response(
            http_resp,
            deadline,
            max_response_bytes,
            provider_name,
        )
        .await);
    }

    let mut total_bytes: usize = 0;
    let mut pending: Vec<u8> = Vec::new();
    let mut current_event = String::new();
    let mut data_lines: Vec<String> = Vec::new();
    let mut pending_deltas: Vec<StreamDelta> = Vec::new();

    loop {
        let next_chunk = tokio::time::timeout_at(deadline, http_resp.chunk())
            .await
            .map_err(|_| ProviderError::IndeterminateSpend {
                provider: provider_name.to_owned(),
                detail: "timed out reading upstream SSE stream".to_owned(),
            })?
            .map_err(|err| ProviderError::IndeterminateSpend {
                provider: provider_name.to_owned(),
                detail: format!("upstream SSE read error: {}", err.without_url()),
            })?;
        let Some(chunk) = next_chunk else {
            break;
        };
        total_bytes = total_bytes.saturating_add(chunk.len());
        if total_bytes > max_response_bytes {
            return Err(ProviderError::IndeterminateSpend {
                provider: provider_name.to_owned(),
                detail: format!("upstream SSE stream exceeded {max_response_bytes} byte limit"),
            });
        }
        let mut slice = chunk.as_ref();
        while !slice.is_empty() {
            if let Some(nl) = slice.iter().position(|&b| b == b'\n') {
                let prefix = &slice[..nl];
                if pending.len().saturating_add(prefix.len()) > MAX_SSE_LINE_BYTES {
                    return Err(ProviderError::IndeterminateSpend {
                        provider: provider_name.to_owned(),
                        detail: "upstream SSE line exceeded 64 KiB cap".to_owned(),
                    });
                }
                pending.extend_from_slice(prefix);
                let trimmed = pending.strip_suffix(b"\r").unwrap_or(&pending);
                let line = String::from_utf8_lossy(trimmed);
                if let Some(ev) = line.strip_prefix("event:") {
                    current_event = ev.trim().to_owned();
                } else if let Some(data) = line.strip_prefix("data:") {
                    let piece = data.strip_prefix(' ').unwrap_or(data);
                    data_lines.push(piece.to_owned());
                } else if line.is_empty() {
                    if !data_lines.is_empty() {
                        let joined = data_lines.join("\n");
                        on_event(&current_event, &joined, &mut pending_deltas)?;
                        data_lines.clear();
                        flush_sse_deltas(delta_tx, &mut pending_deltas, deadline, provider_name)
                            .await?;
                    } else if current_event.eq_ignore_ascii_case("error") {
                        on_event(&current_event, "", &mut pending_deltas)?;
                        flush_sse_deltas(delta_tx, &mut pending_deltas, deadline, provider_name)
                            .await?;
                    }
                    current_event.clear();
                }
                pending.clear();
                slice = &slice[nl + 1..];
            } else {
                if pending.len().saturating_add(slice.len()) > MAX_SSE_LINE_BYTES {
                    return Err(ProviderError::IndeterminateSpend {
                        provider: provider_name.to_owned(),
                        detail: "upstream SSE line exceeded 64 KiB cap".to_owned(),
                    });
                }
                pending.extend_from_slice(slice);
                break;
            }
        }
    }
    let mut trailing_done = false;
    if !pending.is_empty() {
        let trailing = pending.strip_suffix(b"\r").unwrap_or(&pending);
        let trailing_str = String::from_utf8_lossy(trailing);
        let trimmed_trailing = trailing_str.trim();
        let is_done = matches!(trimmed_trailing, "data: [DONE]" | "data:[DONE]");
        let benign = trimmed_trailing.is_empty() || trimmed_trailing.starts_with(':') || is_done;
        if !benign {
            return Err(ProviderError::IndeterminateSpend {
                provider: provider_name.to_owned(),
                detail: "upstream SSE stream truncated mid-line at EOF".to_owned(),
            });
        }
        trailing_done = is_done;
    }
    if !data_lines.is_empty() {
        let joined = data_lines.join("\n");
        on_event(&current_event, &joined, &mut pending_deltas)?;
        flush_sse_deltas(delta_tx, &mut pending_deltas, deadline, provider_name).await?;
    } else if current_event.eq_ignore_ascii_case("error") {
        on_event(&current_event, "", &mut pending_deltas)?;
        flush_sse_deltas(delta_tx, &mut pending_deltas, deadline, provider_name).await?;
    }
    if trailing_done {
        on_event("", "[DONE]", &mut pending_deltas)?;
        flush_sse_deltas(delta_tx, &mut pending_deltas, deadline, provider_name).await?;
    }
    Ok(())
}

pub(super) fn validate_http_or_https_uri(uri: &Uri, provider: &str) -> Result<(), ProviderError> {
    if !matches!(uri.scheme_str(), Some("http" | "https")) || uri.authority().is_none() {
        return Err(ProviderError::Rejected {
            provider: provider.to_owned(),
            detail: "provider requires an http:// or https:// URI with explicit host".into(),
        });
    }
    Ok(())
}

pub(super) fn validate_common_bounds(
    provider: &str,
    timeout: Duration,
    max_response_bytes: usize,
) -> Result<(), ProviderError> {
    if timeout.is_zero() {
        return Err(ProviderError::Rejected {
            provider: provider.to_owned(),
            detail: "provider requires a non-zero timeout".into(),
        });
    }
    if max_response_bytes == 0 {
        return Err(ProviderError::Rejected {
            provider: provider.to_owned(),
            detail: "provider requires max_response_bytes > 0".into(),
        });
    }
    Ok(())
}

pub(super) fn build_no_redirect_client(provider: &str) -> Result<reqwest::Client, ProviderError> {
    reqwest::Client::builder()
        .redirect(reqwest::redirect::Policy::none())
        .no_proxy()
        .build()
        .map_err(|err| ProviderError::Rejected {
            provider: provider.to_owned(),
            detail: format!("failed to construct HTTP/TLS client: {err}"),
        })
}

pub(super) async fn read_bounded_upstream_response(
    mut http_resp: reqwest::Response,
    deadline: tokio::time::Instant,
    max_response_bytes: usize,
    provider_name: &str,
) -> Result<Vec<u8>, ProviderError> {
    let status = http_resp.status();
    if !status.is_success() {
        return Err(classify_non_success_upstream_response(
            http_resp,
            deadline,
            max_response_bytes,
            provider_name,
        )
        .await);
    }
    if let Some(content_len) = http_resp.content_length()
        && content_len > max_response_bytes as u64
    {
        return Err(ProviderError::IndeterminateSpend {
            provider: provider_name.to_owned(),
            detail: format!(
                "upstream response content-length {content_len} exceeds {max_response_bytes} byte limit"
            ),
        });
    }
    let mut bytes = Vec::new();
    loop {
        let next_chunk = tokio::time::timeout_at(deadline, http_resp.chunk())
            .await
            .map_err(|_| ProviderError::IndeterminateSpend {
                provider: provider_name.to_owned(),
                detail: "timed out reading upstream response body".to_owned(),
            })?
            .map_err(|err| ProviderError::IndeterminateSpend {
                provider: provider_name.to_owned(),
                detail: format!("upstream body read error: {}", err.without_url()),
            })?;
        let Some(chunk) = next_chunk else {
            break;
        };
        if bytes.len().saturating_add(chunk.len()) > max_response_bytes {
            return Err(ProviderError::IndeterminateSpend {
                provider: provider_name.to_owned(),
                detail: format!("upstream body exceeded {max_response_bytes} byte limit"),
            });
        }
        bytes.extend_from_slice(&chunk);
    }
    Ok(bytes)
}

/// Reads a bounded error body from a non-2xx upstream HTTP response and honors structured
/// Lupum / OpenAI non-retryable or post-dispatch billing envelopes before falling back to
/// status-based retry classification.
async fn classify_non_success_upstream_response(
    mut http_resp: reqwest::Response,
    deadline: tokio::time::Instant,
    max_response_bytes: usize,
    provider_name: &str,
) -> ProviderError {
    const MAX_ERROR_BODY_BYTES: usize = 64 * 1024;

    let status = http_resp.status();
    let content_type_mime = http_resp
        .headers()
        .get(reqwest::header::CONTENT_TYPE)
        .and_then(|v| v.to_str().ok())
        .map(|ct| {
            ct.split(';')
                .next()
                .unwrap_or("")
                .trim()
                .to_ascii_lowercase()
        });
    let content_type_is_json = content_type_mime
        .as_deref()
        .is_some_and(|mime| mime == "application/json" || mime.ends_with("+json"));
    let content_type_is_sse = content_type_mime
        .as_deref()
        .is_some_and(|mime| mime == "text/event-stream");
    let cap = max_response_bytes.min(MAX_ERROR_BODY_BYTES);
    let mut body = Vec::new();
    let mut body_read_incomplete = http_resp
        .content_length()
        .is_some_and(|len| len > cap as u64);
    let mut body_read_transport_err = false;
    if !body_read_incomplete {
        loop {
            match tokio::time::timeout_at(deadline, http_resp.chunk()).await {
                Ok(Ok(Some(chunk))) => {
                    if body.len().saturating_add(chunk.len()) > cap {
                        body_read_incomplete = true;
                        break;
                    }
                    body.extend_from_slice(&chunk);
                }
                Ok(Ok(None)) => break,
                _ => {
                    body_read_incomplete = true;
                    body_read_transport_err = true;
                    break;
                }
            }
        }
    }
    let retryable_status = status == StatusCode::TOO_MANY_REQUESTS || status.is_server_error();
    let looks_like_sse = content_type_is_sse || looks_like_sse_payload(&body);
    if looks_like_sse {
        // A non-success SSE response (or SSE-framed error body) can carry partial stream frames,
        // usage counters, billing receipts, or `retryable: false` vetoes; fail closed instead of
        // treating it as a retryable `Transient` status.
        if retryable_status
            || body_read_incomplete
            || sse_body_has_billing_or_ambiguous_evidence(&body)
        {
            return ProviderError::IndeterminateSpend {
                provider: provider_name.to_owned(),
                detail: format!("upstream returned non-success HTTP {status} SSE response"),
            };
        }
        return ProviderError::Rejected {
            provider: provider_name.to_owned(),
            detail: format!("upstream returned non-success HTTP {status} SSE response"),
        };
    }
    if !body_read_incomplete && !body.is_empty() {
        match parse_json_slice_checking_decision_duplicates(&body) {
            Ok((_, flags)) if flags.any() => {
                // Ambiguous duplicate decision-bearing or usage fields (e.g. duplicate `"error"`,
                // `"retryable"`, `"billed"`, `"unsettled"`, `"code"`, `"usage"`, `"usageMetadata"`,
                // `"message"`, or token counters) can conceal a billing receipt or non-retryable
                // veto; always fail closed.
                return ProviderError::IndeterminateSpend {
                    provider: provider_name.to_owned(),
                    detail: format!(
                        "upstream returned HTTP {status} with ambiguous duplicate error or usage fields"
                    ),
                };
            }
            Ok((val, _)) => {
                if let Some(err) = classify_http_error_json(provider_name, status, &val) {
                    return err;
                }
            }
            Err(_) => {
                let first_non_ws = body.iter().copied().find(|b| !b.is_ascii_whitespace());
                let looks_like_json =
                    content_type_is_json || matches!(first_non_ws, Some(b'{' | b'['));
                if looks_like_json {
                    // Truncated or malformed declared JSON on ANY non-success status (including
                    // HTTP 409 `billed_dispatch_failed`) could conceal a post-dispatch billing
                    // receipt; fail closed instead of classifying as a clean rejection or retry.
                    return ProviderError::IndeterminateSpend {
                        provider: provider_name.to_owned(),
                        detail: format!(
                            "upstream returned HTTP {status} with malformed JSON error body"
                        ),
                    };
                }
            }
        }
    }
    if body_read_incomplete {
        let first_non_ws = body.iter().copied().find(|b| !b.is_ascii_whitespace());
        let may_conceal_receipt = retryable_status
            || status == StatusCode::CONFLICT
            || content_type_is_json
            || body_read_transport_err
            || matches!(first_non_ws, Some(b'{' | b'['));
        if may_conceal_receipt {
            // An interrupted, timed-out, or over-limit error body on 429/5xx, HTTP 409
            // (`billed_dispatch_failed`), or declared JSON could conceal a post-dispatch billing
            // receipt; fail closed as `IndeterminateSpend`.
            return ProviderError::IndeterminateSpend {
                provider: provider_name.to_owned(),
                detail: format!(
                    "upstream returned HTTP {status} with unreadable or oversized error body"
                ),
            };
        }
    }
    if retryable_status {
        ProviderError::Transient {
            provider: provider_name.to_owned(),
            detail: format!("upstream returned retryable HTTP {status}"),
        }
    } else {
        ProviderError::Rejected {
            provider: provider_name.to_owned(),
            detail: format!("upstream returned HTTP {status}"),
        }
    }
}

fn looks_like_sse_payload(body: &[u8]) -> bool {
    let Ok(text) = std::str::from_utf8(body) else {
        return false;
    };
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        return trimmed.starts_with("data:")
            || trimmed.starts_with("event:")
            || trimmed.starts_with("id:")
            || trimmed.starts_with("retry:")
            || trimmed.starts_with(':');
    }
    false
}

fn sse_body_has_billing_or_ambiguous_evidence(body: &[u8]) -> bool {
    let Ok(text) = std::str::from_utf8(body) else {
        return true;
    };
    let mut data_lines: Vec<&str> = Vec::new();
    let mut saw_any_event = false;
    let mut check_event = |lines: &mut Vec<&str>| -> bool {
        if lines.is_empty() {
            return false;
        }
        let joined = lines.join("\n");
        lines.clear();
        let trimmed = joined.trim();
        if trimmed.is_empty() || trimmed == "[DONE]" {
            return false;
        }
        saw_any_event = true;
        match parse_json_str_checking_decision_duplicates(trimmed) {
            Ok((_, flags)) if flags.any() => true,
            Ok((val, _)) => {
                has_any_billing_evidence_in_json(&val) || has_output_or_tool_evidence_in_json(&val)
            }
            Err(_) => true,
        }
    };
    for raw_line in text.lines() {
        let line = raw_line.trim_end_matches('\r');
        if line.is_empty() {
            if check_event(&mut data_lines) {
                return true;
            }
        } else if let Some(rest) = line.strip_prefix("data:") {
            data_lines.push(rest.strip_prefix(' ').unwrap_or(rest));
        }
    }
    if check_event(&mut data_lines) {
        return true;
    }
    !saw_any_event
}

fn match_billing_error_code(code: &str) -> Option<&'static str> {
    match code {
        "billed_dispatch_failed" => Some("billed_dispatch_failed"),
        "unmeasured_dispatch_failed" => Some("unmeasured_dispatch_failed"),
        "unsettled_dispatch" => Some("unsettled_dispatch"),
        "batch_partial_failure" => Some("batch_partial_failure"),
        "autopilot_partial_failure" => Some("autopilot_partial_failure"),
        _ => None,
    }
}

fn is_billing_error_code(code: &str) -> bool {
    match_billing_error_code(code).is_some()
}

fn has_billing_receipt_fields(obj: &serde_json::Value) -> bool {
    obj.get("billed").is_some()
        || obj.get("unsettled").is_some()
        || obj.get("partial_batch").is_some()
        || obj.get("partial_run").is_some()
}

/// Inspects a JSON error/SSE envelope for provider-specific token usage containers (`usage`,
/// `usageMetadata`, or `message.usage`). Returns `true` if any usage container reports a nonzero
/// token counter OR carries malformed/ambiguous non-null billing evidence.
pub(super) fn has_usage_evidence_in_json(obj: &serde_json::Value) -> bool {
    const USAGE_COUNTER_KEYS: &[&str] = &[
        "prompt_tokens",
        "completion_tokens",
        "total_tokens",
        "input_tokens",
        "output_tokens",
        "cache_creation_input_tokens",
        "cache_read_input_tokens",
        "promptTokenCount",
        "candidatesTokenCount",
        "thoughtsTokenCount",
        "toolUsePromptTokenCount",
        "cachedContentTokenCount",
        "totalTokenCount",
    ];

    let check_usage_val = |u: &serde_json::Value| -> bool {
        if u.is_null() {
            return false;
        }
        let Some(map) = u.as_object() else {
            // Non-null, non-object usage container is ambiguous billing evidence -> fail closed.
            return true;
        };
        for key in USAGE_COUNTER_KEYS {
            if let Some(v) = map.get(*key) {
                if v.is_null() {
                    continue;
                }
                if let Some(n) = v.as_u64() {
                    if n > 0 {
                        return true;
                    }
                } else {
                    // Negative, float, or non-numeric counter is ambiguous -> fail closed.
                    return true;
                }
            }
        }
        false
    };

    obj.get("usage").is_some_and(check_usage_val)
        || obj.get("usageMetadata").is_some_and(check_usage_val)
        || obj
            .get("message")
            .and_then(|m| m.get("usage"))
            .is_some_and(check_usage_val)
}

/// Returns `true` if a parsed JSON value (at root, under a nested `"error"` object, or inside a
/// JSON array up to bounded depth) carries any billing/spend evidence: usage containers with
/// nonzero/malformed counters, billing receipt fields (`billed`, `unsettled`, `partial_batch`,
/// `partial_run`), or closed-set billing error codes.
pub(super) fn has_any_billing_evidence_in_json(val: &serde_json::Value) -> bool {
    has_any_billing_evidence_in_json_depth(val, 0)
}

fn has_any_billing_evidence_in_json_depth(val: &serde_json::Value, depth: usize) -> bool {
    if depth >= MAX_JSON_ERROR_DEPTH {
        return true;
    }
    if let Some(arr) = val.as_array() {
        return arr
            .iter()
            .any(|elem| has_any_billing_evidence_in_json_depth(elem, depth + 1));
    }
    let Some(obj) = val.as_object() else {
        return false;
    };
    if has_usage_evidence_in_json(val) || has_billing_receipt_fields(val) {
        return true;
    }
    for key in ["code", "error", "type"] {
        if let Some(s) = obj.get(key).and_then(serde_json::Value::as_str)
            && is_billing_error_code(s)
        {
            return true;
        }
    }
    for child_key in ["error", "errors", "cause", "details"] {
        if let Some(child) = obj.get(child_key)
            && (child.is_object() || child.is_array())
            && has_any_billing_evidence_in_json_depth(child, depth + 1)
        {
            return true;
        }
    }
    false
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RetryableSignal {
    /// Either outer or nested envelope explicitly set `retryable: false` (or carried a malformed
    /// non-boolean `retryable` value), vetoing automatic fallback/retry.
    ExplicitFalse,
    /// At least one level explicitly set `retryable: true` and neither level vetoed it.
    ExplicitTrue,
    /// Neither level carried a non-null `retryable` field.
    Unspecified,
}

/// Returns `true` if a parsed JSON payload (at root, inside a nested `"error"` object, or inside
/// a JSON array up to bounded depth) contains model output or tool-call evidence across OpenAI
/// (`choices`), Anthropic (`delta`/`content_block`/`content`), or Gemini (`candidates`) schemas.
/// Used to fail closed as `IndeterminateSpend` on mixed error events carrying output deltas.
pub(super) fn has_output_or_tool_evidence_in_json(val: &serde_json::Value) -> bool {
    has_output_or_tool_evidence_in_json_depth(val, 0)
}

fn has_output_or_tool_evidence_in_json_depth(val: &serde_json::Value, depth: usize) -> bool {
    const MAX_JSON_INSPECT_DEPTH: usize = 8;
    if let Some(arr) = val.as_array() {
        if depth >= MAX_JSON_INSPECT_DEPTH {
            return true;
        }
        return arr
            .iter()
            .any(|elem| has_output_or_tool_evidence_in_json_depth(elem, depth + 1));
    }
    if !val.is_object() {
        return false;
    }
    if let Some(nested) = val.get("error").filter(|v| v.is_object())
        && depth < MAX_JSON_INSPECT_DEPTH
        && has_output_or_tool_evidence_in_json_depth(nested, depth + 1)
    {
        return true;
    }
    if let Some(choices) = val.get("choices").and_then(serde_json::Value::as_array) {
        for choice in choices {
            if choice
                .get("finish_reason")
                .is_some_and(|v| !v.is_null() && v.as_str().is_none_or(|s| !s.is_empty()))
            {
                return true;
            }
            for container in [choice.get("delta"), choice.get("message")]
                .into_iter()
                .flatten()
            {
                if container
                    .get("content")
                    .and_then(serde_json::Value::as_str)
                    .is_some_and(|s| !s.is_empty())
                {
                    return true;
                }
                if container
                    .get("tool_calls")
                    .and_then(serde_json::Value::as_array)
                    .is_some_and(|arr| !arr.is_empty())
                {
                    return true;
                }
            }
        }
    }
    if let Some(delta) = val.get("delta") {
        if delta
            .get("text")
            .and_then(serde_json::Value::as_str)
            .is_some_and(|s| !s.is_empty())
        {
            return true;
        }
        if delta
            .get("partial_json")
            .and_then(serde_json::Value::as_str)
            .is_some_and(|s| !s.is_empty())
        {
            return true;
        }
        if delta
            .get("stop_reason")
            .is_some_and(|v| !v.is_null() && v.as_str().is_none_or(|s| !s.is_empty()))
        {
            return true;
        }
    }
    if val.get("content_block").is_some_and(|v| !v.is_null()) {
        return true;
    }
    if let Some(content) = val.get("content")
        && (content.as_str().is_some_and(|s| !s.is_empty())
            || content.as_array().is_some_and(|arr| !arr.is_empty()))
    {
        return true;
    }
    if let Some(cands) = val.get("candidates").and_then(serde_json::Value::as_array) {
        for cand in cands {
            if cand
                .get("finishReason")
                .is_some_and(|v| !v.is_null() && v.as_str().is_none_or(|s| !s.is_empty()))
            {
                return true;
            }
            if let Some(parts) = cand
                .get("content")
                .and_then(|c| c.get("parts"))
                .and_then(serde_json::Value::as_array)
            {
                for part in parts {
                    if part
                        .get("text")
                        .and_then(serde_json::Value::as_str)
                        .is_some_and(|s| !s.is_empty())
                        || part.get("functionCall").is_some_and(|v| !v.is_null())
                    {
                        return true;
                    }
                }
            }
        }
    }
    false
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ErrorEnvelopeEvidence {
    has_billing_or_output_evidence: bool,
    billing_code: Option<&'static str>,
    has_error_structure: bool,
    retryable: RetryableSignal,
    depth_exceeded: bool,
}

impl Default for ErrorEnvelopeEvidence {
    fn default() -> Self {
        Self {
            has_billing_or_output_evidence: false,
            billing_code: None,
            has_error_structure: false,
            retryable: RetryableSignal::Unspecified,
            depth_exceeded: false,
        }
    }
}

impl ErrorEnvelopeEvidence {
    fn merge_retryable(&mut self, signal: RetryableSignal) {
        match (self.retryable, signal) {
            (RetryableSignal::ExplicitFalse, _) | (_, RetryableSignal::ExplicitFalse) => {
                self.retryable = RetryableSignal::ExplicitFalse;
            }
            (RetryableSignal::Unspecified, RetryableSignal::ExplicitTrue) => {
                self.retryable = RetryableSignal::ExplicitTrue;
            }
            _ => {}
        }
    }
}

const MAX_JSON_ERROR_DEPTH: usize = 8;

/// Depth-bounded traversal across nested JSON error envelopes (`error`, `errors`, `cause`,
/// `details`) and JSON arrays, ensuring billing evidence and `retryable: false` vetoes at ANY
/// nesting depth take precedence over status-based retries and failing closed on unsupported
/// nesting depth.
fn inspect_error_envelope(root: &serde_json::Value) -> ErrorEnvelopeEvidence {
    let mut ev = ErrorEnvelopeEvidence::default();
    inspect_error_envelope_depth(root, 0, &mut ev);
    ev
}

fn inspect_error_envelope_depth(
    val: &serde_json::Value,
    depth: usize,
    ev: &mut ErrorEnvelopeEvidence,
) {
    if depth >= MAX_JSON_ERROR_DEPTH {
        ev.depth_exceeded = true;
        ev.has_billing_or_output_evidence = true;
        return;
    }
    if let Some(arr) = val.as_array() {
        ev.has_error_structure = true;
        if arr.is_empty() {
            ev.depth_exceeded = true;
            return;
        }
        for elem in arr {
            if elem.is_object() || elem.is_array() {
                inspect_error_envelope_depth(elem, depth + 1, ev);
            } else {
                // Non-object element inside an error array is ambiguous -> fail closed.
                ev.depth_exceeded = true;
            }
        }
        return;
    }
    let Some(obj) = val.as_object() else {
        return;
    };

    if has_billing_receipt_fields(val)
        || has_usage_evidence_in_json(val)
        || has_output_or_tool_evidence_in_json(val)
    {
        ev.has_billing_or_output_evidence = true;
    }
    for key in ["code", "error", "type"] {
        if let Some(s) = obj.get(key).and_then(serde_json::Value::as_str)
            && let Some(matched) = match_billing_error_code(s)
        {
            ev.has_billing_or_output_evidence = true;
            if ev.billing_code.is_none() {
                ev.billing_code = Some(matched);
            }
        }
    }
    if let Some(raw_retryable) = obj.get("retryable")
        && !raw_retryable.is_null()
    {
        match raw_retryable.as_bool() {
            Some(true) => ev.merge_retryable(RetryableSignal::ExplicitTrue),
            Some(false) | None => ev.merge_retryable(RetryableSignal::ExplicitFalse),
        }
    }
    if obj.get("type").and_then(serde_json::Value::as_str) == Some("error")
        || obj.get("error").is_some_and(|v| !v.is_null())
        || obj.get("errors").is_some_and(|v| !v.is_null())
    {
        ev.has_error_structure = true;
    }
    for child_key in ["error", "errors", "cause", "details"] {
        if let Some(child) = obj.get(child_key)
            && (child.is_object() || child.is_array())
        {
            inspect_error_envelope_depth(child, depth + 1, ev);
        }
    }
}

fn classify_http_error_json(
    provider: &str,
    status: StatusCode,
    root: &serde_json::Value,
) -> Option<ProviderError> {
    let retryable_status = status == StatusCode::TOO_MANY_REQUESTS || status.is_server_error();
    if !root.is_object() && !root.is_array() {
        return None;
    }
    let ev = inspect_error_envelope(root);

    // Unsupported/empty/over-deep nesting fails closed on retryable statuses and whenever billing
    // evidence was observed.
    if ev.has_billing_or_output_evidence || ev.billing_code.is_some() {
        let detail = match ev.billing_code {
            Some(c) => format!("upstream returned HTTP {status} ({c})"),
            None => format!("upstream returned structured HTTP {status} error"),
        };
        return Some(ProviderError::IndeterminateSpend {
            provider: provider.to_owned(),
            detail,
        });
    }
    if ev.depth_exceeded {
        return if retryable_status {
            Some(ProviderError::IndeterminateSpend {
                provider: provider.to_owned(),
                detail: format!("upstream returned unsupported nested HTTP {status} JSON error"),
            })
        } else {
            Some(ProviderError::Rejected {
                provider: provider.to_owned(),
                detail: format!("upstream returned HTTP {status} JSON error"),
            })
        };
    }

    // Only treat the JSON body as a structured error envelope if it carries billing evidence,
    // an explicit/malformed `retryable` field, or a structured `error`/`errors` envelope.
    if !ev.has_error_structure && ev.retryable == RetryableSignal::Unspecified {
        return None;
    }

    // Never copy arbitrary upstream error prose or free-form error codes into caller-visible
    // diagnostics so opaque configured provider credentials echoed by a proxy cannot leak.
    let detail = format!("upstream returned structured HTTP {status} error");
    match ev.retryable {
        RetryableSignal::ExplicitFalse => Some(ProviderError::Rejected {
            provider: provider.to_owned(),
            detail,
        }),
        RetryableSignal::ExplicitTrue => Some(ProviderError::Transient {
            provider: provider.to_owned(),
            detail,
        }),
        RetryableSignal::Unspecified => {
            if retryable_status {
                Some(ProviderError::Transient {
                    provider: provider.to_owned(),
                    detail,
                })
            } else {
                Some(ProviderError::Rejected {
                    provider: provider.to_owned(),
                    detail,
                })
            }
        }
    }
}

/// Classifies a `reqwest::RequestBuilder::send` failure conservatively: only a connection
/// establishment error (`is_connect()`) is known to precede upstream HTTP execution, whereas
/// post-connect timeouts or transport resets may already have triggered billable provider work.
///
/// Strips the request URL (`without_url()`) before formatting so endpoint query credentials can
/// never leak into caller-visible diagnostics or autopilot `halt_detail`.
pub(super) fn classify_reqwest_send_error(provider: &str, err: reqwest::Error) -> ProviderError {
    let is_connect = err.is_connect();
    let redacted_err = err.without_url();
    if is_connect {
        ProviderError::PreDispatchConnect {
            provider: provider.to_owned(),
            detail: format!("connection error before dispatch: {redacted_err}"),
        }
    } else {
        ProviderError::IndeterminateSpend {
            provider: provider.to_owned(),
            detail: format!("post-dispatch transport error: {redacted_err}"),
        }
    }
}

/// Formats and classifies an upstream SSE error JSON envelope (traversing nested `"error"`,
/// `"errors"`, `"cause"`, and `"details"` objects/arrays up to bounded depth) into a redacted
/// [`ProviderError`] while preserving non-retryable and post-dispatch billing outcomes.
pub(super) fn classify_sse_error_envelope(
    provider: &str,
    root: &serde_json::Value,
    already_emitted_output: bool,
) -> ProviderError {
    let ev = inspect_error_envelope(root);
    // Never echo arbitrary upstream SSE error text or free-form codes into public diagnostics
    // so opaque provider credentials or internal secrets cannot be disclosed.
    let detail = match ev.billing_code {
        Some(c) => format!("upstream SSE stream reported {c}"),
        None => "upstream SSE stream reported an error".to_owned(),
    };

    if already_emitted_output
        || ev.depth_exceeded
        || ev.has_billing_or_output_evidence
        || ev.billing_code.is_some()
    {
        return ProviderError::IndeterminateSpend {
            provider: provider.to_owned(),
            detail,
        };
    }
    if ev.retryable == RetryableSignal::ExplicitTrue {
        return ProviderError::Transient {
            provider: provider.to_owned(),
            detail,
        };
    }
    ProviderError::Rejected {
        provider: provider.to_owned(),
        detail,
    }
}

/// Returns `true` if a parsed JSON object represents a structured upstream error envelope across
/// OpenAI, Anthropic, Gemini, and gateway conventions (`{"type":"error",...}`, `{"error": ...}`,
/// or `{"errors": ...}`).
pub(super) fn is_structured_error_envelope(val: &serde_json::Value) -> bool {
    val.get("type").and_then(serde_json::Value::as_str) == Some("error")
        || val.get("error").is_some_and(|e| !e.is_null())
        || val.get("errors").is_some_and(|e| !e.is_null())
}

/// Inspects a bounded HTTP 404 or 405 response from a streaming endpoint before permitting a
/// compatibility retry to a non-streaming endpoint (such as Gemini `:streamGenerateContent` ->
/// `:generateContent`).
///
/// Fails closed whenever the error body is unreadable/oversized/malformed JSON, carries duplicate
/// error/usage keys, reports any billing receipt/usage evidence/billing error code, sets an
/// explicit or malformed `retryable` veto, or does not clearly establish an unsupported streaming
/// endpoint/method. Enforces `max_response_bytes.min(16 KiB)` on both `Content-Length` and
/// streamed chunks.
pub(super) async fn ensure_unsupported_streaming_endpoint_fallback(
    mut response: reqwest::Response,
    deadline: tokio::time::Instant,
    max_response_bytes: usize,
    provider_name: &str,
) -> Result<(), ProviderError> {
    const MAX_ERR_BODY_BYTES: usize = 16 * 1024;
    let cap = max_response_bytes.min(MAX_ERR_BODY_BYTES);
    let status = response.status();
    let content_type_mime = response
        .headers()
        .get(reqwest::header::CONTENT_TYPE)
        .and_then(|v| v.to_str().ok())
        .map(|ct| {
            ct.split(';')
                .next()
                .unwrap_or("")
                .trim()
                .to_ascii_lowercase()
        });
    let content_type_is_json = content_type_mime
        .as_deref()
        .is_some_and(|mime| mime == "application/json" || mime.ends_with("+json"));
    let content_type_is_sse = content_type_mime
        .as_deref()
        .is_some_and(|mime| mime == "text/event-stream");

    let mut body = Vec::new();
    let mut body_read_incomplete = false;
    if response
        .content_length()
        .is_some_and(|len| len > cap as u64)
    {
        body_read_incomplete = true;
    } else {
        loop {
            match tokio::time::timeout_at(deadline, response.chunk()).await {
                Ok(Ok(Some(chunk))) => {
                    if body.len().saturating_add(chunk.len()) > cap {
                        body_read_incomplete = true;
                        break;
                    }
                    body.extend_from_slice(&chunk);
                }
                Ok(Ok(None)) => break,
                _ => {
                    body_read_incomplete = true;
                    break;
                }
            }
        }
    }

    if body_read_incomplete {
        return Err(ProviderError::IndeterminateSpend {
            provider: provider_name.to_owned(),
            detail: format!(
                "upstream returned HTTP {status} with unreadable or oversized streaming error body"
            ),
        });
    }

    if content_type_is_sse || looks_like_sse_payload(&body) {
        return Err(ProviderError::IndeterminateSpend {
            provider: provider_name.to_owned(),
            detail: format!("upstream returned non-success HTTP {status} SSE response"),
        });
    }

    let text_indicates_unsupported_stream = |s: &str| -> bool {
        let lower = s.to_ascii_lowercase();
        // Reject ambiguous resource or model-not-found errors even if they mention the endpoint
        // or the word "upstream" (which contains the substring "stream").
        if lower.contains("model ")
            || lower.contains("models/")
            || lower.contains("resource ")
            || lower.contains("entity ")
        {
            return false;
        }
        let unsupported_verb = lower.contains("not supported")
            || lower.contains("unsupported")
            || lower.contains("unimplemented")
            || lower.contains("not implemented")
            || lower.contains("method not allowed")
            || lower.contains("not allowed")
            || lower.contains("unknown action")
            || lower.contains("unknown method")
            || lower.contains("no route")
            || lower.contains("endpoint not found")
            || lower.contains("path not found");
        if lower.contains("streamgeneratecontent") && unsupported_verb {
            return true;
        }
        if lower.contains("streaming is not supported")
            || lower.contains("streaming not supported")
            || lower.contains("streaming unsupported")
            || lower.contains("streaming not allowed")
            || lower.contains("streaming endpoint not found")
            || lower.contains("sse not supported")
            || lower.contains("sse is not supported")
        {
            return true;
        }
        status == StatusCode::METHOD_NOT_ALLOWED
            && (lower.contains("method not allowed")
                || lower.contains("method is not allowed")
                || lower.contains("unsupported method")
                || lower.contains("unimplemented")
                || lower.contains("not implemented"))
    };

    if body.is_empty() {
        // Standard HTTP routers/proxies without a `:streamGenerateContent` handler return an
        // empty HTTP 404 or 405 response (carrying no billing receipt or retry veto).
        return Ok(());
    }

    match parse_json_slice_checking_decision_duplicates(&body) {
        Ok((_, flags)) if flags.any() => Err(ProviderError::IndeterminateSpend {
            provider: provider_name.to_owned(),
            detail: format!(
                "upstream returned HTTP {status} with ambiguous duplicate error or usage fields"
            ),
        }),
        Ok((val, _)) => {
            let nested = val.get("error").filter(|v| v.is_object());
            let ev = inspect_error_envelope(&val);
            let classified = classify_http_error_json(provider_name, status, &val);
            if let Some(err @ ProviderError::IndeterminateSpend { .. }) = classified {
                return Err(err);
            }
            if ev.depth_exceeded || ev.retryable == RetryableSignal::ExplicitFalse {
                return Err(classified.unwrap_or_else(|| ProviderError::Rejected {
                    provider: provider_name.to_owned(),
                    detail: format!("upstream vetoed retry on HTTP {status}"),
                }));
            }
            let status_codes = [
                nested
                    .and_then(|n| n.get("status"))
                    .and_then(serde_json::Value::as_str),
                nested
                    .and_then(|n| n.get("code"))
                    .and_then(serde_json::Value::as_str),
                nested
                    .and_then(|n| n.get("error"))
                    .and_then(serde_json::Value::as_str),
                nested
                    .and_then(|n| n.get("type"))
                    .and_then(serde_json::Value::as_str),
                val.get("status").and_then(serde_json::Value::as_str),
                val.get("code").and_then(serde_json::Value::as_str),
                val.get("error").and_then(serde_json::Value::as_str),
                val.get("type").and_then(serde_json::Value::as_str),
            ];
            let explicit_unsupported_code = status_codes.into_iter().flatten().any(|c| {
                matches!(
                    c.to_ascii_uppercase().as_str(),
                    "UNIMPLEMENTED"
                        | "NOT_IMPLEMENTED"
                        | "METHOD_NOT_ALLOWED"
                        | "UNSUPPORTED_ENDPOINT"
                        | "STREAMING_NOT_SUPPORTED"
                )
            });
            let messages = [
                nested
                    .and_then(|n| n.get("message"))
                    .and_then(serde_json::Value::as_str),
                nested
                    .and_then(|n| n.get("detail"))
                    .and_then(serde_json::Value::as_str),
                val.get("message").and_then(serde_json::Value::as_str),
                val.get("detail").and_then(serde_json::Value::as_str),
            ];
            let explicit_unsupported_msg = messages
                .into_iter()
                .flatten()
                .any(text_indicates_unsupported_stream);
            if explicit_unsupported_code || explicit_unsupported_msg {
                Ok(())
            } else {
                Err(classified.unwrap_or_else(|| ProviderError::Rejected {
                    provider: provider_name.to_owned(),
                    detail: format!(
                        "upstream returned HTTP {status} not establishing an unsupported streaming endpoint"
                    ),
                }))
            }
        }
        Err(_) => {
            let first_non_ws = body.iter().copied().find(|b| !b.is_ascii_whitespace());
            let looks_like_json = content_type_is_json || matches!(first_non_ws, Some(b'{' | b'['));
            if looks_like_json {
                return Err(ProviderError::IndeterminateSpend {
                    provider: provider_name.to_owned(),
                    detail: format!(
                        "upstream returned HTTP {status} with malformed JSON error body"
                    ),
                });
            }
            let text = String::from_utf8_lossy(&body);
            if text_indicates_unsupported_stream(&text) {
                Ok(())
            } else {
                Err(ProviderError::Rejected {
                    provider: provider_name.to_owned(),
                    detail: format!(
                        "upstream returned HTTP {status} not establishing an unsupported streaming endpoint"
                    ),
                })
            }
        }
    }
}

/// Returns `true` if a parsed JSON value (recursively traversing nested `"error"`, `"errors"`,
/// `"cause"`, and `"details"` objects/arrays up to bounded depth) carries an explicit billing
/// receipt (`billed`, `unsettled`, `partial_batch`, `partial_run`) or a closed-set billing failure
/// code (`billed_dispatch_failed`, `unmeasured_dispatch_failed`, `unsettled_dispatch`,
/// `batch_partial_failure`, `autopilot_partial_failure`).
pub(super) fn has_explicit_billing_failure_or_receipt_in_json(val: &serde_json::Value) -> bool {
    has_explicit_billing_failure_or_receipt_depth(val, 0)
}

fn has_explicit_billing_failure_or_receipt_depth(val: &serde_json::Value, depth: usize) -> bool {
    if depth >= MAX_JSON_ERROR_DEPTH {
        return true;
    }
    if let Some(arr) = val.as_array() {
        return arr
            .iter()
            .any(|elem| has_explicit_billing_failure_or_receipt_depth(elem, depth + 1));
    }
    let Some(obj) = val.as_object() else {
        return false;
    };
    if has_billing_receipt_fields(val) {
        return true;
    }
    for key in ["code", "error", "type"] {
        if let Some(s) = obj.get(key).and_then(serde_json::Value::as_str)
            && is_billing_error_code(s)
        {
            return true;
        }
    }
    for child_key in ["error", "errors", "cause", "details"] {
        if let Some(child) = obj.get(child_key)
            && (child.is_object() || child.is_array())
            && has_explicit_billing_failure_or_receipt_depth(child, depth + 1)
        {
            return true;
        }
    }
    false
}

/// Validates a successful (HTTP 2xx) upstream JSON completion envelope before constructing a
/// [`ProviderCompletion`].
///
/// Fails closed with [`ProviderError::IndeterminateSpend`] whenever the JSON payload is malformed,
/// is not a JSON object, carries duplicate error/receipt keys, or contains any non-null `"error"`,
/// `"type": "error"`, billing receipt field, or closed-set billing error code.
///
/// Returns `Ok(usage_certainty_valid)` where `false` indicates duplicate usage/counter or
/// output/tool keys were present so the caller invalidates `usage_measured`.
pub(super) fn validate_success_json_completion_envelope(
    bytes: &[u8],
    provider_name: &str,
) -> Result<bool, ProviderError> {
    let (val, dup_flags) = parse_json_slice_checking_decision_duplicates(bytes).map_err(|err| {
        ProviderError::IndeterminateSpend {
            provider: provider_name.to_owned(),
            detail: format_json_parse_error(provider_name, &err),
        }
    })?;
    if dup_flags.error_or_receipt_key {
        return Err(ProviderError::IndeterminateSpend {
            provider: provider_name.to_owned(),
            detail:
                "upstream completion response contained ambiguous duplicate error or billing fields"
                    .to_owned(),
        });
    }
    if !val.is_object() {
        return Err(ProviderError::IndeterminateSpend {
            provider: provider_name.to_owned(),
            detail: "upstream completion response was not a JSON object".to_owned(),
        });
    }
    if is_structured_error_envelope(&val) || has_explicit_billing_failure_or_receipt_in_json(&val) {
        return Err(ProviderError::IndeterminateSpend {
            provider: provider_name.to_owned(),
            detail: "upstream completion response included an error or unresolved billing envelope"
                .to_owned(),
        });
    }
    Ok(!(dup_flags.usage_or_counter_key || dup_flags.output_or_tool_key))
}

fn is_decision_bearing_error_key(key: &str) -> bool {
    matches!(
        key,
        "error"
            | "errors"
            | "cause"
            | "details"
            | "retryable"
            | "code"
            | "type"
            | "status"
            | "detail"
            | "billed"
            | "unsettled"
            | "partial_batch"
            | "partial_run"
    )
}

fn is_usage_or_counter_key(key: &str) -> bool {
    matches!(
        key,
        "usage"
            | "usageMetadata"
            | "message"
            | "lupum"
            | "usage_measured"
            | "prompt_tokens"
            | "completion_tokens"
            | "total_tokens"
            | "input_tokens"
            | "output_tokens"
            | "cache_creation_input_tokens"
            | "cache_read_input_tokens"
            | "promptTokenCount"
            | "candidatesTokenCount"
            | "thoughtsTokenCount"
            | "toolUsePromptTokenCount"
            | "cachedContentTokenCount"
            | "totalTokenCount"
    )
}

fn is_output_or_tool_key(key: &str) -> bool {
    matches!(
        key,
        "choices"
            | "candidates"
            | "delta"
            | "content"
            | "tool_calls"
            | "content_block"
            | "parts"
            | "text"
            | "partial_json"
            | "functionCall"
            | "finish_reason"
            | "finishReason"
            | "stop_reason"
    )
}

/// Tracks duplicate keys encountered before `serde_json::Value` collapses object entries.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct DuplicateJsonFlags {
    /// Duplicate error, retryability, status/detail, or billing-receipt key (`error`, `retryable`,
    /// `code`, `type`, `status`, `detail`, `billed`, `unsettled`, `partial_batch`, `partial_run`).
    pub(super) error_or_receipt_key: bool,
    /// Duplicate usage container or token counter key (`usage`, `usageMetadata`, `message`,
    /// `lupum`, `usage_measured`, or provider token counter fields).
    pub(super) usage_or_counter_key: bool,
    /// Duplicate output, tool-call, or terminal finish key (`choices`, `candidates`, `delta`,
    /// `content`, `tool_calls`, `content_block`, `parts`, `text`, `partial_json`, `functionCall`,
    /// `finish_reason`, `finishReason`, `stop_reason`).
    pub(super) output_or_tool_key: bool,
}

impl DuplicateJsonFlags {
    pub(super) fn any(self) -> bool {
        self.error_or_receipt_key || self.usage_or_counter_key || self.output_or_tool_key
    }

    fn merge(&mut self, other: Self) {
        self.error_or_receipt_key |= other.error_or_receipt_key;
        self.usage_or_counter_key |= other.usage_or_counter_key;
        self.output_or_tool_key |= other.output_or_tool_key;
    }
}

/// Deserializes arbitrary JSON into a `serde_json::Value` while tracking whether ANY object
/// (at any nesting depth) contained duplicate decision-bearing error/billing/usage keys that
/// `serde_json::Value` would otherwise silently overwrite.
struct DuplicateCheckedJsonValue {
    value: serde_json::Value,
    flags: DuplicateJsonFlags,
}

impl<'de> Deserialize<'de> for DuplicateCheckedJsonValue {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        struct JsonVisitor;

        impl<'de> serde::de::Visitor<'de> for JsonVisitor {
            type Value = DuplicateCheckedJsonValue;

            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("any valid JSON value")
            }

            fn visit_bool<E>(self, v: bool) -> Result<Self::Value, E> {
                Ok(DuplicateCheckedJsonValue {
                    value: serde_json::Value::Bool(v),
                    flags: DuplicateJsonFlags::default(),
                })
            }

            fn visit_i64<E>(self, v: i64) -> Result<Self::Value, E> {
                Ok(DuplicateCheckedJsonValue {
                    value: serde_json::Value::Number(v.into()),
                    flags: DuplicateJsonFlags::default(),
                })
            }

            fn visit_u64<E>(self, v: u64) -> Result<Self::Value, E> {
                Ok(DuplicateCheckedJsonValue {
                    value: serde_json::Value::Number(v.into()),
                    flags: DuplicateJsonFlags::default(),
                })
            }

            fn visit_f64<E>(self, v: f64) -> Result<Self::Value, E> {
                Ok(DuplicateCheckedJsonValue {
                    value: serde_json::Number::from_f64(v)
                        .map_or(serde_json::Value::Null, serde_json::Value::Number),
                    flags: DuplicateJsonFlags::default(),
                })
            }

            fn visit_str<E>(self, v: &str) -> Result<Self::Value, E> {
                Ok(DuplicateCheckedJsonValue {
                    value: serde_json::Value::String(v.to_owned()),
                    flags: DuplicateJsonFlags::default(),
                })
            }

            fn visit_string<E>(self, v: String) -> Result<Self::Value, E> {
                Ok(DuplicateCheckedJsonValue {
                    value: serde_json::Value::String(v),
                    flags: DuplicateJsonFlags::default(),
                })
            }

            fn visit_none<E>(self) -> Result<Self::Value, E> {
                Ok(DuplicateCheckedJsonValue {
                    value: serde_json::Value::Null,
                    flags: DuplicateJsonFlags::default(),
                })
            }

            fn visit_unit<E>(self) -> Result<Self::Value, E> {
                Ok(DuplicateCheckedJsonValue {
                    value: serde_json::Value::Null,
                    flags: DuplicateJsonFlags::default(),
                })
            }

            fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
            where
                A: serde::de::SeqAccess<'de>,
            {
                let mut vec = Vec::new();
                let mut flags = DuplicateJsonFlags::default();
                while let Some(elem) = seq.next_element::<DuplicateCheckedJsonValue>()? {
                    flags.merge(elem.flags);
                    vec.push(elem.value);
                }
                Ok(DuplicateCheckedJsonValue {
                    value: serde_json::Value::Array(vec),
                    flags,
                })
            }

            fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
            where
                A: serde::de::MapAccess<'de>,
            {
                let mut obj = serde_json::Map::new();
                let mut flags = DuplicateJsonFlags::default();
                while let Some((k, v)) = map.next_entry::<String, DuplicateCheckedJsonValue>()? {
                    flags.merge(v.flags);
                    if obj.contains_key(&k) {
                        if is_decision_bearing_error_key(&k) {
                            flags.error_or_receipt_key = true;
                        }
                        if is_usage_or_counter_key(&k) {
                            flags.usage_or_counter_key = true;
                        }
                        if is_output_or_tool_key(&k) {
                            flags.output_or_tool_key = true;
                        }
                    }
                    obj.insert(k, v.value);
                }
                Ok(DuplicateCheckedJsonValue {
                    value: serde_json::Value::Object(obj),
                    flags,
                })
            }
        }

        deserializer.deserialize_any(JsonVisitor)
    }
}

pub(super) fn parse_json_slice_checking_decision_duplicates(
    bytes: &[u8],
) -> Result<(serde_json::Value, DuplicateJsonFlags), serde_json::Error> {
    let parsed: DuplicateCheckedJsonValue = serde_json::from_slice(bytes)?;
    Ok((parsed.value, parsed.flags))
}

pub(super) fn parse_json_str_checking_decision_duplicates(
    s: &str,
) -> Result<(serde_json::Value, DuplicateJsonFlags), serde_json::Error> {
    let parsed: DuplicateCheckedJsonValue = serde_json::from_str(s)?;
    Ok((parsed.value, parsed.flags))
}

/// Deserializes a JSON billing-usage object while detecting duplicate counter keys (which
/// `serde_json::Value` would silently collapse) and non-object containers, marking
/// `invalid = true` without discarding usable completion content.
#[derive(Debug, Default)]
pub(super) struct DuplicateCheckedUsageMap {
    pub(super) fields: Option<BTreeMap<String, serde_json::Value>>,
    pub(super) invalid: bool,
}

impl<'de> Deserialize<'de> for DuplicateCheckedUsageMap {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        struct UsageMapVisitor;

        impl<'de> serde::de::Visitor<'de> for UsageMapVisitor {
            type Value = DuplicateCheckedUsageMap;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a JSON usage object or null")
            }

            fn visit_unit<E>(self) -> Result<Self::Value, E> {
                Ok(DuplicateCheckedUsageMap {
                    fields: None,
                    invalid: false,
                })
            }

            fn visit_none<E>(self) -> Result<Self::Value, E> {
                Ok(DuplicateCheckedUsageMap {
                    fields: None,
                    invalid: false,
                })
            }

            fn visit_some<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
            where
                D: serde::Deserializer<'de>,
            {
                deserializer.deserialize_any(self)
            }

            fn visit_map<M>(self, mut access: M) -> Result<Self::Value, M::Error>
            where
                M: serde::de::MapAccess<'de>,
            {
                let mut fields = BTreeMap::new();
                let mut invalid = false;
                while let Some((key, val)) = access.next_entry::<String, serde_json::Value>()? {
                    if fields.insert(key, val).is_some() {
                        invalid = true;
                    }
                }
                Ok(DuplicateCheckedUsageMap {
                    fields: Some(fields),
                    invalid,
                })
            }

            fn visit_seq<A>(self, mut access: A) -> Result<Self::Value, A::Error>
            where
                A: serde::de::SeqAccess<'de>,
            {
                while access.next_element::<serde::de::IgnoredAny>()?.is_some() {}
                Ok(DuplicateCheckedUsageMap {
                    fields: None,
                    invalid: true,
                })
            }

            fn visit_bool<E>(self, _v: bool) -> Result<Self::Value, E> {
                Ok(DuplicateCheckedUsageMap {
                    fields: None,
                    invalid: true,
                })
            }

            fn visit_i64<E>(self, _v: i64) -> Result<Self::Value, E> {
                Ok(DuplicateCheckedUsageMap {
                    fields: None,
                    invalid: true,
                })
            }

            fn visit_u64<E>(self, _v: u64) -> Result<Self::Value, E> {
                Ok(DuplicateCheckedUsageMap {
                    fields: None,
                    invalid: true,
                })
            }

            fn visit_f64<E>(self, _v: f64) -> Result<Self::Value, E> {
                Ok(DuplicateCheckedUsageMap {
                    fields: None,
                    invalid: true,
                })
            }

            fn visit_str<E>(self, _v: &str) -> Result<Self::Value, E> {
                Ok(DuplicateCheckedUsageMap {
                    fields: None,
                    invalid: true,
                })
            }

            fn visit_string<E>(self, _v: String) -> Result<Self::Value, E> {
                Ok(DuplicateCheckedUsageMap {
                    fields: None,
                    invalid: true,
                })
            }

            fn visit_bytes<E>(self, _v: &[u8]) -> Result<Self::Value, E> {
                Ok(DuplicateCheckedUsageMap {
                    fields: None,
                    invalid: true,
                })
            }
        }

        deserializer.deserialize_any(UsageMapVisitor)
    }
}

/// Accumulates upstream token usage counters while preserving exact presence
/// of both required billing counters (`prompt_tokens` and `completion_tokens`).
///
/// Only when both required counters were explicitly supplied as valid unsigned
/// integers (with no malformed non-null counter or duplicate key observed) does
/// [`ObservedUsage::resolve`] return `usage_measured = true`.
#[derive(Debug, Default, Clone, Copy)]
pub(super) struct ObservedUsage {
    prompt_tokens: Option<u64>,
    completion_tokens: Option<u64>,
    cached_tokens: u64,
    total_tokens: Option<u64>,
    invalid_counter: bool,
    saw_billing_evidence: bool,
}

impl ObservedUsage {
    pub(super) fn invalidate(&mut self) {
        self.invalid_counter = true;
    }

    pub(super) fn note_billing_evidence(&mut self) {
        self.saw_billing_evidence = true;
    }

    /// True if any nonzero token usage counter OR any malformed/ambiguous usage evidence has been
    /// observed on this stream (vetoing automatic fallback on a subsequent retryable SSE error).
    pub(super) fn has_billing_evidence(&self) -> bool {
        self.prompt_tokens.is_some_and(|n| n > 0)
            || self.completion_tokens.is_some_and(|n| n > 0)
            || self.cached_tokens > 0
            || self.total_tokens.is_some_and(|n| n > 0)
            || self.invalid_counter
            || self.saw_billing_evidence
    }

    pub(super) fn observe_counters(
        &mut self,
        prompt_tokens: Option<u64>,
        completion_tokens: Option<u64>,
        cached_tokens: Option<u64>,
    ) {
        if let Some(pt) = prompt_tokens {
            if let Some(prev) = self.prompt_tokens
                && pt < prev
            {
                self.invalidate();
            }
            self.prompt_tokens = Some(self.prompt_tokens.map_or(pt, |prev| prev.max(pt)));
        }
        if let Some(ct) = completion_tokens {
            if let Some(prev) = self.completion_tokens
                && ct < prev
            {
                self.invalidate();
            }
            self.completion_tokens = Some(self.completion_tokens.map_or(ct, |prev| prev.max(ct)));
        }
        if let Some(cached) = cached_tokens {
            if cached < self.cached_tokens {
                self.invalidate();
            }
            self.cached_tokens = self.cached_tokens.max(cached);
        }
    }

    pub(super) fn observe_openai_usage_map(&mut self, map: &DuplicateCheckedUsageMap) -> bool {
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
        let prompt = read_opt_u64("prompt_tokens");
        let completion = read_opt_u64("completion_tokens");
        let total = read_opt_u64("total_tokens");
        drop(read_opt_u64);
        if let Some(tot) = total {
            if let Some(prev) = self.total_tokens
                && tot < prev
            {
                self.invalidate();
            }
            self.total_tokens = Some(self.total_tokens.map_or(tot, |prev| prev.max(tot)));
        }
        self.observe_counters(prompt, completion, None);
        completion.is_some()
    }

    pub(super) fn resolve(self, request: &ChatRequest, content: &str) -> (TokenUsage, bool) {
        if !self.invalid_counter
            && let (Some(prompt_tokens), Some(completion_tokens)) =
                (self.prompt_tokens, self.completion_tokens)
            && self.cached_tokens <= prompt_tokens
            && let Some(accounted_total) = prompt_tokens.checked_add(completion_tokens)
            && self
                .total_tokens
                .is_none_or(|reported| reported == accounted_total)
        {
            return (
                TokenUsage {
                    prompt_tokens,
                    completion_tokens,
                    cached_tokens: self.cached_tokens,
                },
                true,
            );
        }
        let fallback = fallback_token_usage(request, content);
        (
            TokenUsage {
                prompt_tokens: self.prompt_tokens.unwrap_or(fallback.prompt_tokens),
                completion_tokens: self.completion_tokens.unwrap_or(fallback.completion_tokens),
                cached_tokens: self.cached_tokens,
            },
            false,
        )
    }
}

pub(super) fn fallback_token_usage(request: &ChatRequest, content: &str) -> TokenUsage {
    TokenUsage {
        prompt_tokens: request.prompt_tokens_upper_bound.unwrap_or_else(|| {
            RoutingPolicy::byte_level_token_upper_bound(&request.messages, 16, 16)
                .unwrap_or(u64::MAX)
        }),
        completion_tokens: ((content.len() as u64).saturating_add(3) / 4).max(1),
        cached_tokens: 0,
    }
}

/// Formats a bounded, redacted JSON parse error containing only the provider name,
/// `serde_json` error category, and line/column coordinates (never raw offending values).
pub(crate) fn format_json_parse_error(provider: &str, err: &serde_json::Error) -> String {
    let category = match err.classify() {
        serde_json::error::Category::Io => "io",
        serde_json::error::Category::Syntax => "syntax",
        serde_json::error::Category::Data => "data",
        serde_json::error::Category::Eof => "eof",
    };
    format!(
        "invalid {provider} response JSON ({category} error at line {}, column {})",
        err.line(),
        err.column()
    )
}
