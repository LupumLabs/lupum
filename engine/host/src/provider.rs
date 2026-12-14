//! Pluggable model provider transport boundary, deterministic local provider,
//! and bounded OpenAI-compatible HTTP/1.1 provider adapter.

use std::collections::BTreeMap;
use std::fmt;
use std::future::Future;
use std::pin::Pin;
use std::sync::Arc;
use std::time::{Duration, Instant};

use axum::body::Bytes;
use http::header::{AUTHORIZATION, CONTENT_TYPE, HeaderValue};
use http::{Method, Request, StatusCode, Uri};
use http_body_util::{BodyExt, Full, Limited};
use hyper_util::client::legacy::Client;
use hyper_util::client::legacy::connect::HttpConnector;
use hyper_util::rt::TokioExecutor;
use loup::{
    ChatRequest, ChatResponse, Role, RouteTarget, RoutingPolicy, TokenUsage, ValidatedName,
};
use serde::{Deserialize, Serialize};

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
}

impl ProviderError {
    /// Returns `true` when the gateway router may safely try the next deterministic fallback route.
    pub const fn is_retryable(&self) -> bool {
        matches!(self, Self::Transient { .. })
    }
}

impl fmt::Display for ProviderError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownProvider(name) => write!(f, "no model provider registered for {name:?}"),
            Self::Transient { provider, detail } => {
                write!(f, "transient provider error from {provider}: {detail}")
            }
            Self::Rejected { provider, detail } => {
                write!(f, "provider {provider} rejected request: {detail}")
            }
        }
    }
}

impl std::error::Error for ProviderError {}

/// Async model transport boundary isolating network I/O from `lupum`.
pub trait ModelProvider: Send + Sync {
    /// Stable provider identifier matching [`RouteTarget::provider`].
    fn name(&self) -> &str;

    /// Executes a normalized completion against `target`.
    fn complete<'a>(
        &'a self,
        target: &'a RouteTarget,
        request: &'a ChatRequest,
    ) -> ProviderFuture<'a, ChatResponse>;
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

    /// Completes `request` on `primary`, falling through `fallbacks` on retryable errors.
    pub async fn complete_with_fallback(
        &self,
        primary: &RouteTarget,
        fallbacks: &[RouteTarget],
        request: &ChatRequest,
    ) -> Result<(RouteTarget, ChatResponse), ProviderError> {
        let mut last_err = None;
        for candidate in std::iter::once(primary).chain(fallbacks.iter()) {
            let Some(provider) = self.get(candidate.provider.as_str()) else {
                last_err = Some(ProviderError::UnknownProvider(
                    candidate.provider.as_str().to_owned(),
                ));
                continue;
            };
            match provider.complete(candidate, request).await {
                Ok(resp) => return Ok((candidate.clone(), resp)),
                Err(err) if err.is_retryable() => {
                    last_err = Some(err);
                }
                Err(err) => return Err(err),
            }
        }
        Err(last_err.unwrap_or_else(|| {
            ProviderError::UnknownProvider(primary.provider.as_str().to_owned())
        }))
    }
}

/// Deterministic zero-network local model provider for tests, benchmarks, and `marcellus` dev.
#[derive(Clone, Debug)]
pub struct DeterministicLocalProvider {
    name: ValidatedName,
    prefix: String,
}

impl DeterministicLocalProvider {
    /// Creates a deterministic provider answering with `[<prefix>:<model>] <last_user_msg>`.
    pub fn new(name: ValidatedName, prefix: impl Into<String>) -> Self {
        Self {
            name,
            prefix: prefix.into(),
        }
    }
}

impl ModelProvider for DeterministicLocalProvider {
    fn name(&self) -> &str {
        self.name.as_str()
    }

    fn complete<'a>(
        &'a self,
        target: &'a RouteTarget,
        request: &'a ChatRequest,
    ) -> ProviderFuture<'a, ChatResponse> {
        let prefix = self.prefix.clone();
        Box::pin(async move {
            let start = Instant::now();
            let prompt_tokens = request.prompt_tokens_upper_bound.unwrap_or_else(|| {
                RoutingPolicy::byte_level_token_upper_bound(&request.messages, 16, 16)
                    .unwrap_or(u64::MAX)
            });
            let last_msg = request
                .messages
                .last()
                .map(|m| m.content.as_str())
                .unwrap_or("");
            let content = format!("[{}:{}] {}", prefix, target.model.as_str(), last_msg);
            let completion_tokens = ((content.len() as u64).saturating_add(3) / 4).max(1);
            let latency_us = start.elapsed().as_micros().min(u128::from(u64::MAX)) as u64;
            Ok(ChatResponse {
                provider: target.provider.clone(),
                model: target.model.clone(),
                content,
                usage: TokenUsage {
                    prompt_tokens,
                    completion_tokens,
                    cached_tokens: 0,
                },
                latency_us,
            })
        })
    }
}

/// Configuration for [`OpenAiCompatibleProvider`] targeting vLLM, Ollama, llama.cpp, or local HTTP proxies.
#[derive(Clone)]
pub struct OpenAiCompatibleConfig {
    /// Validated provider registry name (e.g. `vllm`, `ollama`, `openai-proxy`).
    pub name: ValidatedName,
    /// Full chat-completions endpoint URI (e.g. `http://127.0.0.1:11434/v1/chat/completions`).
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

/// Bounded HTTP/1.1 provider adapter speaking the OpenAI `/v1/chat/completions` JSON wire format.
#[derive(Clone)]
pub struct OpenAiCompatibleProvider {
    config: OpenAiCompatibleConfig,
    client: Client<HttpConnector, Full<Bytes>>,
}

impl OpenAiCompatibleProvider {
    /// Validates `config` (plain HTTP/1.1 scheme with explicit authority) and builds the adapter.
    pub fn try_new(config: OpenAiCompatibleConfig) -> Result<Self, ProviderError> {
        if config.endpoint_uri.scheme_str() != Some("http")
            || config.endpoint_uri.authority().is_none()
        {
            return Err(ProviderError::Rejected {
                provider: config.name.as_str().to_owned(),
                detail: "OpenAiCompatibleProvider requires an http://<host>:<port>/... URI".into(),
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
        let client = Client::builder(TokioExecutor::new()).build_http();
        Ok(Self { config, client })
    }
}

#[derive(Serialize)]
struct OpenAiMessage<'a> {
    role: &'static str,
    content: &'a str,
}

#[derive(Serialize)]
struct OpenAiRequest<'a> {
    model: &'a str,
    messages: Vec<OpenAiMessage<'a>>,
    max_tokens: u32,
}

#[derive(Deserialize)]
struct OpenAiResponse {
    choices: Vec<OpenAiChoice>,
    #[serde(default)]
    usage: Option<OpenAiUsage>,
}

#[derive(Deserialize)]
struct OpenAiChoice {
    message: OpenAiChoiceMessage,
}

#[derive(Deserialize)]
struct OpenAiChoiceMessage {
    content: Option<String>,
}

#[derive(Deserialize)]
struct OpenAiUsage {
    #[serde(default)]
    prompt_tokens: u64,
    #[serde(default)]
    completion_tokens: u64,
}

impl ModelProvider for OpenAiCompatibleProvider {
    fn name(&self) -> &str {
        self.config.name.as_str()
    }

    fn complete<'a>(
        &'a self,
        target: &'a RouteTarget,
        request: &'a ChatRequest,
    ) -> ProviderFuture<'a, ChatResponse> {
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
            let payload = serde_json::to_vec(&OpenAiRequest {
                model: target.model.as_str(),
                messages: wire_messages,
                max_tokens: request.max_output_tokens,
            })
            .map_err(|err| ProviderError::Rejected {
                provider: provider_name.clone(),
                detail: format!("request serialization failed: {err}"),
            })?;

            let mut req_builder = Request::builder()
                .method(Method::POST)
                .uri(self.config.endpoint_uri.clone())
                .header(CONTENT_TYPE, "application/json");
            if let Some(token) = &self.config.bearer_token {
                req_builder = req_builder.header(AUTHORIZATION, format!("Bearer {token}"));
            }
            let http_req = req_builder
                .body(Full::new(Bytes::from(payload)))
                .map_err(|err| ProviderError::Rejected {
                    provider: provider_name.clone(),
                    detail: format!("failed to build upstream request: {err}"),
                })?;

            let deadline = tokio::time::Instant::now() + self.config.timeout;
            let http_resp = tokio::time::timeout_at(deadline, self.client.request(http_req))
                .await
                .map_err(|_| ProviderError::Transient {
                    provider: provider_name.clone(),
                    detail: format!("upstream timed out after {:?}", self.config.timeout),
                })?
                .map_err(|err| ProviderError::Transient {
                    provider: provider_name.clone(),
                    detail: format!("transport error: {err}"),
                })?;

            let status = http_resp.status();
            if status == StatusCode::TOO_MANY_REQUESTS || status.is_server_error() {
                return Err(ProviderError::Transient {
                    provider: provider_name,
                    detail: format!("upstream returned retryable HTTP {status}"),
                });
            }
            if !status.is_success() {
                return Err(ProviderError::Rejected {
                    provider: provider_name,
                    detail: format!("upstream returned HTTP {status}"),
                });
            }

            let limited_body = Limited::new(http_resp.into_body(), self.config.max_response_bytes);
            let collected = tokio::time::timeout_at(deadline, limited_body.collect())
                .await
                .map_err(|_| ProviderError::Transient {
                    provider: provider_name.clone(),
                    detail: "timed out reading upstream response body".to_owned(),
                })?
                .map_err(|err| ProviderError::Transient {
                    provider: provider_name.clone(),
                    detail: format!("upstream body read error or size limit exceeded: {err}"),
                })?;
            let bytes = collected.to_bytes();

            let parsed: OpenAiResponse =
                serde_json::from_slice(&bytes).map_err(|err| ProviderError::Transient {
                    provider: provider_name.clone(),
                    detail: format!("invalid upstream JSON response: {err}"),
                })?;
            let content = parsed
                .choices
                .into_iter()
                .next()
                .and_then(|c| c.message.content)
                .ok_or_else(|| ProviderError::Transient {
                    provider: provider_name,
                    detail: "upstream returned empty choices".to_owned(),
                })?;
            let usage = match parsed.usage {
                Some(u) => TokenUsage {
                    prompt_tokens: u.prompt_tokens,
                    completion_tokens: u.completion_tokens,
                    cached_tokens: 0,
                },
                None => TokenUsage {
                    prompt_tokens: request.prompt_tokens_upper_bound.unwrap_or_else(|| {
                        RoutingPolicy::byte_level_token_upper_bound(&request.messages, 16, 16)
                            .unwrap_or(u64::MAX)
                    }),
                    completion_tokens: ((content.len() as u64).saturating_add(3) / 4).max(1),
                    cached_tokens: 0,
                },
            };
            let latency_us = start.elapsed().as_micros().min(u128::from(u64::MAX)) as u64;
            Ok(ChatResponse {
                provider: target.provider.clone(),
                model: target.model.clone(),
                content,
                usage,
                latency_us,
            })
        })
    }
}
