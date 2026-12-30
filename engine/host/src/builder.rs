//! Fluent, zero-boilerplate Rust builders for configuring and driving [`ServicePipeline`].
//!
//! Instead of assembling five separate configuration structs and wrapping every string in
//! `ValidatedName::new(...)`, callers can configure providers, routes, verifiers, and storage
//! declaratively via [`ServicePipeline::builder`] and invoke turns, RLVR rollout cohorts, or
//! closed-loop autopilot runs via [`ServicePipeline::turn`], [`ServicePipeline::rollouts`], and
//! [`ServicePipeline::autopilot`].

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Duration;

use crate::lupum_plugin::{CapabilityPlugin, LicensePolicy, PluginManifest, RegistrationHandle};
use hce::WorkBudget;
use loopem::AutopilotConfig;
use loup::{
    ChatRequest, Epoch, ModelMessage, PolicyVersion, RequestId, Role, RouteTarget, RoutingPolicy,
    SessionId, ValidatedName,
};
use lupo::OptimizerConfig;

use crate::config::ConfigError;
use crate::eval::{EvalCase, EvalSuiteReport, EvalSuiteRequest, usd_to_micro_usd};
use crate::pipeline::{
    AutopilotRunReport, AutopilotRunRequest, CircuitBreakerConfig, GatewayConfig, PipelineError,
    RolloutCohortReport, RolloutCohortRequest, RoutedOutcome, ServicePipeline,
    build_plugin_registry,
};
use crate::polis::PolisGovernanceReport;
use crate::provider::{
    AnthropicConfig, AnthropicProvider, CompletionOptions, DeterministicLocalProvider,
    GeminiConfig, GeminiProvider, ModelProvider, OpenAiCompatibleConfig, OpenAiCompatibleProvider,
    ProviderRegistry, ResponseFormat, ToolChoice, ToolDefinition,
};
use crate::storage::{FilePartitionStorage, MemoryPartitionStorage};
use crate::tools::{
    AgentRunReport, AgentRunRequest, DEFAULT_AGENT_MAX_STEPS, DEFAULT_AGENT_MAX_TOOL_CALLS,
    ToolHandler,
};
use crate::verifier::{
    InlineVerifierSpec, NonEmptyResponseVerifier, RlvrVerifier, VerifierRegistry, VerifyRule,
};
use crate::wolfgang::{PolicyGrant, WolfgangConfig};

enum BuilderStorage {
    Memory,
    FileWal(PathBuf),
}

enum DeferredProvider {
    Ready(Arc<dyn ModelProvider>),
    Local {
        name: String,
        prefix: String,
    },
    OpenAi {
        name: String,
        endpoint_uri: String,
        bearer_token_env: Option<String>,
        timeout: Duration,
        max_response_bytes: usize,
    },
    Anthropic {
        name: String,
        endpoint_uri: String,
        api_key_env: String,
        anthropic_version: String,
        timeout: Duration,
        max_response_bytes: usize,
    },
    Gemini {
        name: String,
        base_uri: String,
        api_key_env: String,
        timeout: Duration,
        max_response_bytes: usize,
    },
}

struct DeferredRoute {
    route_id: String,
    provider: String,
    model: String,
    max_context_tokens: u32,
    cost_in_micro_usd_per_1k: u64,
    cost_out_micro_usd_per_1k: u64,
    weight: u32,
    enabled: bool,
}

type DeferredPluginFactory =
    Box<dyn FnOnce(RegistrationHandle) -> Box<dyn CapabilityPlugin> + Send + Sync>;

/// Fluent builder constructing a validated [`ServicePipeline`].
pub struct LupumBuilder {
    config: GatewayConfig,
    policy_version: u64,
    storage: BuilderStorage,
    providers: Vec<DeferredProvider>,
    routes: Vec<DeferredRoute>,
    verifiers: Vec<(bool, Arc<dyn RlvrVerifier>)>,
    tools: Vec<Arc<dyn ToolHandler>>,
    plugins: Vec<(PluginManifest, DeferredPluginFactory)>,
}

impl Default for LupumBuilder {
    fn default() -> Self {
        Self::new()
    }
}

impl LupumBuilder {
    /// Creates an empty gateway builder with sensible defaults (in-memory storage, v1 policy).
    pub fn new() -> Self {
        Self {
            config: GatewayConfig::default(),
            policy_version: 1,
            storage: BuilderStorage::Memory,
            providers: Vec::new(),
            routes: Vec::new(),
            verifiers: Vec::new(),
            tools: Vec::new(),
            plugins: Vec::new(),
        }
    }

    /// Selects ephemeral in-memory partition storage (default).
    pub fn memory_storage(mut self) -> Self {
        self.storage = BuilderStorage::Memory;
        self
    }

    /// Selects crash-safe SHA-256 framed local WAL storage at `dir`.
    pub fn wal_storage(mut self, dir: impl Into<PathBuf>) -> Self {
        self.storage = BuilderStorage::FileWal(dir.into());
        self
    }

    /// Sets the initial monotonic policy version (`>= 1`).
    pub fn policy_version(mut self, version: u64) -> Self {
        self.policy_version = version;
        self
    }

    /// Sets the maximum retained episodes held in memory.
    pub fn max_retained_episodes(mut self, limit: usize) -> Self {
        self.config.max_retained_episodes = limit;
        self
    }

    /// Sets the maximum HTTP request body size accepted by the Axum router.
    pub fn max_http_body_bytes(mut self, bytes: usize) -> Self {
        self.config.max_http_body_bytes = bytes;
        self
    }

    /// Configures the `lupo` RLVR policy optimizer hyperparameters.
    pub fn optimizer(mut self, optimizer: OptimizerConfig) -> Self {
        self.config.optimizer = optimizer;
        self
    }

    /// Configures the per-request `lupe` pre-commit work budget.
    pub fn per_request_work_budget(mut self, budget: WorkBudget) -> Self {
        self.config.per_request_work_budget = budget;
        self
    }

    /// Enables `wolfgang` cybersecurity inspection with the provided configuration.
    pub fn wolfgang(mut self, cfg: WolfgangConfig) -> Self {
        self.config.wolfgang = Some(cfg);
        self
    }

    /// Enables `wolfgang` cybersecurity inspection with [`WolfgangConfig::strict_preset`].
    pub fn wolfgang_strict(mut self) -> Self {
        self.config.wolfgang = Some(WolfgangConfig::strict_preset());
        self
    }

    /// Protects `/v1/*` routes with constant-time HTTP bearer authentication.
    pub fn api_bearer_token(mut self, token: impl Into<String>) -> Self {
        self.config.api_bearer_token = Some(token.into());
        self
    }

    /// Configures the HMAC-SHA256 signing key used by `/v1/attest/sign`.
    pub fn attest_signing_key(mut self, key: impl Into<Vec<u8>>) -> Self {
        self.config.attest_signing_key = Some(key.into());
        self
    }

    /// Registers a custom [`ModelProvider`] implementation directly.
    pub fn provider(mut self, provider: Arc<dyn ModelProvider>) -> Self {
        self.providers.push(DeferredProvider::Ready(provider));
        self
    }

    /// Registers a zero-network deterministic local provider.
    pub fn local_provider(mut self, name: impl Into<String>, prefix: impl Into<String>) -> Self {
        self.providers.push(DeferredProvider::Local {
            name: name.into(),
            prefix: prefix.into(),
        });
        self
    }

    /// Registers an OpenAI-compatible HTTP/HTTPS `/v1/chat/completions` provider.
    pub fn openai_provider(
        mut self,
        name: impl Into<String>,
        endpoint_uri: impl Into<String>,
        bearer_token_env: Option<String>,
    ) -> Self {
        self.providers.push(DeferredProvider::OpenAi {
            name: name.into(),
            endpoint_uri: endpoint_uri.into(),
            bearer_token_env,
            timeout: Duration::from_secs(30),
            max_response_bytes: 1024 * 1024,
        });
        self
    }

    /// Registers a native Anthropic Messages API provider reading `x-api-key` from `api_key_env`.
    pub fn anthropic_provider(
        mut self,
        name: impl Into<String>,
        api_key_env: impl Into<String>,
    ) -> Self {
        self.providers.push(DeferredProvider::Anthropic {
            name: name.into(),
            endpoint_uri: "https://api.anthropic.com/v1/messages".to_owned(),
            api_key_env: api_key_env.into(),
            anthropic_version: "2023-06-01".to_owned(),
            timeout: Duration::from_secs(30),
            max_response_bytes: 1024 * 1024,
        });
        self
    }

    /// Registers a native Google Gemini provider reading `x-goog-api-key` from `api_key_env`.
    pub fn gemini_provider(
        mut self,
        name: impl Into<String>,
        api_key_env: impl Into<String>,
    ) -> Self {
        self.providers.push(DeferredProvider::Gemini {
            name: name.into(),
            base_uri: "https://generativelanguage.googleapis.com/v1beta".to_owned(),
            api_key_env: api_key_env.into(),
            timeout: Duration::from_secs(30),
            max_response_bytes: 1024 * 1024,
        });
        self
    }

    /// Begins configuring a candidate route bound to `provider` and `model`.
    pub fn route(
        self,
        route_id: impl Into<String>,
        provider: impl Into<String>,
        model: impl Into<String>,
    ) -> RouteBuilder {
        RouteBuilder {
            parent: self,
            route: DeferredRoute {
                route_id: route_id.into(),
                provider: provider.into(),
                model: model.into(),
                max_context_tokens: 32_768,
                cost_in_micro_usd_per_1k: 0,
                cost_out_micro_usd_per_1k: 0,
                weight: 10,
                enabled: true,
            },
        }
    }

    /// Registers a default-enabled RLVR verifier executed on every turn unless overridden.
    pub fn verifier(mut self, verifier: Arc<dyn RlvrVerifier>) -> Self {
        self.verifiers.push((true, verifier));
        self
    }

    /// Configures the adaptive per-route circuit breaker and rolling latency window.
    pub fn circuit_breaker(mut self, cfg: CircuitBreakerConfig) -> Self {
        self.config.circuit_breaker = cfg;
        self
    }

    /// Registers a custom [`ToolHandler`] callable by [`ServicePipeline::run_agent`].
    pub fn tool_handler(mut self, handler: Arc<dyn ToolHandler>) -> Self {
        self.tools.push(handler);
        self
    }

    /// Configures the [`LicensePolicy`] enforced by the gateway's [`crate::lupum_plugin::PluginRegistry`]
    /// (defaults to [`LicensePolicy::permissive_only`]).
    pub fn plugin_license_policy(mut self, policy: LicensePolicy) -> Self {
        self.config.plugin_license_policy = policy;
        self
    }

    /// Configures the host-level [`PolicyGrant`] attenuated onto every registered capability plugin.
    pub fn plugin_host_grant(mut self, grant: PolicyGrant) -> Self {
        self.config.plugin_host_grant = Some(grant);
        self
    }

    /// Configures the maximum concurrent blocking plugin invocations admitted by
    /// [`ServicePipeline::invoke_plugin_async`] (`1..=tokio::sync::Semaphore::MAX_PERMITS`).
    /// Out-of-range values fail closed during [`Self::build`] before opening durable storage.
    pub fn max_concurrent_plugin_calls(mut self, max_concurrent: usize) -> Self {
        self.config.max_concurrent_plugin_calls = max_concurrent;
        self
    }

    /// Registers a capability-gated [`CapabilityPlugin`] whose manifest, license tier, and
    /// attenuated capabilities are validated fail-closed during [`Self::build`] BEFORE durable
    /// storage is opened or fenced.
    pub fn plugin<F>(mut self, manifest: PluginManifest, build: F) -> Self
    where
        F: FnOnce(RegistrationHandle) -> Box<dyn CapabilityPlugin> + Send + Sync + 'static,
    {
        self.plugins.push((manifest, Box::new(build)));
        self
    }

    /// Registers an opt-in RLVR verifier executed only when explicitly requested by ID.
    pub fn opt_in_verifier(mut self, verifier: Arc<dyn RlvrVerifier>) -> Self {
        self.verifiers.push((false, verifier));
        self
    }

    /// Validates all providers, routes, verifiers, and storage and builds a live [`ServicePipeline`].
    pub fn build(self) -> Result<ServicePipeline, ConfigError> {
        if self.policy_version == 0 {
            return Err(ConfigError::Validation(
                "policy_version must be >= 1".into(),
            ));
        }
        if self.providers.is_empty() {
            return Err(ConfigError::Validation(
                "at least one provider must be configured".into(),
            ));
        }
        if self.routes.is_empty() {
            return Err(ConfigError::Validation(
                "at least one route must be configured".into(),
            ));
        }

        let mut providers = ProviderRegistry::new();
        let mut provider_names = BTreeSet::new();
        for spec in self.providers {
            match spec {
                DeferredProvider::Ready(provider) => {
                    let name = provider.name().to_owned();
                    if !provider_names.insert(name.clone()) {
                        return Err(ConfigError::Validation(format!(
                            "duplicate provider {name}"
                        )));
                    }
                    providers.register(provider);
                }
                DeferredProvider::Local { name, prefix } => {
                    let valid = ValidatedName::new(name)
                        .map_err(|e| ConfigError::Validation(e.to_string()))?;
                    if !provider_names.insert(valid.as_str().to_owned()) {
                        return Err(ConfigError::Validation(format!(
                            "duplicate provider {valid}"
                        )));
                    }
                    providers.register(Arc::new(DeterministicLocalProvider::new(valid, prefix)));
                }
                DeferredProvider::OpenAi {
                    name,
                    endpoint_uri,
                    bearer_token_env,
                    timeout,
                    max_response_bytes,
                } => {
                    let valid = ValidatedName::new(name)
                        .map_err(|e| ConfigError::Validation(e.to_string()))?;
                    if !provider_names.insert(valid.as_str().to_owned()) {
                        return Err(ConfigError::Validation(format!(
                            "duplicate provider {valid}"
                        )));
                    }
                    let uri = endpoint_uri
                        .parse()
                        .map_err(|e| ConfigError::Validation(format!("invalid URI: {e}")))?;
                    let bearer_token = match bearer_token_env {
                        Some(env_key) => Some(read_env_secret(&valid, &env_key)?),
                        None => None,
                    };
                    let adapter = OpenAiCompatibleProvider::try_new(OpenAiCompatibleConfig {
                        name: valid,
                        endpoint_uri: uri,
                        bearer_token,
                        timeout,
                        max_response_bytes,
                    })?;
                    providers.register(Arc::new(adapter));
                }
                DeferredProvider::Anthropic {
                    name,
                    endpoint_uri,
                    api_key_env,
                    anthropic_version,
                    timeout,
                    max_response_bytes,
                } => {
                    let valid = ValidatedName::new(name)
                        .map_err(|e| ConfigError::Validation(e.to_string()))?;
                    if !provider_names.insert(valid.as_str().to_owned()) {
                        return Err(ConfigError::Validation(format!(
                            "duplicate provider {valid}"
                        )));
                    }
                    let uri = endpoint_uri
                        .parse()
                        .map_err(|e| ConfigError::Validation(format!("invalid URI: {e}")))?;
                    let api_key = read_env_secret(&valid, &api_key_env)?;
                    let adapter = AnthropicProvider::try_new(AnthropicConfig {
                        name: valid,
                        endpoint_uri: uri,
                        api_key,
                        anthropic_version,
                        timeout,
                        max_response_bytes,
                    })?;
                    providers.register(Arc::new(adapter));
                }
                DeferredProvider::Gemini {
                    name,
                    base_uri,
                    api_key_env,
                    timeout,
                    max_response_bytes,
                } => {
                    let valid = ValidatedName::new(name)
                        .map_err(|e| ConfigError::Validation(e.to_string()))?;
                    if !provider_names.insert(valid.as_str().to_owned()) {
                        return Err(ConfigError::Validation(format!(
                            "duplicate provider {valid}"
                        )));
                    }
                    let uri = base_uri
                        .parse()
                        .map_err(|e| ConfigError::Validation(format!("invalid URI: {e}")))?;
                    let api_key = read_env_secret(&valid, &api_key_env)?;
                    let adapter = GeminiProvider::try_new(GeminiConfig {
                        name: valid,
                        base_uri: uri,
                        api_key,
                        timeout,
                        max_response_bytes,
                    })?;
                    providers.register(Arc::new(adapter));
                }
            }
        }

        let mut targets = Vec::with_capacity(self.routes.len());
        let mut route_ids = BTreeSet::new();
        for route in self.routes {
            let route_id = ValidatedName::new(route.route_id)
                .map_err(|e| ConfigError::Validation(e.to_string()))?;
            if !route_ids.insert(route_id.as_str().to_owned()) {
                return Err(ConfigError::Validation(format!(
                    "duplicate route_id {route_id}"
                )));
            }
            let provider = ValidatedName::new(route.provider)
                .map_err(|e| ConfigError::Validation(e.to_string()))?;
            if !provider_names.contains(provider.as_str()) {
                return Err(ConfigError::Validation(format!(
                    "route {route_id} references unknown provider {provider}"
                )));
            }
            let model = ValidatedName::new(route.model)
                .map_err(|e| ConfigError::Validation(e.to_string()))?;
            if route.max_context_tokens == 0 {
                return Err(ConfigError::Validation(format!(
                    "route {route_id} requires max_context_tokens > 0"
                )));
            }
            targets.push(RouteTarget {
                route_id,
                provider,
                model,
                max_context_tokens: route.max_context_tokens,
                cost_in_micro_usd_per_1k: route.cost_in_micro_usd_per_1k,
                cost_out_micro_usd_per_1k: route.cost_out_micro_usd_per_1k,
                weight: route.weight,
                enabled: route.enabled,
            });
        }
        if !targets.iter().any(|t| t.enabled && t.weight > 0) {
            return Err(ConfigError::Validation(
                "at least one enabled route with weight > 0 must be configured".into(),
            ));
        }

        let mut verifiers = VerifierRegistry::new();
        let mut has_default_verifier = false;
        for (is_default, verifier) in self.verifiers {
            if is_default {
                has_default_verifier = true;
                verifiers.register(verifier);
            } else {
                verifiers.register_opt_in(verifier);
            }
        }
        if !has_default_verifier {
            verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        }

        // Validate host plugin policy and register every configured plugin BEFORE opening or
        // fencing durable storage so a rejected plugin config never advances WAL leadership or
        // revokes an incumbent leader's lease.
        let mut plugin_registry = build_plugin_registry(&self.config)
            .map_err(|err| ConfigError::Validation(err.to_string()))?;
        for (manifest, build) in self.plugins {
            plugin_registry
                .register(manifest, build)
                .map_err(|err| ConfigError::Validation(err.to_string()))?;
        }

        let policy = RoutingPolicy {
            version: PolicyVersion(self.policy_version),
            targets,
        };
        let pipeline = match self.storage {
            BuilderStorage::Memory => {
                let storage =
                    MemoryPartitionStorage::new(Epoch(0), self.config.partition.max_record_bytes)
                        .with_dedup_limits(
                            self.config.partition.dedup_window_capacity,
                            self.config.partition.max_dedup_sessions,
                        );
                ServicePipeline::open_memory_with_plugins(
                    self.config,
                    storage,
                    policy,
                    providers,
                    verifiers,
                    plugin_registry,
                )?
            }
            BuilderStorage::FileWal(dir) => {
                let wal = FilePartitionStorage::open(dir, self.config.partition.max_record_bytes)
                    .map_err(|err| ConfigError::Validation(err.to_string()))?
                    .with_dedup_limits(
                        self.config.partition.dedup_window_capacity,
                        self.config.partition.max_dedup_sessions,
                    );
                ServicePipeline::open_file_wal_with_plugins(
                    self.config,
                    wal,
                    policy,
                    providers,
                    verifiers,
                    plugin_registry,
                )?
            }
        };
        for tool in self.tools {
            pipeline.register_tool(tool);
        }
        Ok(pipeline)
    }
}

/// Chainable route configurator returned by [`LupumBuilder::route`].
pub struct RouteBuilder {
    parent: LupumBuilder,
    route: DeferredRoute,
}

impl RouteBuilder {
    /// Sets the routing selection weight (default `10`).
    pub fn weight(mut self, weight: u32) -> Self {
        self.route.weight = weight;
        self
    }

    /// Sets the maximum context token ceiling (default `32_768`).
    pub fn max_context(mut self, max_context_tokens: u32) -> Self {
        self.route.max_context_tokens = max_context_tokens;
        self
    }

    /// Sets the input and output micro-USD cost per 1,000 tokens.
    pub fn cost_per_1k(mut self, input_micro_usd: u64, output_micro_usd: u64) -> Self {
        self.route.cost_in_micro_usd_per_1k = input_micro_usd;
        self.route.cost_out_micro_usd_per_1k = output_micro_usd;
        self
    }

    /// Marks this route disabled at startup (it can be enabled later via `update_route`).
    pub fn disabled(mut self) -> Self {
        self.route.enabled = false;
        self
    }

    /// Finalizes this route and returns to the parent [`LupumBuilder`].
    pub fn add(mut self) -> LupumBuilder {
        self.parent.routes.push(self.route);
        self.parent
    }
}

/// Fluent builder for executing one metered, verified turn via [`ServicePipeline::turn`].
pub struct TurnBuilder<'a> {
    pipeline: &'a ServicePipeline,
    session: Option<SessionId>,
    request_id: Option<RequestId>,
    messages: Vec<ModelMessage>,
    system_prompt: Option<String>,
    route_hint: Option<String>,
    task_group: Option<String>,
    max_output_tokens: u32,
    max_cost_micro_usd: Option<u64>,
    routing_seed: Option<u64>,
    verifiers: Vec<String>,
    inline_verifiers: Vec<InlineVerifierSpec>,
    options: CompletionOptions,
    polis_thread_id: Option<u64>,
    spoor_floor: Option<wolves::Spoor>,
}

impl<'a> TurnBuilder<'a> {
    fn new(pipeline: &'a ServicePipeline, messages: Vec<ModelMessage>) -> Self {
        Self {
            pipeline,
            session: None,
            request_id: None,
            messages,
            system_prompt: None,
            route_hint: None,
            task_group: None,
            max_output_tokens: 1_024,
            max_cost_micro_usd: None,
            routing_seed: None,
            verifiers: Vec::new(),
            inline_verifiers: Vec::new(),
            options: CompletionOptions::default(),
            polis_thread_id: None,
            spoor_floor: None,
        }
    }

    /// Prepends a system instruction message.
    pub fn system(mut self, content: impl Into<String>) -> Self {
        self.system_prompt = Some(content.into());
        self
    }

    /// Appends a user message.
    pub fn user(mut self, content: impl Into<String>) -> Self {
        self.messages
            .push(ModelMessage::new(Role::User, content.into()));
        self
    }

    /// Appends an assistant message.
    pub fn assistant(mut self, content: impl Into<String>) -> Self {
        self.messages
            .push(ModelMessage::new(Role::Assistant, content.into()));
        self
    }

    /// Appends a message with an explicit [`Role`].
    pub fn message(mut self, role: Role, content: impl Into<String>) -> Self {
        self.messages.push(ModelMessage::new(role, content.into()));
        self
    }

    /// Binds this turn to an explicit numeric session ID.
    pub fn session(mut self, session_id: u64) -> Self {
        self.session = Some(SessionId(session_id));
        self
    }

    /// Binds this turn to a human-readable session label deterministically hashed to a [`SessionId`].
    pub fn session_name(mut self, label: &str) -> Self {
        self.session = Some(SessionId(stable_hash_u64(label.as_bytes())));
        self
    }

    /// Binds this turn to an explicit monotonic per-session request ID.
    pub fn request_id(mut self, request_id: u64) -> Self {
        self.request_id = Some(RequestId(request_id));
        self
    }

    /// Derives a deterministic [`RequestId`] from an arbitrary idempotency key string.
    pub fn idempotency_key(mut self, key: &str) -> Self {
        self.request_id = Some(RequestId(stable_hash_u64(key.as_bytes())));
        self
    }

    /// Pins this turn to a route ID or model name (`"auto"` selects via policy weights).
    pub fn route(mut self, hint: impl Into<String>) -> Self {
        self.route_hint = Some(hint.into());
        self
    }

    /// Tags this turn with an RLVR `task_group` for `lupo` GRPO/RLOO grouping.
    pub fn task_group(mut self, task_group: impl Into<String>) -> Self {
        self.task_group = Some(task_group.into());
        self
    }

    /// Sets the deterministic routing tie-break seed.
    pub fn seed(mut self, seed: u64) -> Self {
        self.routing_seed = Some(seed);
        self
    }

    /// Sets the maximum output token budget (`>= 1`).
    pub fn max_output_tokens(mut self, tokens: u32) -> Self {
        self.max_output_tokens = tokens;
        self
    }

    /// Enforces a hard micro-USD cost ceiling during route selection.
    pub fn max_cost_micro_usd(mut self, micro_usd: u64) -> Self {
        self.max_cost_micro_usd = Some(micro_usd);
        self
    }

    /// Enforces a hard USD cost ceiling (e.g. `0.05` for 5 cents) during route selection.
    pub fn max_cost_usd(mut self, usd: f64) -> Self {
        if let Ok(micro) = usd_to_micro_usd(usd) {
            self.max_cost_micro_usd = Some(micro);
        }
        self
    }

    /// Attaches a unified [`VerifyRule`] (either a registered verifier ID or composable inline spec).
    pub fn verify(mut self, rule: VerifyRule) -> Self {
        match rule {
            VerifyRule::Registered(id) => self.verifiers.push(id),
            VerifyRule::Inline(spec) => self.inline_verifiers.push(spec),
        }
        self
    }

    /// Adds a registered verifier ID to execute on this turn.
    pub fn verifier(mut self, verifier_id: impl Into<String>) -> Self {
        self.verifiers.push(verifier_id.into());
        self
    }

    /// Adds multiple registered verifier IDs to execute on this turn.
    pub fn verifiers<I, S>(mut self, ids: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.verifiers.extend(ids.into_iter().map(Into::into));
        self
    }

    /// Attaches an arbitrary ad-hoc [`InlineVerifierSpec`].
    pub fn inline_verifier(mut self, spec: InlineVerifierSpec) -> Self {
        self.inline_verifiers.push(spec);
        self
    }

    /// Attaches an inline substring check requiring `substring` in the model response.
    pub fn verify_contains(mut self, substring: impl Into<String>) -> Self {
        self.inline_verifiers.push(InlineVerifierSpec::Contains {
            id: None,
            substring: substring.into(),
            case_sensitive: true,
        });
        self
    }

    /// Attaches an inline forbidden-substring check.
    pub fn verify_not_contains(mut self, substring: impl Into<String>) -> Self {
        self.inline_verifiers.push(InlineVerifierSpec::NotContains {
            id: None,
            substring: substring.into(),
            case_sensitive: false,
        });
        self
    }

    /// Attaches an inline maximum character length check.
    pub fn verify_max_chars(mut self, max_chars: usize) -> Self {
        self.inline_verifiers.push(InlineVerifierSpec::MaxChars {
            id: None,
            max_chars,
        });
        self
    }

    /// Attaches an inline JSON object check requiring every key in `keys`.
    pub fn verify_json_keys<I, S>(mut self, keys: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.inline_verifiers
            .push(InlineVerifierSpec::JsonObjectKeys {
                id: None,
                required_keys: keys.into_iter().map(Into::into).collect(),
            });
        self
    }

    /// Attaches an inline Wolfgang egress security check.
    pub fn verify_wolfgang_clean(mut self) -> Self {
        self.inline_verifiers
            .push(InlineVerifierSpec::WolfgangClean {
                id: None,
                mask_emails: false,
            });
        self
    }

    /// Attaches an inline verifier asserting that the model emitted a structured tool call
    /// matching `tool_name` with all `required_args` keys present.
    pub fn verify_tool_call<I, S>(mut self, tool_name: impl Into<String>, required_args: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.inline_verifiers
            .push(InlineVerifierSpec::ToolCallMatches {
                id: None,
                tool_name: tool_name.into(),
                required_args: required_args.into_iter().map(Into::into).collect(),
            });
        self
    }

    /// Sets the sampling temperature (`0.0..=2.0`) forwarded to upstream providers.
    pub fn temperature(mut self, temperature: f64) -> Self {
        self.options.temperature = Some(temperature);
        self
    }

    /// Sets the nucleus sampling parameter (`0.0..=1.0`).
    pub fn top_p(mut self, top_p: f64) -> Self {
        self.options.top_p = Some(top_p);
        self
    }

    /// Appends a stop sequence forwarded to upstream providers.
    pub fn stop(mut self, sequence: impl Into<String>) -> Self {
        self.options.stop.push(sequence.into());
        self
    }

    /// Declares a callable function/tool translated natively across OpenAI, Anthropic, and Gemini.
    pub fn tool(
        mut self,
        name: impl Into<String>,
        description: impl Into<String>,
        parameters: serde_json::Value,
    ) -> Self {
        self.options.tools.push(ToolDefinition {
            name: name.into(),
            description: Some(description.into()),
            parameters,
        });
        self
    }

    /// Sets the tool selection strategy (`Auto`, `None`, `Required`, or `Tool { name }`).
    pub fn tool_choice(mut self, choice: ToolChoice) -> Self {
        self.options.tool_choice = Some(choice);
        self
    }

    /// Requests structured JSON object output (`json_object`).
    pub fn json_mode(mut self) -> Self {
        self.options.response_format = Some(ResponseFormat::JsonObject);
        self
    }

    /// Requests structured JSON output conforming to `schema`.
    pub fn json_schema(
        mut self,
        name: impl Into<String>,
        schema: serde_json::Value,
        strict: bool,
    ) -> Self {
        self.options.response_format = Some(ResponseFormat::JsonSchema {
            name: name.into(),
            schema,
            strict,
        });
        self
    }

    /// Enforces Polis charter governance from `thread_id` before routing this turn.
    pub fn governed_by_polis(mut self, thread_id: u64) -> Self {
        self.polis_thread_id = Some(thread_id);
        self
    }

    /// Sets an optional minimum `wolves::spoor` label floor for ambient turn context.
    pub fn spoor_floor(mut self, floor: wolves::Spoor) -> Self {
        self.spoor_floor = Some(floor);
        self
    }

    /// Executes the turn and returns its [`RoutedOutcome`].
    pub async fn send(self) -> Result<RoutedOutcome, PipelineError> {
        let (outcome, _) = self.send_governed().await?;
        Ok(outcome)
    }

    /// Executes the turn and returns both [`RoutedOutcome`] and optional [`PolisGovernanceReport`].
    pub async fn send_governed(
        self,
    ) -> Result<(RoutedOutcome, Option<PolisGovernanceReport>), PipelineError> {
        let mut messages =
            Vec::with_capacity(self.messages.len() + usize::from(self.system_prompt.is_some()));
        if let Some(sys) = self.system_prompt {
            messages.push(ModelMessage::new(Role::System, sys));
        }
        messages.extend(self.messages);
        if messages.is_empty() {
            return Err(PipelineError::InvalidInput(
                "messages must contain at least one message".into(),
            ));
        }
        if self.max_output_tokens == 0 {
            return Err(PipelineError::InvalidInput(
                "max_output_tokens must be >= 1".into(),
            ));
        }
        let route_hint = match self.route_hint {
            Some(ref hint) => ServicePipeline::normalize_route_hint(hint)?,
            None => None,
        };
        let task_group = self
            .task_group
            .map(ValidatedName::new)
            .transpose()
            .map_err(|e| PipelineError::InvalidInput(e.to_string()))?;
        let mut selected = Vec::with_capacity(self.verifiers.len());
        for raw in self.verifiers {
            selected.push(
                ValidatedName::new(raw).map_err(|e| PipelineError::InvalidInput(e.to_string()))?,
            );
        }
        self.options
            .validate()
            .map_err(PipelineError::InvalidInput)?;
        let session = self
            .session
            .unwrap_or_else(|| self.pipeline.allocate_session_id());
        let (request_id, req_lease) = match self.request_id {
            Some(id) => (id, None),
            None => {
                let lease = self.pipeline.allocate_single_lease(session)?;
                let id = lease.id();
                (id, Some(lease))
            }
        };
        let prompt_tokens_upper_bound =
            RoutingPolicy::byte_level_token_upper_bound(&messages, 16, 16);
        let request = ChatRequest {
            session,
            request_id,
            route_hint,
            messages,
            max_output_tokens: self.max_output_tokens,
            max_cost_micro_usd: self.max_cost_micro_usd,
            routing_seed: self
                .routing_seed
                .unwrap_or_else(|| self.pipeline.default_routing_seed(session, request_id)),
            task_group,
            prompt_tokens_upper_bound,
        };
        self.pipeline
            .execute_message_with_options_leased_with_spoor(
                request,
                req_lease.as_ref(),
                &selected,
                &self.inline_verifiers,
                &self.options,
                self.polis_thread_id,
                self.spoor_floor,
            )
            .await
    }
}

/// Fluent builder for multi-sample verified RLVR rollout cohorts via [`ServicePipeline::rollouts`].
pub struct RolloutBuilder<'a> {
    pipeline: &'a ServicePipeline,
    session: Option<SessionId>,
    messages: Vec<ModelMessage>,
    system_prompt: Option<String>,
    samples: u32,
    routes: Vec<String>,
    task_group: Option<String>,
    verifiers: Vec<String>,
    inline_verifiers: Vec<InlineVerifierSpec>,
    max_output_tokens: u32,
    max_cost_micro_usd: Option<u64>,
    base_seed: u64,
    concurrency: usize,
    auto_promote: bool,
    expected_policy_version: Option<u64>,
    spoor_floor: Option<wolves::Spoor>,
}

impl<'a> RolloutBuilder<'a> {
    fn new(pipeline: &'a ServicePipeline, messages: Vec<ModelMessage>) -> Self {
        Self {
            pipeline,
            session: None,
            messages,
            system_prompt: None,
            samples: 4,
            routes: Vec::new(),
            task_group: None,
            verifiers: Vec::new(),
            inline_verifiers: Vec::new(),
            max_output_tokens: 1_024,
            max_cost_micro_usd: None,
            base_seed: 0,
            concurrency: 4,
            auto_promote: false,
            expected_policy_version: None,
            spoor_floor: None,
        }
    }

    /// Prepends a system instruction message.
    pub fn system(mut self, content: impl Into<String>) -> Self {
        self.system_prompt = Some(content.into());
        self
    }

    /// Sets the number of verified rollouts to run (`1..=16`, default `4`).
    pub fn samples(mut self, samples: u32) -> Self {
        self.samples = samples;
        self
    }

    /// Restricts/cycles samples across explicit route IDs or model names.
    pub fn routes<I, S>(mut self, routes: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.routes = routes.into_iter().map(Into::into).collect();
        self
    }

    /// Binds all rollouts to an explicit session ID.
    pub fn session(mut self, session_id: u64) -> Self {
        self.session = Some(SessionId(session_id));
        self
    }

    /// Sets the shared RLVR `task_group` for GRPO/RLOO grouping.
    pub fn task_group(mut self, task_group: impl Into<String>) -> Self {
        self.task_group = Some(task_group.into());
        self
    }

    /// Sets the deterministic base routing seed.
    pub fn seed(mut self, base_seed: u64) -> Self {
        self.base_seed = base_seed;
        self
    }

    /// Sets the maximum output token budget per rollout.
    pub fn max_output_tokens(mut self, tokens: u32) -> Self {
        self.max_output_tokens = tokens;
        self
    }

    /// Enforces a hard micro-USD cost ceiling per rollout.
    pub fn max_cost_micro_usd(mut self, micro_usd: u64) -> Self {
        self.max_cost_micro_usd = Some(micro_usd);
        self
    }

    /// Sets the maximum concurrent rollout dispatches (`1..=8`, default `4`).
    pub fn concurrency(mut self, concurrency: usize) -> Self {
        self.concurrency = concurrency;
        self
    }

    /// When `true`, immediately evaluates and promotes an approved `lupo` policy update.
    pub fn auto_promote(mut self, enable: bool) -> Self {
        self.auto_promote = enable;
        self
    }

    /// Adds a registered verifier ID.
    pub fn verifier(mut self, id: impl Into<String>) -> Self {
        self.verifiers.push(id.into());
        self
    }

    /// Attaches an ad-hoc [`InlineVerifierSpec`].
    pub fn inline_verifier(mut self, spec: InlineVerifierSpec) -> Self {
        self.inline_verifiers.push(spec);
        self
    }

    /// Attaches an inline substring verifier.
    pub fn verify_contains(mut self, substring: impl Into<String>) -> Self {
        self.inline_verifiers.push(InlineVerifierSpec::Contains {
            id: None,
            substring: substring.into(),
            case_sensitive: true,
        });
        self
    }

    /// Attaches an inline JSON required-keys verifier.
    pub fn verify_json_keys<I, S>(mut self, keys: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.inline_verifiers
            .push(InlineVerifierSpec::JsonObjectKeys {
                id: None,
                required_keys: keys.into_iter().map(Into::into).collect(),
            });
        self
    }

    /// Enforces optimistic concurrency on policy promotion when `auto_promote` is enabled.
    pub fn expected_policy_version(mut self, version: u64) -> Self {
        self.expected_policy_version = Some(version);
        self
    }

    /// Sets an optional minimum `wolves::spoor` label floor for ambient cohort context.
    pub fn spoor_floor(mut self, floor: wolves::Spoor) -> Self {
        self.spoor_floor = Some(floor);
        self
    }

    /// Runs the rollout cohort and returns the ranked [`RolloutCohortReport`].
    pub async fn run(self) -> Result<RolloutCohortReport, PipelineError> {
        let mut messages =
            Vec::with_capacity(self.messages.len() + usize::from(self.system_prompt.is_some()));
        if let Some(sys) = self.system_prompt {
            messages.push(ModelMessage::new(Role::System, sys));
        }
        messages.extend(self.messages);
        let task_group = self
            .task_group
            .map(ValidatedName::new)
            .transpose()
            .map_err(|e| PipelineError::InvalidInput(e.to_string()))?;
        let mut selected = Vec::with_capacity(self.verifiers.len());
        for raw in self.verifiers {
            selected.push(
                ValidatedName::new(raw).map_err(|e| PipelineError::InvalidInput(e.to_string()))?,
            );
        }
        self.pipeline
            .run_rollouts(RolloutCohortRequest {
                session: self.session,
                messages,
                samples: self.samples,
                routes: self.routes,
                task_group,
                selected_verifiers: selected,
                inline_verifiers: self.inline_verifiers,
                max_output_tokens: self.max_output_tokens,
                max_cost_micro_usd: self.max_cost_micro_usd,
                base_seed: self.base_seed,
                concurrency: self.concurrency,
                auto_promote: self.auto_promote,
                expected_policy_version: self.expected_policy_version,
                spoor_floor: self.spoor_floor,
            })
            .await
    }
}

/// Fluent builder for bounded closed-loop `loopem` autopilot sessions via [`ServicePipeline::autopilot`].
pub struct AutopilotBuilder<'a> {
    pipeline: &'a ServicePipeline,
    goal: String,
    session: Option<SessionId>,
    first_request_id: Option<RequestId>,
    route_hint: Option<String>,
    task_group: Option<String>,
    verifiers: Vec<String>,
    config: AutopilotConfig,
    spoor_floor: Option<wolves::Spoor>,
}

impl<'a> AutopilotBuilder<'a> {
    fn new(pipeline: &'a ServicePipeline, goal: String) -> Self {
        Self {
            pipeline,
            goal,
            session: None,
            first_request_id: None,
            route_hint: None,
            task_group: None,
            verifiers: Vec::new(),
            config: AutopilotConfig::default(),
            spoor_floor: None,
        }
    }

    /// Binds this autopilot run to an explicit numeric session ID.
    pub fn session(mut self, session_id: u64) -> Self {
        self.session = Some(SessionId(session_id));
        self
    }

    /// Sets the starting request ID for the autopilot session.
    pub fn first_request_id(mut self, request_id: u64) -> Self {
        self.first_request_id = Some(RequestId(request_id));
        self
    }

    /// Pins every turn to a route ID or model name.
    pub fn route(mut self, hint: impl Into<String>) -> Self {
        self.route_hint = Some(hint.into());
        self
    }

    /// Tags all autopilot turns with an RLVR `task_group`.
    pub fn task_group(mut self, task_group: impl Into<String>) -> Self {
        self.task_group = Some(task_group.into());
        self
    }

    /// Adds a registered verifier ID.
    pub fn verifier(mut self, id: impl Into<String>) -> Self {
        self.verifiers.push(id.into());
        self
    }

    /// Sets the maximum turn ceiling.
    pub fn max_turns(mut self, max_turns: u32) -> Self {
        self.config.max_turns = max_turns;
        self
    }

    /// Sets the cumulative token budget ceiling across all turns.
    pub fn max_total_tokens(mut self, tokens: u64) -> Self {
        self.config.max_total_tokens = tokens;
        self
    }

    /// Sets the cumulative micro-USD cost ceiling across all turns.
    pub fn max_total_cost_micro_usd(mut self, micro_usd: u64) -> Self {
        self.config.max_total_cost_micro_usd = micro_usd;
        self
    }

    /// Sets the consecutive verifier failure circuit-breaker threshold.
    pub fn max_consecutive_failures(mut self, failures: u32) -> Self {
        self.config.max_consecutive_failures = failures;
        self
    }

    /// Sets the per-turn output token ceiling.
    pub fn max_output_tokens_per_turn(mut self, tokens: u32) -> Self {
        self.config.max_output_tokens_per_turn = tokens;
        self
    }

    /// Sets the initial minimum `wolves::spoor` label floor for this autopilot session.
    pub fn spoor_floor(mut self, floor: wolves::Spoor) -> Self {
        self.spoor_floor = Some(floor);
        self
    }

    /// Drives the lease-fenced autopilot session to completion or bounded halt.
    pub async fn run(self) -> Result<AutopilotRunReport, PipelineError> {
        let session = self
            .session
            .unwrap_or_else(|| self.pipeline.allocate_session_id());
        let route_hint = match self.route_hint {
            Some(ref hint) => ServicePipeline::normalize_route_hint(hint)?,
            None => None,
        };
        let task_group = self
            .task_group
            .map(ValidatedName::new)
            .transpose()
            .map_err(|e| PipelineError::InvalidInput(e.to_string()))?;
        let mut selected = Vec::with_capacity(self.verifiers.len());
        for raw in self.verifiers {
            selected.push(
                ValidatedName::new(raw).map_err(|e| PipelineError::InvalidInput(e.to_string()))?,
            );
        }
        self.pipeline
            .run_autopilot(AutopilotRunRequest {
                session,
                first_request_id: self.first_request_id,
                goal: self.goal,
                route_hint,
                task_group,
                selected_verifiers: selected,
                config: self.config,
                spoor_floor: self.spoor_floor,
            })
            .await
    }
}

/// Fluent builder for executing a bounded, Wolfgang-guarded tool-using agent loop.
pub struct AgentBuilder<'a> {
    pipeline: &'a ServicePipeline,
    session: Option<SessionId>,
    goal: String,
    system_prompt: Option<String>,
    initial_messages: Vec<ModelMessage>,
    route_or_model: Option<String>,
    task_group: Option<String>,
    verifiers: Vec<String>,
    inline_verifiers: Vec<InlineVerifierSpec>,
    allowed_tools: Option<Vec<String>>,
    max_steps: u32,
    max_tool_calls: u32,
    max_output_tokens: u32,
    max_cost_micro_usd: Option<u64>,
    temperature: Option<f64>,
    top_p: Option<f64>,
    routing_seed: u64,
    spoor_floor: Option<wolves::Spoor>,
    tool_clearances: std::collections::BTreeMap<String, wolves::Clearance>,
    allow_external_egress: bool,
}

impl<'a> AgentBuilder<'a> {
    fn new(pipeline: &'a ServicePipeline, goal: String) -> Self {
        Self {
            pipeline,
            session: None,
            goal,
            system_prompt: None,
            initial_messages: Vec::new(),
            route_or_model: None,
            task_group: None,
            verifiers: Vec::new(),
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
            tool_clearances: std::collections::BTreeMap::new(),
            allow_external_egress: false,
        }
    }

    /// Sets an explicit session identifier.
    pub fn session(mut self, session_id: u64) -> Self {
        self.session = Some(SessionId(session_id));
        self
    }

    /// Sets the system prompt guiding the agent.
    pub fn system(mut self, content: impl Into<String>) -> Self {
        self.system_prompt = Some(content.into());
        self
    }

    /// Prepends prior conversation messages before the goal prompt.
    pub fn messages(mut self, messages: Vec<ModelMessage>) -> Self {
        self.initial_messages = messages;
        self
    }

    /// Pins every step to a specific route ID or model name.
    pub fn route(mut self, route_or_model: impl Into<String>) -> Self {
        self.route_or_model = Some(route_or_model.into());
        self
    }

    /// Tags all step episodes under `task_group` for RLVR `lupo` grouping.
    pub fn task_group(mut self, task_group: impl Into<String>) -> Self {
        self.task_group = Some(task_group.into());
        self
    }

    /// Restricts the agent to an explicit allowlist of tool names.
    pub fn allow_tools<I, S>(mut self, tools: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.allowed_tools = Some(tools.into_iter().map(Into::into).collect());
        self
    }

    /// Sets the maximum model turns executed (`1..=16`).
    pub fn max_steps(mut self, steps: u32) -> Self {
        self.max_steps = steps;
        self
    }

    /// Sets the maximum cumulative tool invocations across all steps (`1..=32`).
    pub fn max_tool_calls(mut self, calls: u32) -> Self {
        self.max_tool_calls = calls;
        self
    }

    /// Sets the maximum output token budget per model turn.
    pub fn max_output_tokens(mut self, tokens: u32) -> Self {
        self.max_output_tokens = tokens;
        self
    }

    /// Sets a cumulative micro-USD cost ceiling across the entire agent run.
    pub fn max_cost_micro_usd(mut self, micro_usd: u64) -> Self {
        self.max_cost_micro_usd = Some(micro_usd);
        self
    }

    /// Sets the sampling temperature (`0.0..=2.0`).
    pub fn temperature(mut self, temperature: f64) -> Self {
        self.temperature = Some(temperature);
        self
    }

    /// Sets the nucleus sampling parameter (`0.0..=1.0`).
    pub fn top_p(mut self, top_p: f64) -> Self {
        self.top_p = Some(top_p);
        self
    }

    /// Sets the deterministic base routing seed.
    pub fn seed(mut self, seed: u64) -> Self {
        self.routing_seed = seed;
        self
    }

    /// Adds a registered RLVR verifier ID executed on every step.
    pub fn verifier(mut self, id: impl Into<String>) -> Self {
        self.verifiers.push(id.into());
        self
    }

    /// Attaches an ad-hoc [`InlineVerifierSpec`] executed on every step.
    pub fn inline_verifier(mut self, spec: InlineVerifierSpec) -> Self {
        self.inline_verifiers.push(spec);
        self
    }

    /// Sets the starting `wolves::spoor` floor for the agent's raise-only [`wolves::Trail`].
    pub fn spoor_floor(mut self, floor: wolves::Spoor) -> Self {
        self.spoor_floor = Some(floor);
        self
    }

    /// Monotonically attenuates the sink [`wolves::Clearance`] for `tool_name` during this run.
    pub fn attenuate_tool_clearance(
        mut self,
        tool_name: impl Into<String>,
        clearance: wolves::Clearance,
    ) -> Self {
        let name = tool_name.into();
        self.tool_clearances
            .entry(name)
            .and_modify(|existing| *existing = existing.attenuate(clearance))
            .or_insert(clearance);
        self
    }

    /// Explicitly grants or revokes [`wolves::Capability::DataEgress`] for invoking
    /// [`wolves::Reach::External`] tools during this agent run (defaults to `false`).
    pub fn allow_external_egress(mut self, allow: bool) -> Self {
        self.allow_external_egress = allow;
        self
    }

    /// Runs the bounded tool-using agent loop and returns the traceable [`AgentRunReport`].
    pub async fn run(self) -> Result<AgentRunReport, PipelineError> {
        let route_hint = match self.route_or_model {
            Some(ref hint) => self.pipeline.resolve_route_or_model(hint)?,
            None => None,
        };
        let task_group = self
            .task_group
            .map(ValidatedName::new)
            .transpose()
            .map_err(|e| PipelineError::InvalidInput(e.to_string()))?;
        let mut selected = Vec::with_capacity(self.verifiers.len());
        for raw in self.verifiers {
            selected.push(
                ValidatedName::new(raw).map_err(|e| PipelineError::InvalidInput(e.to_string()))?,
            );
        }
        self.pipeline
            .run_agent(AgentRunRequest {
                session: self.session,
                goal: self.goal,
                system_prompt: self.system_prompt,
                initial_messages: self.initial_messages,
                route_hint,
                task_group,
                selected_verifiers: selected,
                inline_verifiers: self.inline_verifiers,
                allowed_tools: self.allowed_tools,
                max_steps: self.max_steps,
                max_tool_calls: self.max_tool_calls,
                max_output_tokens: self.max_output_tokens,
                max_cost_micro_usd: self.max_cost_micro_usd,
                temperature: self.temperature,
                top_p: self.top_p,
                routing_seed: self.routing_seed,
                spoor_floor: self.spoor_floor,
                tool_clearances: self.tool_clearances,
                allow_external_egress: self.allow_external_egress,
            })
            .await
    }
}

/// Fluent builder for running a multi-route RLVR benchmark suite via [`ServicePipeline::eval`].
pub struct EvalBuilder<'a> {
    pipeline: &'a ServicePipeline,
    suite_name: String,
    routes: Vec<String>,
    cases: Vec<EvalCase>,
    verify: Vec<VerifyRule>,
    max_output_tokens: u32,
    max_cost_micro_usd: Option<u64>,
    max_cost_usd: Option<f64>,
    concurrency: usize,
    seed: u64,
    auto_promote: bool,
    expected_policy_version: Option<u64>,
    spoor_floor: Option<crate::tools::AgentSpoorSnapshot>,
}

impl<'a> EvalBuilder<'a> {
    fn new(pipeline: &'a ServicePipeline, suite_name: String) -> Self {
        Self {
            pipeline,
            suite_name,
            routes: Vec::new(),
            cases: Vec::new(),
            verify: Vec::new(),
            max_output_tokens: 1_024,
            max_cost_micro_usd: None,
            max_cost_usd: None,
            concurrency: 4,
            seed: 1,
            auto_promote: false,
            expected_policy_version: None,
            spoor_floor: None,
        }
    }

    /// Restricts evaluation to explicit route IDs or model names (empty = all enabled routes).
    pub fn routes<I, S>(mut self, routes: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.routes = routes.into_iter().map(Into::into).collect();
        self
    }

    /// Appends one prompt-based evaluation case with case-specific [`VerifyRule`]s.
    pub fn case(
        mut self,
        id: impl Into<String>,
        prompt: impl Into<String>,
        verify: Vec<VerifyRule>,
    ) -> Self {
        self.cases.push(EvalCase {
            id: Some(id.into()),
            system: None,
            prompt: Some(prompt.into()),
            messages: Vec::new(),
            verify,
            max_output_tokens: None,
            max_cost_micro_usd: None,
            max_cost_usd: None,
            spoor_floor: None,
        });
        self
    }

    /// Appends one prompt-based evaluation case with an explicit per-case `wolves::spoor` floor.
    pub fn case_with_spoor(
        mut self,
        id: impl Into<String>,
        prompt: impl Into<String>,
        verify: Vec<VerifyRule>,
        floor: wolves::Spoor,
    ) -> Self {
        self.cases.push(EvalCase {
            id: Some(id.into()),
            system: None,
            prompt: Some(prompt.into()),
            messages: Vec::new(),
            verify,
            max_output_tokens: None,
            max_cost_micro_usd: None,
            max_cost_usd: None,
            spoor_floor: Some(crate::tools::AgentSpoorSnapshot::from_spoor(floor)),
        });
        self
    }

    /// Appends a raw [`EvalCase`] with full multi-turn and per-case budget control.
    pub fn push_case(mut self, case: EvalCase) -> Self {
        self.cases.push(case);
        self
    }

    /// Attaches a suite-level [`VerifyRule`] applied to every case.
    pub fn verify(mut self, rule: VerifyRule) -> Self {
        self.verify.push(rule);
        self
    }

    /// Sets the default per-case output token cap.
    pub fn max_output_tokens(mut self, tokens: u32) -> Self {
        self.max_output_tokens = tokens;
        self
    }

    /// Sets a default per-case USD cost ceiling (e.g. `0.02`).
    pub fn max_cost_usd(mut self, usd: f64) -> Self {
        self.max_cost_usd = Some(usd);
        self
    }

    /// Sets the maximum concurrent evaluations (`1..=8`).
    pub fn concurrency(mut self, concurrency: usize) -> Self {
        self.concurrency = concurrency;
        self
    }

    /// Sets the deterministic base routing seed.
    pub fn seed(mut self, seed: u64) -> Self {
        self.seed = seed;
        self
    }

    /// Automatically evaluates `lupo` and promotes approved policy updates when finished.
    pub fn auto_promote(mut self, enable: bool) -> Self {
        self.auto_promote = enable;
        self
    }

    /// Enforces optimistic concurrency on policy promotion when `auto_promote` is enabled.
    pub fn expected_policy_version(mut self, version: u64) -> Self {
        self.expected_policy_version = Some(version);
        self
    }

    /// Sets the suite-wide minimum `wolves::spoor` information-flow floor.
    pub fn spoor_floor(mut self, floor: wolves::Spoor) -> Self {
        self.spoor_floor = Some(crate::tools::AgentSpoorSnapshot::from_spoor(floor));
        self
    }

    /// Executes the benchmark suite and returns the certified [`EvalSuiteReport`].
    pub async fn run(self) -> Result<EvalSuiteReport, PipelineError> {
        self.pipeline
            .run_eval(EvalSuiteRequest {
                suite_name: self.suite_name,
                routes: self.routes,
                cases: self.cases,
                verify: self.verify,
                max_output_tokens: self.max_output_tokens,
                max_cost_micro_usd: self.max_cost_micro_usd,
                max_cost_usd: self.max_cost_usd,
                concurrency: self.concurrency,
                seed: self.seed,
                auto_promote: self.auto_promote,
                expected_policy_version: self.expected_policy_version,
                spoor_floor: self.spoor_floor,
            })
            .await
    }
}

impl ServicePipeline {
    /// Returns a fluent [`LupumBuilder`] for configuring providers, routes, verifiers, and storage.
    pub fn builder() -> LupumBuilder {
        LupumBuilder::new()
    }

    /// Starts building one metered, verified turn from a single user `prompt`.
    pub fn turn(&self, prompt: impl Into<String>) -> TurnBuilder<'_> {
        TurnBuilder::new(self, vec![ModelMessage::new(Role::User, prompt.into())])
    }

    /// Starts building one metered, verified turn from an explicit message sequence.
    pub fn turn_messages(&self, messages: Vec<ModelMessage>) -> TurnBuilder<'_> {
        TurnBuilder::new(self, messages)
    }

    /// Starts building a concurrent multi-sample RLVR rollout cohort from a user `prompt`.
    pub fn rollouts(&self, prompt: impl Into<String>) -> RolloutBuilder<'_> {
        RolloutBuilder::new(self, vec![ModelMessage::new(Role::User, prompt.into())])
    }

    /// Starts building a concurrent multi-sample RLVR rollout cohort from explicit `messages`.
    pub fn rollouts_messages(&self, messages: Vec<ModelMessage>) -> RolloutBuilder<'_> {
        RolloutBuilder::new(self, messages)
    }

    /// Starts building a bounded closed-loop `loopem` autopilot run for `goal`.
    pub fn autopilot(&self, goal: impl Into<String>) -> AutopilotBuilder<'_> {
        AutopilotBuilder::new(self, goal.into())
    }

    /// Starts building a bounded, Wolfgang-guarded tool-using agent run for `goal`.
    pub fn agent(&self, goal: impl Into<String>) -> AgentBuilder<'_> {
        AgentBuilder::new(self, goal.into())
    }

    /// Starts building a multi-route RLVR benchmark & evaluation suite named `suite_name`.
    pub fn eval(&self, suite_name: impl Into<String>) -> EvalBuilder<'_> {
        EvalBuilder::new(self, suite_name.into())
    }
}

fn read_env_secret(provider: &ValidatedName, env_key: &str) -> Result<String, ConfigError> {
    if env_key.trim().is_empty() {
        return Err(ConfigError::Validation(format!(
            "provider {provider} requires non-empty secret env var name"
        )));
    }
    let val = std::env::var(env_key).map_err(|_| {
        ConfigError::Validation(format!(
            "provider {provider} requires unset env var {env_key}"
        ))
    })?;
    if val.trim().is_empty() {
        return Err(ConfigError::Validation(format!(
            "provider {provider} env var {env_key} is empty"
        )));
    }
    Ok(val)
}

fn stable_hash_u64(bytes: &[u8]) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for &b in bytes {
        hash ^= u64::from(b);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    hash
}
