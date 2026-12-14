//! Validated JSON configuration loading for the `lupum` gateway binary.
//!
//! Secrets are never stored inline in configuration files: upstream HTTP providers
//! reference bearer tokens strictly by environment variable name (`bearer_token_env`).

use std::collections::BTreeSet;
use std::fmt;
use std::io::Read;
use std::path::Path;
use std::sync::Arc;
use std::time::Duration;

use loup::{Epoch, PolicyVersion, RouteTarget, RoutingPolicy, ValidatedName};
use serde::Deserialize;

use crate::pipeline::{GatewayConfig, PipelineError, ServicePipeline};
use crate::provider::{
    DeterministicLocalProvider, OpenAiCompatibleConfig, OpenAiCompatibleProvider, ProviderError,
    ProviderRegistry,
};
use crate::storage::{FilePartitionStorage, MemoryPartitionStorage};
use crate::verifier::{
    ContainsTokenVerifier, JsonObjectKeysVerifier, NonEmptyResponseVerifier, RlvrVerifier,
    VerifierRegistry,
};

/// Maximum JSON configuration file size loaded from disk (256 KiB).
pub const MAX_CONFIG_FILE_BYTES: usize = 256 * 1024;

/// Errors returned while reading or validating a gateway configuration file.
#[derive(Debug)]
pub enum ConfigError {
    /// Reading the configuration file failed.
    Io(std::io::Error),
    /// Configuration file exceeded [`MAX_CONFIG_FILE_BYTES`].
    FileTooLarge {
        /// Observed file length in bytes.
        len: usize,
    },
    /// JSON syntax or schema mismatch.
    Parse(serde_json::Error),
    /// Domain identifier or provider configuration validation failed.
    Validation(String),
    /// Underlying pipeline initialization error.
    Pipeline(PipelineError),
}

impl fmt::Display for ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(err) => write!(f, "failed to read config file: {err}"),
            Self::FileTooLarge { len } => write!(
                f,
                "config file size {len} bytes exceeds ceiling {MAX_CONFIG_FILE_BYTES}"
            ),
            Self::Parse(err) => write!(f, "invalid config JSON: {err}"),
            Self::Validation(msg) => write!(f, "invalid gateway config: {msg}"),
            Self::Pipeline(err) => err.fmt(f),
        }
    }
}

impl std::error::Error for ConfigError {}

impl From<PipelineError> for ConfigError {
    fn from(value: PipelineError) -> Self {
        Self::Pipeline(value)
    }
}

impl From<ProviderError> for ConfigError {
    fn from(value: ProviderError) -> Self {
        Self::Validation(value.to_string())
    }
}

/// Declarative storage backend specification.
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum StorageSpec {
    /// Ephemeral in-memory partitioned log.
    #[default]
    Memory,
    /// Crash-safe SHA-256 framed local write-ahead log inside `dir`.
    FileWal {
        /// Filesystem directory holding `epoch.meta` and `partition.wal`.
        dir: String,
    },
}

/// Top-level JSON configuration file for `lupum`.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GatewayFileConfig {
    /// Initial monotonic policy version (`>= 1`).
    #[serde(default = "default_policy_version")]
    pub policy_version: u64,
    /// Maximum retained episodes in memory.
    #[serde(default = "default_retained_episodes")]
    pub max_retained_episodes: usize,
    /// Maximum HTTP request body bytes accepted by the gateway.
    #[serde(default = "default_max_http_body_bytes")]
    pub max_http_body_bytes: usize,
    /// Storage backend (`memory` by default, or `file_wal` for durable crash-safe restarts).
    #[serde(default)]
    pub storage: StorageSpec,
    /// Registered model providers.
    pub providers: Vec<ProviderSpec>,
    /// Ordered candidate routes.
    pub routes: Vec<RouteSpec>,
    /// Optional RLVR verifiers attached to every turn unless overridden per request.
    #[serde(default)]
    pub verifiers: Vec<VerifierSpec>,
}

const fn default_policy_version() -> u64 {
    1
}
const fn default_retained_episodes() -> usize {
    4_096
}
const fn default_max_http_body_bytes() -> usize {
    512 * 1024
}

/// Declarative provider specification.
#[derive(Clone, Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum ProviderSpec {
    /// Zero-network deterministic local provider.
    Local {
        /// Provider identifier.
        name: String,
        /// Reply prefix tag.
        #[serde(default = "default_local_prefix")]
        prefix: String,
    },
    /// OpenAI-compatible HTTP/1.1 `/v1/chat/completions` provider.
    OpenAiHttp {
        /// Provider identifier.
        name: String,
        /// Plain HTTP endpoint URI (`http://<host>:<port>/v1/chat/completions`).
        endpoint_uri: String,
        /// Optional environment variable name holding a bearer token (never inline secrets).
        #[serde(default)]
        bearer_token_env: Option<String>,
        /// Per-request timeout in milliseconds.
        #[serde(default = "default_timeout_ms")]
        timeout_ms: u64,
        /// Maximum response body bytes read from upstream.
        #[serde(default = "default_max_response_bytes")]
        max_response_bytes: usize,
    },
}

fn default_local_prefix() -> String {
    "lupum-local".to_owned()
}
const fn default_timeout_ms() -> u64 {
    30_000
}
const fn default_max_response_bytes() -> usize {
    1024 * 1024
}

/// Declarative route specification.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RouteSpec {
    /// Stable route identifier.
    pub route_id: String,
    /// Registered provider name.
    pub provider: String,
    /// Upstream model identifier.
    pub model: String,
    /// Context ceiling in tokens.
    #[serde(default = "default_max_context")]
    pub max_context_tokens: u32,
    /// Input cost in micro-USD per 1,000 tokens.
    #[serde(default)]
    pub cost_in_micro_usd_per_1k: u64,
    /// Output cost in micro-USD per 1,000 tokens.
    #[serde(default)]
    pub cost_out_micro_usd_per_1k: u64,
    /// Routing selection weight.
    #[serde(default = "default_weight")]
    pub weight: u32,
    /// Whether this route starts enabled.
    #[serde(default = "default_enabled")]
    pub enabled: bool,
}

const fn default_max_context() -> u32 {
    32_768
}
const fn default_weight() -> u32 {
    10
}
const fn default_enabled() -> bool {
    true
}

/// Declarative RLVR verifier specification.
#[derive(Clone, Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum VerifierSpec {
    /// Checks reply has at least `min_chars` non-whitespace characters.
    NonEmpty {
        /// Minimum non-whitespace length.
        #[serde(default = "default_min_chars")]
        min_chars: usize,
    },
    /// Checks reply contains an exact required substring.
    ContainsToken {
        /// Validated verifier ID.
        id: String,
        /// Substring required in model response.
        required_substring: String,
    },
    /// Checks reply parses as a JSON object containing every key in `required_keys`.
    JsonObjectKeys {
        /// Validated verifier ID.
        id: String,
        /// Required top-level JSON object keys.
        required_keys: Vec<String>,
    },
}

const fn default_min_chars() -> usize {
    1
}

impl GatewayFileConfig {
    /// Reads and parses a bounded JSON gateway config file from `path`.
    pub fn from_file(path: &Path) -> Result<Self, ConfigError> {
        let file = std::fs::File::open(path).map_err(ConfigError::Io)?;
        let limit = MAX_CONFIG_FILE_BYTES as u64;
        let mut bytes = Vec::new();
        file.take(limit.saturating_add(1))
            .read_to_end(&mut bytes)
            .map_err(ConfigError::Io)?;
        if bytes.len() > MAX_CONFIG_FILE_BYTES {
            return Err(ConfigError::FileTooLarge { len: bytes.len() });
        }
        Self::from_json_slice(&bytes)
    }

    /// Parses a JSON gateway config from a byte slice.
    pub fn from_json_slice(bytes: &[u8]) -> Result<Self, ConfigError> {
        if bytes.len() > MAX_CONFIG_FILE_BYTES {
            return Err(ConfigError::FileTooLarge { len: bytes.len() });
        }
        serde_json::from_slice(bytes).map_err(ConfigError::Parse)
    }

    /// Validates all providers, routes, and verifiers and builds a live [`ServicePipeline`].
    pub fn build_pipeline(&self) -> Result<ServicePipeline, ConfigError> {
        if self.policy_version == 0 {
            return Err(ConfigError::Validation(
                "policy_version must be >= 1".into(),
            ));
        }
        if self.max_retained_episodes == 0 {
            return Err(ConfigError::Validation(
                "max_retained_episodes must be >= 1".into(),
            ));
        }
        if !(1024..=16 * 1024 * 1024).contains(&self.max_http_body_bytes) {
            return Err(ConfigError::Validation(
                "max_http_body_bytes must be within 1024..=16777216".into(),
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
        for spec in &self.providers {
            match spec {
                ProviderSpec::Local { name, prefix } => {
                    let valid = ValidatedName::new(name.clone())
                        .map_err(|e| ConfigError::Validation(e.to_string()))?;
                    if !provider_names.insert(valid.as_str().to_owned()) {
                        return Err(ConfigError::Validation(format!(
                            "duplicate provider {valid}"
                        )));
                    }
                    providers.register(Arc::new(DeterministicLocalProvider::new(
                        valid,
                        prefix.clone(),
                    )));
                }
                ProviderSpec::OpenAiHttp {
                    name,
                    endpoint_uri,
                    bearer_token_env,
                    timeout_ms,
                    max_response_bytes,
                } => {
                    let valid = ValidatedName::new(name.clone())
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
                        Some(env_key) if env_key.trim().is_empty() => {
                            return Err(ConfigError::Validation(format!(
                                "provider {valid} has empty bearer_token_env"
                            )));
                        }
                        Some(env_key) => {
                            let val = std::env::var(env_key).map_err(|_| {
                                ConfigError::Validation(format!(
                                    "provider {valid} requires unset env var {env_key}"
                                ))
                            })?;
                            if val.is_empty() {
                                return Err(ConfigError::Validation(format!(
                                    "provider {valid} env var {env_key} is empty"
                                )));
                            }
                            Some(val)
                        }
                        None => None,
                    };
                    if *timeout_ms == 0 {
                        return Err(ConfigError::Validation(format!(
                            "provider {valid} requires timeout_ms > 0"
                        )));
                    }
                    if *max_response_bytes < 1024 || *max_response_bytes > 16 * 1024 * 1024 {
                        return Err(ConfigError::Validation(format!(
                            "provider {valid} requires max_response_bytes in 1024..=16777216"
                        )));
                    }
                    let adapter = OpenAiCompatibleProvider::try_new(OpenAiCompatibleConfig {
                        name: valid,
                        endpoint_uri: uri,
                        bearer_token,
                        timeout: Duration::from_millis(*timeout_ms),
                        max_response_bytes: *max_response_bytes,
                    })?;
                    providers.register(Arc::new(adapter));
                }
            }
        }

        let mut targets = Vec::with_capacity(self.routes.len());
        let mut route_ids = BTreeSet::new();
        for route in &self.routes {
            let route_id = ValidatedName::new(route.route_id.clone())
                .map_err(|e| ConfigError::Validation(e.to_string()))?;
            if !route_ids.insert(route_id.as_str().to_owned()) {
                return Err(ConfigError::Validation(format!(
                    "duplicate route_id {route_id}"
                )));
            }
            let provider = ValidatedName::new(route.provider.clone())
                .map_err(|e| ConfigError::Validation(e.to_string()))?;
            if !provider_names.contains(provider.as_str()) {
                return Err(ConfigError::Validation(format!(
                    "route {route_id} references unknown provider {provider}"
                )));
            }
            let model = ValidatedName::new(route.model.clone())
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
        let mut verifier_ids = BTreeSet::new();
        if self.verifiers.is_empty() {
            verifiers.register(Arc::new(NonEmptyResponseVerifier::new(1)));
        } else {
            for spec in &self.verifiers {
                match spec {
                    VerifierSpec::NonEmpty { min_chars } => {
                        let v = NonEmptyResponseVerifier::new(*min_chars);
                        if !verifier_ids.insert(v.id().as_str().to_owned()) {
                            return Err(ConfigError::Validation(format!(
                                "duplicate verifier {}",
                                v.id()
                            )));
                        }
                        verifiers.register(Arc::new(v));
                    }
                    VerifierSpec::ContainsToken {
                        id,
                        required_substring,
                    } => {
                        let valid_id = ValidatedName::new(id.clone())
                            .map_err(|e| ConfigError::Validation(e.to_string()))?;
                        if !verifier_ids.insert(valid_id.as_str().to_owned()) {
                            return Err(ConfigError::Validation(format!(
                                "duplicate verifier {valid_id}"
                            )));
                        }
                        verifiers.register(Arc::new(ContainsTokenVerifier::new(
                            valid_id,
                            required_substring.clone(),
                        )));
                    }
                    VerifierSpec::JsonObjectKeys { id, required_keys } => {
                        let valid_id = ValidatedName::new(id.clone())
                            .map_err(|e| ConfigError::Validation(e.to_string()))?;
                        if !verifier_ids.insert(valid_id.as_str().to_owned()) {
                            return Err(ConfigError::Validation(format!(
                                "duplicate verifier {valid_id}"
                            )));
                        }
                        verifiers.register(Arc::new(JsonObjectKeysVerifier::new(
                            valid_id,
                            required_keys.clone(),
                        )));
                    }
                }
            }
        }

        let gw_cfg = GatewayConfig {
            max_retained_episodes: self.max_retained_episodes,
            max_http_body_bytes: self.max_http_body_bytes,
            ..GatewayConfig::default()
        };
        let policy = RoutingPolicy {
            version: PolicyVersion(self.policy_version),
            targets,
        };
        match &self.storage {
            StorageSpec::Memory => {
                let storage =
                    MemoryPartitionStorage::new(Epoch(0), gw_cfg.partition.max_record_bytes)
                        .with_dedup_limits(
                            gw_cfg.partition.dedup_window_capacity,
                            gw_cfg.partition.max_dedup_sessions,
                        );
                Ok(ServicePipeline::open_memory(
                    gw_cfg, storage, policy, providers, verifiers,
                )?)
            }
            StorageSpec::FileWal { dir } => {
                if dir.trim().is_empty() {
                    return Err(ConfigError::Validation(
                        "file_wal storage dir must be non-empty".into(),
                    ));
                }
                let wal = FilePartitionStorage::open(dir, gw_cfg.partition.max_record_bytes)
                    .map_err(|err| ConfigError::Validation(err.to_string()))?
                    .with_dedup_limits(
                        gw_cfg.partition.dedup_window_capacity,
                        gw_cfg.partition.max_dedup_sessions,
                    );
                Ok(ServicePipeline::open_file_wal(
                    gw_cfg, wal, policy, providers, verifiers,
                )?)
            }
        }
    }
}
