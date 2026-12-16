//! Validated JSON configuration loading for the `lupum` gateway binary.
//!
//! Secrets are never stored inline in configuration files: upstream HTTP providers
//! reference bearer tokens strictly by environment variable name (`bearer_token_env`).

use std::collections::BTreeSet;
use std::fmt;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Duration;

use loup::{Epoch, PolicyVersion, RouteTarget, RoutingPolicy, ValidatedName};
use serde::Deserialize;

use crate::helena::{HelenaAudioVerifier, find_helena_challenge};
use crate::marcellus::{MarcellusDesignVerifier, find_challenge};
use crate::pipeline::{EthosConfig, GatewayConfig, PipelineError, PolisConfig, ServicePipeline};
use crate::plethos::PlethosConfig;
use crate::provider::{
    DeterministicLocalProvider, OpenAiCompatibleConfig, OpenAiCompatibleProvider, ProviderError,
    ProviderRegistry,
};
use crate::storage::{FilePartitionStorage, MemoryPartitionStorage};
use crate::verifier::{
    CargoVerifier, CargoVerifierConfig, CargoVerifyMode, ContainsTokenVerifier,
    JsonObjectKeysVerifier, LeanProofVerifier, LeanVerifierConfig, MarcellusPhysicsConfig,
    MarcellusPhysicsVerifier, NonEmptyResponseVerifier, PhysicsReceiptBounds, PhysicsSolverKind,
    RlvrVerifier, VerifierRegistry,
};
use crate::wolfgang::{
    DEFAULT_MAX_SCAN_BYTES, SecurityAction, WolfgangConfig, WolfgangSecurityVerifier,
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
    /// Optional `wolfgang` cybersecurity policy applied at gateway ingress and egress.
    #[serde(default)]
    pub wolfgang: Option<WolfgangConfig>,
    /// Optional Polis coordination ledger configuration.
    #[serde(default)]
    pub polis: PolisConfig,
    /// Optional Ethos decision-auditing and misalignment ledger configuration.
    #[serde(default)]
    pub ethos: EthosConfig,
    /// Optional Plethos capability-gated archive and slim S3 object storage configuration.
    #[serde(default)]
    pub plethos: PlethosConfig,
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
    /// Runs Lean 4 / MerCI proof verification on a candidate proof extracted from the reply.
    LeanProof {
        /// Validated verifier ID (for example `lean-proof` or `merci-lean`).
        id: String,
        /// Executable name or path (`"lean"`, `"lake"`, `"merci"`, etc.).
        #[serde(default = "default_lean_command")]
        command: String,
        /// Fixed prefix arguments passed ahead of the temporary `.lean` file path.
        #[serde(default)]
        args: Vec<String>,
        /// Optional Lake / MerCI working directory.
        #[serde(default)]
        working_dir: Option<String>,
        /// Per-invocation wall-clock timeout in milliseconds (`100..=120000`).
        #[serde(default = "default_lean_timeout_ms")]
        timeout_ms: u64,
        /// Maximum candidate source bytes accepted (`64..=262144`).
        #[serde(default = "default_lean_max_source_bytes")]
        max_source_bytes: usize,
        /// Reject `sorry`, `admit`, and unsound axiom declarations even on exit 0.
        #[serde(default = "default_forbid_sorry")]
        forbid_sorry: bool,
    },
    /// Runs scoped `cargo check` or `cargo test` against an explicit manifest and package.
    Cargo {
        /// Validated verifier ID (for example `cargo-test-wolfgang`).
        id: String,
        /// Closed verification mode (`"check"` or `"test"`).
        #[serde(default = "default_cargo_mode")]
        mode: CargoModeSpec,
        /// Path to the target `Cargo.toml`.
        manifest_path: String,
        /// Validated crate package name passed after `--package`.
        package: String,
        /// Optional validated test filter passed after `--` in `"test"` mode.
        #[serde(default)]
        test_filter: Option<String>,
        /// Optional cargo executable name or path (defaults to `"cargo"`).
        #[serde(default = "default_cargo_bin")]
        cargo_bin: String,
        /// Per-invocation wall-clock timeout in milliseconds (`100..=300000`).
        #[serde(default = "default_cargo_timeout_ms")]
        timeout_ms: u64,
    },
    /// Deterministic `wolfgang` cybersecurity verifier checking model replies for leaked
    /// secrets, prompt-injection reflection, or exploit payloads.
    WolfgangSecurity {
        /// Validated verifier ID (defaults to `"wolfgang-security"`).
        #[serde(default = "default_wolfgang_verifier_id")]
        id: String,
        /// Flag sensitive credentials/PII leaked in model output.
        #[serde(default = "default_true")]
        check_sensitive: bool,
        /// Also flag email addresses in model output when `check_sensitive` is enabled.
        #[serde(default)]
        mask_emails: bool,
        /// Flag prompt-injection markers in model output.
        #[serde(default = "default_true")]
        check_prompt_injection: bool,
        /// Flag positively identifiable exploit payloads in model output.
        #[serde(default = "default_true")]
        check_exploits: bool,
        /// Maximum UTF-8 prefix bytes scanned per response (`256..=1048576`).
        #[serde(default = "default_wolfgang_scan_bytes")]
        max_scan_bytes: usize,
    },
    /// Deterministic Marcellus physics RLVR verifier checking `navier`, `max`, or `mhd`
    /// conservation, residual, and energy-ledger step receipts.
    MarcellusPhysics {
        /// Validated verifier ID (for example `"marcellus-navier"`, `"marcellus-max"`, `"marcellus-mhd"`).
        id: String,
        /// Target Marcellus solver family (`"navier"`, `"max"`, or `"mhd"`).
        solver: PhysicsSolverKind,
        /// Maximum allowed mass/amount drift (`navier`).
        #[serde(default = "default_physics_tolerance")]
        max_mass_drift: f64,
        /// Maximum allowed divergence residual (`navier`, `mhd`).
        #[serde(default = "default_physics_tolerance")]
        max_divergence_residual: f64,
        /// Maximum allowed Stokes momentum residual (`mhd`).
        #[serde(default = "default_physics_tolerance")]
        max_momentum_residual: f64,
        /// Maximum allowed steady-circuit current residual in amperes (`max`, `mhd`).
        #[serde(default = "default_physics_tolerance")]
        max_current_residual_amperes: f64,
        /// Maximum allowed energy or port-heat balance defect (`max`, `mhd`).
        #[serde(default = "default_physics_tolerance")]
        max_energy_balance_defect: f64,
    },
    /// Executable Marcellus physics & circuit design RLVR verifier solving submitted JSON designs
    /// against a named built-in challenge (`max`, `navier`, or `mhd`).
    MarcellusDesign {
        /// Optional validated verifier ID (defaults to `"marcellus-design-<challenge_id>"`).
        #[serde(default)]
        id: Option<String>,
        /// Built-in challenge identifier (for example `"max-voltage-divider"`).
        challenge_id: String,
    },
    /// Executable Helena audio, voice formant, and acoustic alerting RLVR verifier scoring
    /// submitted JSON waveform designs via 4-band Haar wavelets and MR-STFT.
    HelenaAudio {
        /// Optional validated verifier ID (defaults to `"helena-audio-<challenge_id>"`).
        #[serde(default)]
        id: Option<String>,
        /// Built-in Helena challenge identifier (for example `"helena-sla-alert-beacon"`).
        challenge_id: String,
    },
}

/// Declarative Cargo verifier mode (`check` or `test`).
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "snake_case")]
pub enum CargoModeSpec {
    /// Run `cargo check`.
    Check,
    /// Run `cargo test`.
    Test,
}

const fn default_min_chars() -> usize {
    1
}
fn default_lean_command() -> String {
    String::from("lean")
}
const fn default_lean_timeout_ms() -> u64 {
    15_000
}
const fn default_lean_max_source_bytes() -> usize {
    64 * 1024
}
const fn default_forbid_sorry() -> bool {
    true
}
const fn default_cargo_mode() -> CargoModeSpec {
    CargoModeSpec::Test
}
fn default_cargo_bin() -> String {
    String::from("cargo")
}
const fn default_cargo_timeout_ms() -> u64 {
    60_000
}
fn default_wolfgang_verifier_id() -> String {
    String::from("wolfgang-security")
}
const fn default_true() -> bool {
    true
}
const fn default_wolfgang_scan_bytes() -> usize {
    DEFAULT_MAX_SCAN_BYTES
}
const fn default_physics_tolerance() -> f64 {
    1e-6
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
                    VerifierSpec::LeanProof {
                        id,
                        command,
                        args,
                        working_dir,
                        timeout_ms,
                        max_source_bytes,
                        forbid_sorry,
                    } => {
                        let valid_id = ValidatedName::new(id.clone())
                            .map_err(|e| ConfigError::Validation(e.to_string()))?;
                        if !verifier_ids.insert(valid_id.as_str().to_owned()) {
                            return Err(ConfigError::Validation(format!(
                                "duplicate verifier {valid_id}"
                            )));
                        }
                        if command.trim().is_empty() || command.chars().any(char::is_control) {
                            return Err(ConfigError::Validation(format!(
                                "verifier {valid_id} requires non-empty control-free command"
                            )));
                        }
                        if *timeout_ms < 100 || *timeout_ms > 120_000 {
                            return Err(ConfigError::Validation(format!(
                                "verifier {valid_id} timeout_ms must be in 100..=120000"
                            )));
                        }
                        if *max_source_bytes < 64 || *max_source_bytes > 256 * 1024 {
                            return Err(ConfigError::Validation(format!(
                                "verifier {valid_id} max_source_bytes must be in 64..=262144"
                            )));
                        }
                        if let Some(dir) = working_dir
                            && (dir.trim().is_empty() || dir.chars().any(char::is_control))
                        {
                            return Err(ConfigError::Validation(format!(
                                "verifier {valid_id} has invalid working_dir"
                            )));
                        }
                        verifiers.register(Arc::new(LeanProofVerifier::new(LeanVerifierConfig {
                            id: valid_id,
                            command: command.trim().to_owned(),
                            args: args.clone(),
                            working_dir: working_dir.as_deref().map(PathBuf::from),
                            timeout: Duration::from_millis(*timeout_ms),
                            max_source_bytes: *max_source_bytes,
                            forbid_sorry: *forbid_sorry,
                        })));
                    }
                    VerifierSpec::Cargo {
                        id,
                        mode,
                        manifest_path,
                        package,
                        test_filter,
                        cargo_bin,
                        timeout_ms,
                    } => {
                        let valid_id = ValidatedName::new(id.clone())
                            .map_err(|e| ConfigError::Validation(e.to_string()))?;
                        if !verifier_ids.insert(valid_id.as_str().to_owned()) {
                            return Err(ConfigError::Validation(format!(
                                "duplicate verifier {valid_id}"
                            )));
                        }
                        if manifest_path.trim().is_empty()
                            || manifest_path.chars().any(char::is_control)
                        {
                            return Err(ConfigError::Validation(format!(
                                "verifier {valid_id} requires non-empty control-free manifest_path"
                            )));
                        }
                        if cargo_bin.trim().is_empty() || cargo_bin.chars().any(char::is_control) {
                            return Err(ConfigError::Validation(format!(
                                "verifier {valid_id} requires non-empty control-free cargo_bin"
                            )));
                        }
                        if *timeout_ms < 100 || *timeout_ms > 300_000 {
                            return Err(ConfigError::Validation(format!(
                                "verifier {valid_id} timeout_ms must be in 100..=300000"
                            )));
                        }
                        let valid_pkg = ValidatedName::new(package.clone())
                            .map_err(|e| ConfigError::Validation(e.to_string()))?;
                        let valid_filter = match test_filter {
                            Some(raw) => {
                                if raw.starts_with('-') {
                                    return Err(ConfigError::Validation(format!(
                                        "verifier {valid_id} test_filter must not start with '-'"
                                    )));
                                }
                                Some(
                                    ValidatedName::new(raw.clone())
                                        .map_err(|e| ConfigError::Validation(e.to_string()))?,
                                )
                            }
                            None => None,
                        };
                        let verify_mode = match mode {
                            CargoModeSpec::Check => CargoVerifyMode::Check,
                            CargoModeSpec::Test => CargoVerifyMode::Test,
                        };
                        verifiers.register(Arc::new(CargoVerifier::new(CargoVerifierConfig {
                            id: valid_id,
                            mode: verify_mode,
                            manifest_path: PathBuf::from(manifest_path.trim()),
                            package: valid_pkg,
                            test_filter: valid_filter,
                            cargo_bin: cargo_bin.trim().to_owned(),
                            timeout: Duration::from_millis(*timeout_ms),
                        })));
                    }
                    VerifierSpec::WolfgangSecurity {
                        id,
                        check_sensitive,
                        mask_emails,
                        check_prompt_injection,
                        check_exploits,
                        max_scan_bytes,
                    } => {
                        let valid_id = ValidatedName::new(id.clone())
                            .map_err(|e| ConfigError::Validation(e.to_string()))?;
                        if !verifier_ids.insert(valid_id.as_str().to_owned()) {
                            return Err(ConfigError::Validation(format!(
                                "duplicate verifier {valid_id}"
                            )));
                        }
                        let wcfg = WolfgangConfig {
                            mask_sensitive: *check_sensitive,
                            mask_emails: *mask_emails,
                            mask_responses: false,
                            prompt_injection: if *check_prompt_injection {
                                SecurityAction::Block
                            } else {
                                SecurityAction::Off
                            },
                            exploit_scan: if *check_exploits {
                                SecurityAction::Block
                            } else {
                                SecurityAction::Off
                            },
                            max_scan_bytes: *max_scan_bytes,
                        };
                        let verifier = WolfgangSecurityVerifier::new(valid_id, wcfg)
                            .map_err(|e| ConfigError::Validation(e.to_string()))?;
                        verifiers.register(Arc::new(verifier));
                    }
                    VerifierSpec::MarcellusPhysics {
                        id,
                        solver,
                        max_mass_drift,
                        max_divergence_residual,
                        max_momentum_residual,
                        max_current_residual_amperes,
                        max_energy_balance_defect,
                    } => {
                        let valid_id = ValidatedName::new(id.clone())
                            .map_err(|e| ConfigError::Validation(e.to_string()))?;
                        if !verifier_ids.insert(valid_id.as_str().to_owned()) {
                            return Err(ConfigError::Validation(format!(
                                "duplicate verifier {valid_id}"
                            )));
                        }
                        let verifier = MarcellusPhysicsVerifier::new(MarcellusPhysicsConfig {
                            id: valid_id,
                            solver: *solver,
                            bounds: PhysicsReceiptBounds {
                                max_mass_drift: *max_mass_drift,
                                max_divergence_residual: *max_divergence_residual,
                                max_momentum_residual: *max_momentum_residual,
                                max_current_residual_amperes: *max_current_residual_amperes,
                                max_energy_balance_defect: *max_energy_balance_defect,
                            },
                        })
                        .map_err(|e| ConfigError::Validation(e.to_owned()))?;
                        verifiers.register(Arc::new(verifier));
                    }
                    VerifierSpec::MarcellusDesign { id, challenge_id } => {
                        let challenge = find_challenge(challenge_id).ok_or_else(|| {
                            ConfigError::Validation(format!(
                                "unknown marcellus_design challenge_id `{challenge_id}`"
                            ))
                        })?;
                        let raw_id = id
                            .clone()
                            .unwrap_or_else(|| format!("marcellus-design-{}", challenge.challenge_id));
                        let valid_id = ValidatedName::new(raw_id)
                            .map_err(|e| ConfigError::Validation(e.to_string()))?;
                        if !verifier_ids.insert(valid_id.as_str().to_owned()) {
                            return Err(ConfigError::Validation(format!(
                                "duplicate verifier {valid_id}"
                            )));
                        }
                        verifiers.register_opt_in(Arc::new(MarcellusDesignVerifier::new(
                            valid_id, challenge,
                        )));
                    }
                    VerifierSpec::HelenaAudio { id, challenge_id } => {
                        let challenge = find_helena_challenge(challenge_id).ok_or_else(|| {
                            ConfigError::Validation(format!(
                                "unknown helena_audio challenge_id `{challenge_id}`"
                            ))
                        })?;
                        let raw_id = id
                            .clone()
                            .unwrap_or_else(|| format!("helena-audio-{}", challenge.challenge_id));
                        let valid_id = ValidatedName::new(raw_id)
                            .map_err(|e| ConfigError::Validation(e.to_string()))?;
                        if !verifier_ids.insert(valid_id.as_str().to_owned()) {
                            return Err(ConfigError::Validation(format!(
                                "duplicate verifier {valid_id}"
                            )));
                        }
                        verifiers.register_opt_in(Arc::new(HelenaAudioVerifier::new(
                            valid_id, challenge,
                        )));
                    }
                }
            }
        }

        if let Some(wolfgang) = &self.wolfgang {
            wolfgang
                .validate()
                .map_err(|e| ConfigError::Validation(e.to_string()))?;
        }

        let gw_cfg = GatewayConfig {
            max_retained_episodes: self.max_retained_episodes,
            max_http_body_bytes: self.max_http_body_bytes,
            wolfgang: self.wolfgang.clone(),
            polis: self.polis.clone(),
            ethos: self.ethos.clone(),
            plethos: self.plethos.clone(),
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
