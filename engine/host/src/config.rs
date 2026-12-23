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

use hce::WorkBudget;
use loup::{Epoch, PolicyVersion, RouteTarget, RoutingPolicy, ValidatedName};
use lupo::OptimizerConfig;
use serde::{Deserialize, Serialize};

use crate::helena::{HelenaAudioVerifier, find_helena_challenge};
use crate::marcellus::{MarcellusDesignVerifier, find_challenge};
use crate::pipeline::{
    CircuitBreakerConfig, EthosConfig, GatewayConfig, PipelineError, PolisConfig, ServicePipeline,
};
use crate::plethos::PlethosConfig;
use crate::provider::{
    AnthropicConfig, AnthropicProvider, DeterministicLocalProvider, GeminiConfig, GeminiProvider,
    OpenAiCompatibleConfig, OpenAiCompatibleProvider, ProviderError, ProviderRegistry,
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
#[derive(Clone, Debug, Default, Deserialize, Serialize)]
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

/// Declarative `lupo` RLVR policy optimizer hyperparameters.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct OptimizerSpec {
    /// Minimum total episodes required before promoting any policy change.
    #[serde(default = "default_opt_min_total_samples")]
    pub min_total_samples: u64,
    /// Minimum episodes on an individual arm before adjusting its weight.
    #[serde(default = "default_opt_min_samples_per_arm")]
    pub min_samples_per_arm: u64,
    /// Minimum overall verified pass rate (bps, `0..=10000`) required to promote an update.
    #[serde(default = "default_opt_min_pass_rate_bps")]
    pub min_overall_pass_rate_bps: u32,
    /// Minimum exploration weight preserved on enabled arms (`>= 1`).
    #[serde(default = "default_opt_min_weight")]
    pub min_weight: u32,
    /// Maximum weight cap on any single arm (`>= min_weight`).
    #[serde(default = "default_opt_max_weight")]
    pub max_weight: u32,
    /// Maximum absolute weight delta permitted per promotion step.
    #[serde(default = "default_opt_max_step_delta")]
    pub max_step_delta: u32,
    /// Integer Lagrangian multiplier penalizing average micro-USD cost per episode (`>= 0`).
    #[serde(default = "default_opt_cost_penalty")]
    pub cost_penalty_per_micro_usd: i64,
}

const fn default_opt_min_total_samples() -> u64 {
    4
}
const fn default_opt_min_samples_per_arm() -> u64 {
    2
}
const fn default_opt_min_pass_rate_bps() -> u32 {
    5_000
}
const fn default_opt_min_weight() -> u32 {
    1
}
const fn default_opt_max_weight() -> u32 {
    100
}
const fn default_opt_max_step_delta() -> u32 {
    10
}
const fn default_opt_cost_penalty() -> i64 {
    1
}

impl Default for OptimizerSpec {
    fn default() -> Self {
        let d = OptimizerConfig::default();
        Self {
            min_total_samples: d.min_total_samples,
            min_samples_per_arm: d.min_samples_per_arm,
            min_overall_pass_rate_bps: d.min_overall_pass_rate_bps,
            min_weight: d.min_weight,
            max_weight: d.max_weight,
            max_step_delta: d.max_step_delta,
            cost_penalty_per_micro_usd: d.cost_penalty_per_micro_usd,
        }
    }
}

impl OptimizerSpec {
    /// Validates and converts this declarative spec into a [`lupo::OptimizerConfig`].
    pub fn to_optimizer_config(&self) -> Result<OptimizerConfig, ConfigError> {
        if self.min_weight == 0 || self.min_weight > self.max_weight {
            return Err(ConfigError::Validation(format!(
                "optimizer requires 1 <= min_weight ({}) <= max_weight ({})",
                self.min_weight, self.max_weight
            )));
        }
        if self.min_overall_pass_rate_bps > 10_000 {
            return Err(ConfigError::Validation(format!(
                "optimizer min_overall_pass_rate_bps ({}) must be <= 10000",
                self.min_overall_pass_rate_bps
            )));
        }
        if self.cost_penalty_per_micro_usd < 0 {
            return Err(ConfigError::Validation(
                "optimizer cost_penalty_per_micro_usd must be >= 0".into(),
            ));
        }
        Ok(OptimizerConfig {
            min_total_samples: self.min_total_samples,
            min_samples_per_arm: self.min_samples_per_arm,
            min_overall_pass_rate_bps: self.min_overall_pass_rate_bps,
            min_weight: self.min_weight,
            max_weight: self.max_weight,
            max_step_delta: self.max_step_delta,
            cost_penalty_per_micro_usd: self.cost_penalty_per_micro_usd,
        })
    }
}

/// Declarative per-request `lupe` pre-commit [`WorkBudget`] specification.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct WorkBudgetSpec {
    /// Maximum estimated read words permitted per routed turn.
    #[serde(default = "default_budget_read_words")]
    pub read_words: u64,
    /// Maximum execution rounds permitted per routed turn.
    #[serde(default = "default_budget_rounds")]
    pub rounds: u64,
    /// Maximum metered actions permitted per routed turn.
    #[serde(default = "default_budget_actions")]
    pub actions: u64,
}

const fn default_budget_read_words() -> u64 {
    65_536
}
const fn default_budget_rounds() -> u64 {
    16
}
const fn default_budget_actions() -> u64 {
    16
}

impl Default for WorkBudgetSpec {
    fn default() -> Self {
        Self {
            read_words: default_budget_read_words(),
            rounds: default_budget_rounds(),
            actions: default_budget_actions(),
        }
    }
}

impl WorkBudgetSpec {
    /// Validates and converts this spec into an [`hce::WorkBudget`].
    pub fn to_work_budget(&self) -> Result<WorkBudget, ConfigError> {
        if self.read_words == 0 || self.rounds == 0 || self.actions == 0 {
            return Err(ConfigError::Validation(
                "per_request_work_budget requires read_words, rounds, and actions >= 1".into(),
            ));
        }
        Ok(WorkBudget::new(self.read_words, self.rounds, self.actions))
    }
}

/// Top-level JSON configuration file for `lupum`.
#[derive(Clone, Debug, Deserialize, Serialize)]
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
    /// Declarative `lupo` RLVR optimizer safety bounds and Lagrangian penalty.
    #[serde(default)]
    pub optimizer: OptimizerSpec,
    /// Declarative `lupe` pre-commit work budget enforced per routed turn.
    #[serde(default)]
    pub per_request_work_budget: WorkBudgetSpec,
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
    /// Optional environment variable name supplying the HTTP bearer token required on `/v1/*`.
    #[serde(default)]
    pub api_bearer_token_env: Option<String>,
    /// Optional environment variable name supplying the HMAC-SHA256 attestation signing key.
    #[serde(default)]
    pub attest_signing_key_env: Option<String>,
    /// Optional adaptive per-route circuit breaker and rolling latency window configuration.
    #[serde(default)]
    pub circuit_breaker: CircuitBreakerConfig,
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
#[derive(Clone, Debug, Deserialize, Serialize)]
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
    /// OpenAI-compatible HTTP/HTTPS `/v1/chat/completions` provider.
    OpenAiHttp {
        /// Provider identifier.
        name: String,
        /// Endpoint URI (`http://...` or `https://api.openai.com/v1/chat/completions`).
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
    /// Native Anthropic Messages API (`/v1/messages`) provider.
    Anthropic {
        /// Provider identifier.
        name: String,
        /// Endpoint URI (defaults to `https://api.anthropic.com/v1/messages`).
        #[serde(default = "default_anthropic_endpoint")]
        endpoint_uri: String,
        /// Environment variable name holding the `x-api-key` secret.
        api_key_env: String,
        /// `anthropic-version` header value (defaults to `"2023-06-01"`).
        #[serde(default = "default_anthropic_version")]
        anthropic_version: String,
        /// Per-request timeout in milliseconds.
        #[serde(default = "default_timeout_ms")]
        timeout_ms: u64,
        /// Maximum response body bytes read from upstream.
        #[serde(default = "default_max_response_bytes")]
        max_response_bytes: usize,
    },
    /// Native Google Gemini (`models/{model}:generateContent`) provider.
    Gemini {
        /// Provider identifier.
        name: String,
        /// Base URI (defaults to `https://generativelanguage.googleapis.com/v1beta`).
        #[serde(default = "default_gemini_base_uri")]
        base_uri: String,
        /// Environment variable name holding the `x-goog-api-key` secret.
        api_key_env: String,
        /// Per-request timeout in milliseconds.
        #[serde(default = "default_timeout_ms")]
        timeout_ms: u64,
        /// Maximum response body bytes read from upstream.
        #[serde(default = "default_max_response_bytes")]
        max_response_bytes: usize,
    },
}

fn default_anthropic_endpoint() -> String {
    "https://api.anthropic.com/v1/messages".to_owned()
}
fn default_anthropic_version() -> String {
    "2023-06-01".to_owned()
}
fn default_gemini_base_uri() -> String {
    "https://generativelanguage.googleapis.com/v1beta".to_owned()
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
#[derive(Clone, Debug, Deserialize, Serialize)]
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
#[derive(Clone, Debug, Deserialize, Serialize)]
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
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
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

    /// Returns a clean, ready-to-edit starter gateway config with local + multi-provider template.
    pub fn example_template() -> Self {
        Self {
            policy_version: default_policy_version(),
            max_retained_episodes: default_retained_episodes(),
            max_http_body_bytes: default_max_http_body_bytes(),
            storage: StorageSpec::FileWal {
                dir: "./lupum-wal".to_owned(),
            },
            optimizer: OptimizerSpec::default(),
            per_request_work_budget: WorkBudgetSpec::default(),
            providers: vec![ProviderSpec::Local {
                name: "local-dev".to_owned(),
                prefix: "lupum".to_owned(),
            }],
            routes: vec![
                RouteSpec {
                    route_id: "primary-fast".to_owned(),
                    provider: "local-dev".to_owned(),
                    model: "lupum-fast-v1".to_owned(),
                    max_context_tokens: 32_768,
                    cost_in_micro_usd_per_1k: 200,
                    cost_out_micro_usd_per_1k: 800,
                    weight: 60,
                    enabled: true,
                },
                RouteSpec {
                    route_id: "fallback-deep".to_owned(),
                    provider: "local-dev".to_owned(),
                    model: "lupum-deep-v1".to_owned(),
                    max_context_tokens: 65_536,
                    cost_in_micro_usd_per_1k: 1_500,
                    cost_out_micro_usd_per_1k: 6_000,
                    weight: 40,
                    enabled: true,
                },
            ],
            verifiers: vec![
                VerifierSpec::NonEmpty { min_chars: 1 },
                VerifierSpec::WolfgangSecurity {
                    id: default_wolfgang_verifier_id(),
                    check_sensitive: true,
                    mask_emails: false,
                    check_prompt_injection: true,
                    check_exploits: true,
                    max_scan_bytes: default_wolfgang_scan_bytes(),
                },
            ],
            wolfgang: Some(WolfgangConfig::strict_preset()),
            polis: PolisConfig::default(),
            ethos: EthosConfig::default(),
            plethos: PlethosConfig::default(),
            api_bearer_token_env: None,
            attest_signing_key_env: None,
            circuit_breaker: CircuitBreakerConfig::default(),
        }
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
                ProviderSpec::Anthropic {
                    name,
                    endpoint_uri,
                    api_key_env,
                    anthropic_version,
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
                    let api_key = read_required_secret_env(&valid, api_key_env, "api_key_env")?;
                    validate_provider_limits(&valid, *timeout_ms, *max_response_bytes)?;
                    let adapter = AnthropicProvider::try_new(AnthropicConfig {
                        name: valid,
                        endpoint_uri: uri,
                        api_key,
                        anthropic_version: anthropic_version.clone(),
                        timeout: Duration::from_millis(*timeout_ms),
                        max_response_bytes: *max_response_bytes,
                    })?;
                    providers.register(Arc::new(adapter));
                }
                ProviderSpec::Gemini {
                    name,
                    base_uri,
                    api_key_env,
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
                    let uri = base_uri
                        .parse()
                        .map_err(|e| ConfigError::Validation(format!("invalid URI: {e}")))?;
                    let api_key = read_required_secret_env(&valid, api_key_env, "api_key_env")?;
                    validate_provider_limits(&valid, *timeout_ms, *max_response_bytes)?;
                    let adapter = GeminiProvider::try_new(GeminiConfig {
                        name: valid,
                        base_uri: uri,
                        api_key,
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
                        let raw_id = id.clone().unwrap_or_else(|| {
                            format!("marcellus-design-{}", challenge.challenge_id)
                        });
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

        let api_bearer_token = match &self.api_bearer_token_env {
            Some(env_key) if env_key.trim().is_empty() => {
                return Err(ConfigError::Validation(
                    "api_bearer_token_env must be non-empty".into(),
                ));
            }
            Some(env_key) => {
                let val = std::env::var(env_key).map_err(|_| {
                    ConfigError::Validation(format!(
                        "gateway requires unset env var {env_key} for api_bearer_token_env"
                    ))
                })?;
                if val.trim().is_empty() {
                    return Err(ConfigError::Validation(format!(
                        "env var {env_key} for api_bearer_token_env is empty"
                    )));
                }
                Some(val)
            }
            None => None,
        };
        let attest_signing_key = match &self.attest_signing_key_env {
            Some(env_key) if env_key.trim().is_empty() => {
                return Err(ConfigError::Validation(
                    "attest_signing_key_env must be non-empty".into(),
                ));
            }
            Some(env_key) => {
                let val = std::env::var(env_key).map_err(|_| {
                    ConfigError::Validation(format!(
                        "gateway requires unset env var {env_key} for attest_signing_key_env"
                    ))
                })?;
                if val.trim().is_empty() {
                    return Err(ConfigError::Validation(format!(
                        "env var {env_key} for attest_signing_key_env is empty"
                    )));
                }
                Some(val.into_bytes())
            }
            None => None,
        };

        let optimizer = self.optimizer.to_optimizer_config()?;
        let per_request_work_budget = self.per_request_work_budget.to_work_budget()?;

        let gw_cfg = GatewayConfig {
            max_retained_episodes: self.max_retained_episodes,
            max_http_body_bytes: self.max_http_body_bytes,
            optimizer,
            per_request_work_budget,
            wolfgang: self.wolfgang.clone(),
            polis: self.polis.clone(),
            ethos: self.ethos.clone(),
            plethos: self.plethos.clone(),
            attest_signing_key,
            api_bearer_token,
            circuit_breaker: self.circuit_breaker,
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

/// Configuration options for [`GatewayFileConfig::for_local_proxy`], which builds a
/// zero-config local multi-provider proxy from standard provider API-key environment variables.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProxyConfigOptions {
    /// Upstream OpenAI-compatible `/v1/chat/completions` endpoint URI.
    pub openai_endpoint_uri: String,
    /// OpenAI model name registered when `OPENAI_API_KEY` is set.
    pub openai_model: String,
    /// Anthropic model name registered when `ANTHROPIC_API_KEY` is set.
    pub anthropic_model: String,
    /// Gemini model name registered when `GEMINI_API_KEY` is set.
    pub gemini_model: String,
    /// Optional durable WAL directory (`None` uses fast in-memory storage).
    pub wal_dir: Option<String>,
    /// Enable Wolfgang strict secret-masking and prompt-injection/exploit protection.
    pub strict_wolfgang: bool,
    /// Always include deterministic local routes even when upstream API keys are present.
    pub include_local: bool,
    /// Optional environment variable name enforcing a bearer token on `/v1/*`.
    pub api_bearer_token_env: Option<String>,
}

impl Default for ProxyConfigOptions {
    fn default() -> Self {
        Self {
            openai_endpoint_uri: "https://api.openai.com/v1/chat/completions".to_owned(),
            openai_model: "gpt-4o-mini".to_owned(),
            anthropic_model: "claude-sonnet-4-5".to_owned(),
            gemini_model: "gemini-2.5-flash".to_owned(),
            wal_dir: None,
            strict_wolfgang: true,
            include_local: false,
            api_bearer_token_env: None,
        }
    }
}

impl GatewayFileConfig {
    /// Builds a zero-config local proxy [`GatewayFileConfig`] by auto-detecting
    /// `OPENAI_API_KEY`, `ANTHROPIC_API_KEY`, and `GEMINI_API_KEY` from the process environment.
    ///
    /// When none of those keys are present (or `opts.include_local` is `true`), deterministic
    /// zero-network local routes (`local-fast` and `local-deep`) are registered automatically.
    pub fn for_local_proxy(opts: &ProxyConfigOptions) -> Self {
        Self::for_local_proxy_with_env(opts, |key| {
            std::env::var(key).is_ok_and(|val| !val.trim().is_empty())
        })
    }

    /// Deterministic testable variant of [`Self::for_local_proxy`] accepting a custom environment
    /// key presence predicate (never logging or storing secret values).
    pub fn for_local_proxy_with_env<F>(opts: &ProxyConfigOptions, mut has_env: F) -> Self
    where
        F: FnMut(&str) -> bool,
    {
        let mut providers = Vec::new();
        let mut routes = Vec::new();

        if has_env("OPENAI_API_KEY") {
            providers.push(ProviderSpec::OpenAiHttp {
                name: "openai".to_owned(),
                endpoint_uri: opts.openai_endpoint_uri.clone(),
                bearer_token_env: Some("OPENAI_API_KEY".to_owned()),
                timeout_ms: default_timeout_ms(),
                max_response_bytes: default_max_response_bytes(),
            });
            routes.push(RouteSpec {
                route_id: "openai-primary".to_owned(),
                provider: "openai".to_owned(),
                model: opts.openai_model.clone(),
                max_context_tokens: 128_000,
                cost_in_micro_usd_per_1k: 150,
                cost_out_micro_usd_per_1k: 600,
                weight: 10,
                enabled: true,
            });
        }

        if has_env("ANTHROPIC_API_KEY") {
            providers.push(ProviderSpec::Anthropic {
                name: "anthropic".to_owned(),
                endpoint_uri: default_anthropic_endpoint(),
                api_key_env: "ANTHROPIC_API_KEY".to_owned(),
                anthropic_version: default_anthropic_version(),
                timeout_ms: default_timeout_ms(),
                max_response_bytes: default_max_response_bytes(),
            });
            routes.push(RouteSpec {
                route_id: "anthropic-primary".to_owned(),
                provider: "anthropic".to_owned(),
                model: opts.anthropic_model.clone(),
                max_context_tokens: 200_000,
                cost_in_micro_usd_per_1k: 3_000,
                cost_out_micro_usd_per_1k: 15_000,
                weight: 10,
                enabled: true,
            });
        }

        if has_env("GEMINI_API_KEY") {
            providers.push(ProviderSpec::Gemini {
                name: "gemini".to_owned(),
                base_uri: default_gemini_base_uri(),
                api_key_env: "GEMINI_API_KEY".to_owned(),
                timeout_ms: default_timeout_ms(),
                max_response_bytes: default_max_response_bytes(),
            });
            routes.push(RouteSpec {
                route_id: "gemini-primary".to_owned(),
                provider: "gemini".to_owned(),
                model: opts.gemini_model.clone(),
                max_context_tokens: 1_000_000,
                cost_in_micro_usd_per_1k: 150,
                cost_out_micro_usd_per_1k: 600,
                weight: 10,
                enabled: true,
            });
        }

        if opts.include_local || providers.is_empty() {
            providers.push(ProviderSpec::Local {
                name: "local".to_owned(),
                prefix: "lupum-proxy".to_owned(),
            });
            routes.push(RouteSpec {
                route_id: "local-fast".to_owned(),
                provider: "local".to_owned(),
                model: "lupum-local-fast".to_owned(),
                max_context_tokens: 32_768,
                cost_in_micro_usd_per_1k: 10,
                cost_out_micro_usd_per_1k: 20,
                weight: 10,
                enabled: true,
            });
            routes.push(RouteSpec {
                route_id: "local-deep".to_owned(),
                provider: "local".to_owned(),
                model: "lupum-local-deep".to_owned(),
                max_context_tokens: 65_536,
                cost_in_micro_usd_per_1k: 40,
                cost_out_micro_usd_per_1k: 80,
                weight: 10,
                enabled: true,
            });
        }

        let storage = match &opts.wal_dir {
            Some(dir) => StorageSpec::FileWal { dir: dir.clone() },
            None => StorageSpec::Memory,
        };

        let wolfgang = opts.strict_wolfgang.then(WolfgangConfig::strict_preset);

        Self {
            policy_version: 1,
            max_retained_episodes: default_retained_episodes(),
            max_http_body_bytes: default_max_http_body_bytes(),
            storage,
            optimizer: OptimizerSpec::default(),
            per_request_work_budget: WorkBudgetSpec::default(),
            providers,
            routes,
            verifiers: vec![VerifierSpec::NonEmpty { min_chars: 1 }],
            wolfgang,
            polis: PolisConfig::default(),
            ethos: EthosConfig::default(),
            plethos: PlethosConfig::default(),
            api_bearer_token_env: opts.api_bearer_token_env.clone(),
            attest_signing_key_env: None,
            circuit_breaker: CircuitBreakerConfig::default(),
        }
    }
}

fn read_required_secret_env(
    provider: &ValidatedName,
    env_key: &str,
    field: &str,
) -> Result<String, ConfigError> {
    if env_key.trim().is_empty() {
        return Err(ConfigError::Validation(format!(
            "provider {provider} has empty {field}"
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

fn validate_provider_limits(
    provider: &ValidatedName,
    timeout_ms: u64,
    max_response_bytes: usize,
) -> Result<(), ConfigError> {
    if timeout_ms == 0 {
        return Err(ConfigError::Validation(format!(
            "provider {provider} requires timeout_ms > 0"
        )));
    }
    if !(1024..=16 * 1024 * 1024).contains(&max_response_bytes) {
        return Err(ConfigError::Validation(format!(
            "provider {provider} requires max_response_bytes in 1024..=16777216"
        )));
    }
    Ok(())
}
