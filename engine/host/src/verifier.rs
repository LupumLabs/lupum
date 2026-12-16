//! Pluggable RLVR verifier hooks producing deterministic [`loup::VerifierSignal`]s.

use std::collections::BTreeMap;
use std::future::Future;
use std::io::Read;
use std::path::PathBuf;
use std::pin::Pin;
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use loup::{ChatRequest, ChatResponse, ValidatedName, VerifierSignal};
use serde::{Deserialize, Serialize};

/// Boxed future alias for object-safe [`RlvrVerifier`] hooks.
pub type VerifierFuture<'a> = Pin<Box<dyn Future<Output = VerifierSignal> + Send + 'a>>;

/// Pluggable RLVR verifier evaluating a routed `(request, response)` pair.
pub trait RlvrVerifier: Send + Sync {
    /// Validated verifier name exposed in episode records and API selection.
    fn id(&self) -> &ValidatedName;

    /// Evaluates `(request, response)` and emits a deterministic [`VerifierSignal`].
    fn verify<'a>(
        &'a self,
        request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a>;
}

/// Registry of named RLVR verifiers executed in canonical deterministic order.
#[derive(Clone, Default)]
pub struct VerifierRegistry {
    verifiers: BTreeMap<ValidatedName, Arc<dyn RlvrVerifier>>,
    opt_in_verifiers: BTreeMap<ValidatedName, Arc<dyn RlvrVerifier>>,
}

impl VerifierRegistry {
    /// Creates an empty verifier registry.
    pub fn new() -> Self {
        Self::default()
    }

    /// Registers a default verifier under its [`RlvrVerifier::id`].
    pub fn register(&mut self, verifier: Arc<dyn RlvrVerifier>) {
        self.verifiers.insert(verifier.id().clone(), verifier);
    }

    /// Registers an opt-in verifier executed only when explicitly named in `selected`.
    pub fn register_opt_in(&mut self, verifier: Arc<dyn RlvrVerifier>) {
        self.opt_in_verifiers.insert(verifier.id().clone(), verifier);
    }

    fn get(&self, id: &ValidatedName) -> Option<&Arc<dyn RlvrVerifier>> {
        self.verifiers
            .get(id)
            .or_else(|| self.opt_in_verifiers.get(id))
    }

    /// Resolves the canonical ordered list of verifier IDs that will execute for `selected`.
    pub fn resolved_ids(&self, selected: &[ValidatedName]) -> Vec<ValidatedName> {
        if selected.is_empty() {
            self.verifiers.keys().cloned().collect()
        } else {
            selected.to_vec()
        }
    }

    /// Runs a single named verifier (failing closed if unregistered).
    pub async fn run_one(
        &self,
        id: &ValidatedName,
        request: &ChatRequest,
        response: &ChatResponse,
    ) -> VerifierSignal {
        if let Some(verifier) = self.get(id) {
            verifier.verify(request, response).await
        } else {
            VerifierSignal::new(id.clone(), false, -10_000, 1, "verifier not registered")
        }
    }

    /// Runs either the explicitly requested verifier IDs (if non-empty) or all default verifiers.
    pub async fn run_selected(
        &self,
        selected: &[ValidatedName],
        request: &ChatRequest,
        response: &ChatResponse,
    ) -> Vec<VerifierSignal> {
        let mut signals = Vec::new();
        if selected.is_empty() {
            for verifier in self.verifiers.values() {
                signals.push(verifier.verify(request, response).await);
            }
        } else {
            for id in selected {
                if let Some(verifier) = self.get(id) {
                    signals.push(verifier.verify(request, response).await);
                } else {
                    signals.push(VerifierSignal::new(
                        id.clone(),
                        false,
                        -10_000,
                        1,
                        "verifier not registered",
                    ));
                }
            }
        }
        signals
    }
}

/// Built-in deterministic verifier checking that the model produced a non-empty bounded reply.
#[derive(Clone, Debug)]
pub struct NonEmptyResponseVerifier {
    id: ValidatedName,
    min_chars: usize,
}

impl NonEmptyResponseVerifier {
    /// Creates a non-empty response verifier requiring at least `min_chars` non-whitespace chars.
    pub fn new(min_chars: usize) -> Self {
        Self {
            id: ValidatedName::new("non-empty-response").expect("constant valid name"),
            min_chars,
        }
    }
}

impl RlvrVerifier for NonEmptyResponseVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let id = self.id.clone();
        let min_chars = self.min_chars;
        Box::pin(async move {
            let non_ws_chars = response
                .content
                .chars()
                .filter(|c| !c.is_whitespace())
                .count();
            if non_ws_chars >= min_chars {
                VerifierSignal::new(
                    id,
                    true,
                    10_000,
                    1,
                    format!("non-whitespace chars {non_ws_chars} >= {min_chars}"),
                )
            } else {
                VerifierSignal::new(
                    id,
                    false,
                    -10_000,
                    1,
                    format!("non-whitespace chars {non_ws_chars} < {min_chars}"),
                )
            }
        })
    }
}

/// Built-in deterministic substring-contract verifier useful for RLVR smoke tests and structured outputs.
#[derive(Clone, Debug)]
pub struct ContainsTokenVerifier {
    id: ValidatedName,
    required_substring: String,
}

impl ContainsTokenVerifier {
    /// Creates a verifier requiring `response.content` to contain `required_substring`.
    pub fn new(id: ValidatedName, required_substring: impl Into<String>) -> Self {
        Self {
            id,
            required_substring: required_substring.into(),
        }
    }
}

impl RlvrVerifier for ContainsTokenVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let id = self.id.clone();
        let needle = self.required_substring.clone();
        Box::pin(async move {
            if response.content.contains(&needle) {
                VerifierSignal::new(id, true, 10_000, 1, format!("matched {needle:?}"))
            } else {
                VerifierSignal::new(id, false, -5_000, 1, format!("missing {needle:?}"))
            }
        })
    }
}

/// Deterministic RLVR verifier validating that the response is a JSON object containing
/// every required top-level key (partial credit proportional to matched keys).
#[derive(Clone, Debug)]
pub struct JsonObjectKeysVerifier {
    id: ValidatedName,
    required_keys: Vec<String>,
}

impl JsonObjectKeysVerifier {
    /// Creates a structured JSON-object verifier checking for `required_keys`.
    pub fn new(id: ValidatedName, required_keys: Vec<String>) -> Self {
        Self { id, required_keys }
    }
}

impl RlvrVerifier for JsonObjectKeysVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let id = self.id.clone();
        let required = self.required_keys.clone();
        Box::pin(async move {
            let Ok(value) = serde_json::from_str::<serde_json::Value>(response.content.trim())
            else {
                return VerifierSignal::new(id, false, -10_000, 2, "response is not valid JSON");
            };
            let Some(obj) = value.as_object() else {
                return VerifierSignal::new(id, false, -8_000, 2, "JSON root is not an object");
            };
            if required.is_empty() {
                return VerifierSignal::new(id, true, 10_000, 2, "valid JSON object");
            }
            let missing: Vec<&str> = required
                .iter()
                .filter(|k| !obj.contains_key(k.as_str()))
                .map(String::as_str)
                .collect();
            if missing.is_empty() {
                VerifierSignal::new(
                    id,
                    true,
                    10_000,
                    2,
                    format!("matched all {} required keys", required.len()),
                )
            } else {
                let matched = required.len() - missing.len();
                let score_bps =
                    ((matched as i64 * 10_000) / (required.len() as i64)) as i32 - 5_000;
                VerifierSignal::new(
                    id,
                    false,
                    score_bps,
                    2,
                    format!("missing keys: {}", missing.join(", ")),
                )
            }
        })
    }
}

/// Hard ceiling on captured stdout/stderr bytes per external verifier invocation.
const MAX_VERIFIER_OUTPUT_BYTES: usize = 16 * 1024;

/// Maximum redacted diagnostic summary bytes recorded inside `VerifierSignal::detail`.
const MAX_VERIFIER_DETAIL_BYTES: usize = 240;

/// Monotonic counter for collision-free temporary `.lean` filenames.
static NEXT_TEMP_FILE_SEQ: AtomicU64 = AtomicU64::new(1);

/// Configuration for [`LeanProofVerifier`] (Lean 4 / MerCI proof checking).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LeanVerifierConfig {
    /// Validated verifier ID exposed in episode records and API selection.
    pub id: ValidatedName,
    /// Executable name or path (for example `"lean"`, `"lake"`, or `"merci"`).
    pub command: String,
    /// Fixed arguments passed ahead of the temporary `.lean` file path
    /// (for example `["env", "lean"]` when `command == "lake"`).
    pub args: Vec<String>,
    /// Optional working directory (for example a Lake project root).
    pub working_dir: Option<PathBuf>,
    /// Hard wall-clock timeout per verification invocation.
    pub timeout: Duration,
    /// Maximum Lean source bytes accepted from one model response.
    pub max_source_bytes: usize,
    /// When true, proofs containing `sorry`, `admit`, or unsound axiom escape
    /// hatches are refuted even if Lean exits with status 0.
    pub forbid_sorry: bool,
}

impl LeanVerifierConfig {
    /// Builds a default Lean 4 CLI verifier config (`lean <file>`).
    pub fn new(id: ValidatedName) -> Self {
        Self {
            id,
            command: String::from("lean"),
            args: Vec::new(),
            working_dir: None,
            timeout: Duration::from_secs(15),
            max_source_bytes: 64 * 1024,
            forbid_sorry: true,
        }
    }
}

/// Proof-grounded RLVR verifier invoking Lean 4 / MerCI over a candidate proof
/// extracted from `response.content`.
#[derive(Clone, Debug)]
pub struct LeanProofVerifier {
    config: LeanVerifierConfig,
}

impl LeanProofVerifier {
    /// Creates a new [`LeanProofVerifier`] after normalizing timeout and size bounds.
    pub fn new(mut config: LeanVerifierConfig) -> Self {
        config.timeout = config
            .timeout
            .clamp(Duration::from_millis(100), Duration::from_secs(120));
        config.max_source_bytes = config.max_source_bytes.clamp(64, 256 * 1024);
        Self { config }
    }
}

impl RlvrVerifier for LeanProofVerifier {
    fn id(&self) -> &ValidatedName {
        &self.config.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let cfg = self.config.clone();
        let content = response.content.clone();
        Box::pin(async move {
            let source = extract_lean_source(&content);
            if source.is_empty() {
                return VerifierSignal::new(
                    cfg.id,
                    false,
                    -10_000,
                    1,
                    "invalid input: empty Lean candidate",
                );
            }
            if source.len() > cfg.max_source_bytes {
                return VerifierSignal::new(
                    cfg.id,
                    false,
                    -10_000,
                    1,
                    format!(
                        "invalid input: Lean candidate {} bytes exceeds {} byte limit",
                        source.len(),
                        cfg.max_source_bytes
                    ),
                );
            }
            if source
                .chars()
                .any(|ch| ch.is_control() && ch != '\n' && ch != '\r' && ch != '\t')
            {
                return VerifierSignal::new(
                    cfg.id,
                    false,
                    -10_000,
                    1,
                    "invalid input: Lean candidate contains disallowed control characters",
                );
            }
            let source_owned = source.to_owned();
            let id_for_join = cfg.id.clone();
            match tokio::task::spawn_blocking(move || verify_lean_blocking(&cfg, &source_owned))
                .await
            {
                Ok(signal) => signal,
                Err(err) => VerifierSignal::new(
                    id_for_join,
                    false,
                    -10_000,
                    1,
                    format!("refused: lean verifier task failed: {err}"),
                ),
            }
        })
    }
}

/// Closed Cargo verification mode for [`CargoVerifier`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CargoVerifyMode {
    /// Run `cargo check --manifest-path <path> --package <pkg>`.
    Check,
    /// Run `cargo test --manifest-path <path> --package <pkg> [-- <filter>]`.
    Test,
}

/// Configuration for [`CargoVerifier`] (scoped `cargo check` / `cargo test`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CargoVerifierConfig {
    /// Validated verifier ID exposed in episode records and API selection.
    pub id: ValidatedName,
    /// Closed verification subcommand (`Check` or `Test`).
    pub mode: CargoVerifyMode,
    /// Path to the workspace or crate `Cargo.toml`.
    pub manifest_path: PathBuf,
    /// Validated crate package name passed strictly after `--package`.
    pub package: ValidatedName,
    /// Optional validated test name filter (used only in [`CargoVerifyMode::Test`]).
    pub test_filter: Option<ValidatedName>,
    /// Cargo executable name or path (defaults to `"cargo"`).
    pub cargo_bin: String,
    /// Hard wall-clock timeout per invocation.
    pub timeout: Duration,
}

impl CargoVerifierConfig {
    /// Builds a scoped Cargo verifier config with a 60-second default timeout.
    pub fn new(
        id: ValidatedName,
        mode: CargoVerifyMode,
        manifest_path: impl Into<PathBuf>,
        package: ValidatedName,
    ) -> Self {
        Self {
            id,
            mode,
            manifest_path: manifest_path.into(),
            package,
            test_filter: None,
            cargo_bin: String::from("cargo"),
            timeout: Duration::from_secs(60),
        }
    }
}

/// Test- and compiler-grounded RLVR verifier running scoped `cargo check` or
/// `cargo test` against an explicit manifest and package.
#[derive(Clone, Debug)]
pub struct CargoVerifier {
    config: CargoVerifierConfig,
}

impl CargoVerifier {
    /// Creates a new [`CargoVerifier`] with bounded timeout clamping.
    pub fn new(mut config: CargoVerifierConfig) -> Self {
        config.timeout = config
            .timeout
            .clamp(Duration::from_millis(100), Duration::from_secs(300));
        Self { config }
    }
}

impl RlvrVerifier for CargoVerifier {
    fn id(&self) -> &ValidatedName {
        &self.config.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let cfg = self.config.clone();
        let non_empty = !response.content.trim().is_empty();
        Box::pin(async move {
            if !non_empty {
                return VerifierSignal::new(
                    cfg.id,
                    false,
                    -10_000,
                    1,
                    "empty response refused before cargo verification",
                );
            }
            let id_for_join = cfg.id.clone();
            match tokio::task::spawn_blocking(move || verify_cargo_blocking(&cfg)).await {
                Ok(signal) => signal,
                Err(err) => VerifierSignal::new(
                    id_for_join,
                    false,
                    -10_000,
                    1,
                    format!("refused: cargo verifier task failed: {err}"),
                ),
            }
        })
    }
}

/// RAII temporary `.lean` file removed deterministically on drop.
struct TempLeanFile {
    path: PathBuf,
}

impl TempLeanFile {
    fn create(source: &str) -> Result<Self, std::io::Error> {
        let pid = std::process::id();
        let seq = NEXT_TEMP_FILE_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("lupum-lean-{pid}-{seq}.lean"));
        let mut file = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)?;
        use std::io::Write;
        file.write_all(source.as_bytes())?;
        file.flush()?;
        Ok(Self { path })
    }
}

impl Drop for TempLeanFile {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

/// Runs Lean / MerCI in a blocking task against an isolated temporary file.
fn verify_lean_blocking(cfg: &LeanVerifierConfig, source: &str) -> VerifierSignal {
    let temp = match TempLeanFile::create(source) {
        Ok(file) => file,
        Err(err) => {
            return VerifierSignal::new(
                cfg.id.clone(),
                false,
                -10_000,
                1,
                format!("refused: could not stage temp lean file: {err}"),
            );
        }
    };
    let mut cmd = Command::new(&cfg.command);
    cmd.args(&cfg.args).arg(&temp.path);
    if let Some(dir) = &cfg.working_dir {
        cmd.current_dir(dir);
    }

    let started = Instant::now();
    let outcome = match run_bounded_command(cmd, cfg.timeout) {
        Ok(out) => out,
        Err(err) => {
            return VerifierSignal::new(
                cfg.id.clone(),
                false,
                -10_000,
                1,
                format!("refused: {err}"),
            );
        }
    };
    let cost_work = elapsed_work_units(started.elapsed());
    let combined = format!("{}\n{}", outcome.stderr, outcome.stdout);

    if outcome.timed_out {
        return VerifierSignal::new(
            cfg.id.clone(),
            false,
            -10_000,
            cost_work,
            format!("refused: lean verifier timed out after {}ms", cfg.timeout.as_millis()),
        );
    }

    if outcome.exit_code == Some(0) {
        if cfg.forbid_sorry {
            if let Some(token) = find_forbidden_lean_token(source) {
                return VerifierSignal::new(
                    cfg.id.clone(),
                    false,
                    -2_500,
                    cost_work,
                    format!("incomplete proof: forbidden token '{token}'"),
                );
            }
            if combined.contains("declaration uses 'sorry'") {
                return VerifierSignal::new(
                    cfg.id.clone(),
                    false,
                    -2_500,
                    cost_work,
                    "incomplete proof: lean reported declaration uses 'sorry'",
                );
            }
        }
        return VerifierSignal::new(cfg.id.clone(), true, 10_000, cost_work, "lean proof verified");
    }

    let summary = first_diagnostic_line(&combined)
        .unwrap_or_else(|| format!("lean exited with status {:?}", outcome.exit_code));
    VerifierSignal::new(cfg.id.clone(), false, -10_000, cost_work, summary)
}

/// Runs scoped `cargo check` or `cargo test` in a blocking task.
fn verify_cargo_blocking(cfg: &CargoVerifierConfig) -> VerifierSignal {
    let mut cmd = Command::new(&cfg.cargo_bin);
    match cfg.mode {
        CargoVerifyMode::Check => {
            cmd.arg("check");
        }
        CargoVerifyMode::Test => {
            cmd.arg("test");
        }
    }
    cmd.arg("--manifest-path")
        .arg(&cfg.manifest_path)
        .arg("--package")
        .arg(cfg.package.as_str());
    if cfg.mode == CargoVerifyMode::Test
        && let Some(filter) = &cfg.test_filter
    {
        cmd.arg("--").arg(filter.as_str());
    }

    let started = Instant::now();
    let outcome = match run_bounded_command(cmd, cfg.timeout) {
        Ok(out) => out,
        Err(err) => {
            return VerifierSignal::new(
                cfg.id.clone(),
                false,
                -10_000,
                1,
                format!("refused: {err}"),
            );
        }
    };
    let cost_work = elapsed_work_units(started.elapsed());
    let combined = format!("{}\n{}", outcome.stdout, outcome.stderr);

    if outcome.timed_out {
        return VerifierSignal::new(
            cfg.id.clone(),
            false,
            -10_000,
            cost_work,
            format!("refused: cargo timed out after {}ms", cfg.timeout.as_millis()),
        );
    }

    if outcome.exit_code == Some(0) {
        let detail = match cfg.mode {
            CargoVerifyMode::Check => format!("cargo check passed for {}", cfg.package),
            CargoVerifyMode::Test => match parse_libtest_counts(&combined) {
                Some((passed, _)) => format!("cargo test passed ({passed} passed) for {}", cfg.package),
                None => format!("cargo test passed for {}", cfg.package),
            },
        };
        return VerifierSignal::new(cfg.id.clone(), true, 10_000, cost_work, detail);
    }

    if cfg.mode == CargoVerifyMode::Test
        && let Some((passed, failed)) = parse_libtest_counts(&combined)
        && passed + failed > 0
    {
        let total = (passed + failed) as i64;
        // Partial credit in -9_000..=5_000 bps so GRPO/RLOO prefers routes that pass more tests.
        let ratio_bps = ((passed as i64) * 14_000) / total;
        let score_bps = (ratio_bps - 9_000).clamp(-9_000, 5_000) as i32;
        return VerifierSignal::new(
            cfg.id.clone(),
            false,
            score_bps,
            cost_work,
            format!(
                "cargo test failed for {} ({passed} passed, {failed} failed)",
                cfg.package
            ),
        );
    }

    let summary = first_diagnostic_line(&combined)
        .unwrap_or_else(|| format!("cargo exited with status {:?}", outcome.exit_code));
    VerifierSignal::new(cfg.id.clone(), false, -10_000, cost_work, summary)
}

/// Bounded result of one external verifier command invocation.
struct CommandOutcome {
    exit_code: Option<i32>,
    timed_out: bool,
    stdout: String,
    stderr: String,
}

/// Spawns `cmd` with bounded pipe readers and hard wall-clock timeout kill.
fn run_bounded_command(mut cmd: Command, timeout: Duration) -> Result<CommandOutcome, String> {
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = cmd
        .spawn()
        .map_err(|err| format!("failed to spawn verifier process: {err}"))?;
    let stdout_pipe = child.stdout.take();
    let stderr_pipe = child.stderr.take();

    let stdout_thread = thread::spawn(move || read_pipe_bounded(stdout_pipe));
    let stderr_thread = thread::spawn(move || read_pipe_bounded(stderr_pipe));

    let deadline = Instant::now() + timeout;
    let mut timed_out = false;
    let exit_code = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status.code(),
            Ok(None) => {
                if Instant::now() >= deadline {
                    timed_out = true;
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                thread::sleep(Duration::from_millis(5));
            }
            Err(err) => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(format!("wait failed: {err}"));
            }
        }
    };

    let stdout = stdout_thread.join().unwrap_or_default();
    let stderr = stderr_thread.join().unwrap_or_default();
    Ok(CommandOutcome {
        exit_code,
        timed_out,
        stdout,
        stderr,
    })
}

/// Drains a child pipe completely (preventing write deadlock) while retaining
/// at most [`MAX_VERIFIER_OUTPUT_BYTES`].
fn read_pipe_bounded<R: Read>(pipe: Option<R>) -> String {
    let Some(mut reader) = pipe else {
        return String::new();
    };
    let mut kept = Vec::new();
    let mut chunk = [0u8; 1024];
    loop {
        match reader.read(&mut chunk) {
            Ok(0) | Err(_) => break,
            Ok(n) => {
                if kept.len() < MAX_VERIFIER_OUTPUT_BYTES {
                    let take = (MAX_VERIFIER_OUTPUT_BYTES - kept.len()).min(n);
                    kept.extend_from_slice(&chunk[..take]);
                }
            }
        }
    }
    String::from_utf8_lossy(&kept).into_owned()
}

/// Extracts Lean source from the first ```` ```lean ```` or ```` ```lean4 ````
/// fenced block if present; otherwise returns `content.trim()`.
pub fn extract_lean_source(content: &str) -> &str {
    for tag in ["```lean4", "```lean"] {
        if let Some(start) = content.find(tag) {
            let after_tag = &content[start + tag.len()..];
            if let Some(nl) = after_tag.find('\n') {
                let body = &after_tag[nl + 1..];
                if let Some(end) = body.find("```") {
                    return body[..end].trim();
                }
            }
        }
    }
    content.trim()
}

/// Scans Lean source outside `--` line comments and nested `/- ... -/` block
/// comments for forbidden proof-bypassing tokens (`sorry`, `admit`, `axiom`,
/// `implemented_by`).
pub fn find_forbidden_lean_token(source: &str) -> Option<&'static str> {
    let stripped = strip_lean_comments(source);
    for token in stripped.split(|ch: char| !(ch.is_ascii_alphanumeric() || ch == '_')) {
        match token {
            "sorry" => return Some("sorry"),
            "admit" => return Some("admit"),
            "axiom" => return Some("axiom"),
            "implemented_by" => return Some("implemented_by"),
            _ => {}
        }
    }
    None
}

/// Strips Lean `--` line comments and nested `/- ... -/` block comments.
fn strip_lean_comments(source: &str) -> String {
    let bytes = source.as_bytes();
    let mut out = String::with_capacity(source.len());
    let mut i = 0;
    let mut block_depth = 0usize;
    let mut in_line_comment = false;

    while i < bytes.len() {
        if in_line_comment {
            if bytes[i] == b'\n' {
                in_line_comment = false;
                out.push('\n');
            }
            i += 1;
            continue;
        }
        if block_depth > 0 {
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                i += 2;
                out.push(' ');
            } else {
                i += 1;
            }
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            in_line_comment = true;
            i += 2;
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth = 1;
            i += 2;
            continue;
        }
        let ch = source[i..].chars().next().expect("valid UTF-8 char");
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// Parses aggregate `(passed, failed)` counts from `cargo test` libtest output.
pub fn parse_libtest_counts(output: &str) -> Option<(u64, u64)> {
    let mut total_passed = 0u64;
    let mut total_failed = 0u64;
    let mut found = false;
    for line in output.lines() {
        let Some(rest) = line.trim().strip_prefix("test result:") else {
            continue;
        };
        let Some((_, after_dot)) = rest.split_once('.') else {
            continue;
        };
        let mut passed = None;
        let mut failed = None;
        for part in after_dot.split(';') {
            let mut words = part.split_whitespace();
            if let (Some(num_str), Some(label)) = (words.next(), words.next())
                && let Ok(num) = num_str.parse::<u64>()
            {
                if label == "passed" {
                    passed = Some(num);
                } else if label == "failed" {
                    failed = Some(num);
                }
            }
        }
        if let (Some(p), Some(f)) = (passed, failed) {
            total_passed = total_passed.saturating_add(p);
            total_failed = total_failed.saturating_add(f);
            found = true;
        }
    }
    found.then_some((total_passed, total_failed))
}

/// Maps wall-clock execution duration to bounded positive `cost_work` units.
fn elapsed_work_units(elapsed: Duration) -> u64 {
    let ms = elapsed.as_millis();
    (ms.min(u128::from(u64::MAX)) as u64 / 10).max(1)
}

/// Extracts the first non-empty single-line diagnostic capped to [`MAX_VERIFIER_DETAIL_BYTES`].
fn first_diagnostic_line(output: &str) -> Option<String> {
    let line = output
        .lines()
        .map(str::trim)
        .find(|line| !line.is_empty())?;
    let mut out = String::with_capacity(line.len().min(MAX_VERIFIER_DETAIL_BYTES));
    for ch in line.chars() {
        let clean = if ch.is_control() { ' ' } else { ch };
        if out.len() + clean.len_utf8() > MAX_VERIFIER_DETAIL_BYTES {
            break;
        }
        out.push(clean);
    }
    let trimmed = out.trim();
    (!trimmed.is_empty()).then(|| trimmed.to_owned())
}

/// Supported Marcellus physics solver environments for RLVR receipt verification.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum PhysicsSolverKind {
    /// `navier`: conservative periodic transport, incompressible Stokes flow, and hybrid episodes.
    Navier,
    /// `max`: conservative electric currents, steady potential solves, and Ohmic heat certificates.
    Max,
    /// `mhd`: coupled quasi-static magnetohydrodynamics (Navier staggered Stokes + Max circuits + Hall CT).
    Mhd,
}

impl PhysicsSolverKind {
    /// Stable lowercase solver label.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Navier => "navier",
            Self::Max => "max",
            Self::Mhd => "mhd",
        }
    }
}

/// Numerical acceptance tolerances enforced by [`MarcellusPhysicsVerifier`].
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct PhysicsReceiptBounds {
    /// Maximum allowed absolute mass/amount conservation drift (`navier`).
    #[serde(default = "default_physics_tol")]
    pub max_mass_drift: f64,
    /// Maximum allowed incompressible velocity divergence residual (`navier`, `mhd`).
    #[serde(default = "default_physics_tol")]
    pub max_divergence_residual: f64,
    /// Maximum allowed Stokes momentum residual (`mhd`).
    #[serde(default = "default_physics_tol")]
    pub max_momentum_residual: f64,
    /// Maximum allowed steady-circuit current residual in amperes (`max`, `mhd`).
    #[serde(default = "default_physics_tol")]
    pub max_current_residual_amperes: f64,
    /// Maximum allowed absolute energy/heat balance defect (`max` watts, `mhd` joules).
    #[serde(default = "default_physics_tol")]
    pub max_energy_balance_defect: f64,
}

const fn default_physics_tol() -> f64 {
    1e-6
}

impl Default for PhysicsReceiptBounds {
    fn default() -> Self {
        Self {
            max_mass_drift: default_physics_tol(),
            max_divergence_residual: default_physics_tol(),
            max_momentum_residual: default_physics_tol(),
            max_current_residual_amperes: default_physics_tol(),
            max_energy_balance_defect: default_physics_tol(),
        }
    }
}

impl PhysicsReceiptBounds {
    /// Validates that every configured tolerance is finite and non-negative.
    pub fn validate(&self) -> Result<(), &'static str> {
        let fields = [
            self.max_mass_drift,
            self.max_divergence_residual,
            self.max_momentum_residual,
            self.max_current_residual_amperes,
            self.max_energy_balance_defect,
        ];
        if fields.iter().all(|v| v.is_finite() && *v >= 0.0) {
            Ok(())
        } else {
            Err("physics verifier tolerances must be finite and >= 0.0")
        }
    }
}

/// Configuration for [`MarcellusPhysicsVerifier`].
#[derive(Clone, Debug)]
pub struct MarcellusPhysicsConfig {
    /// Validated verifier ID (for example `"marcellus-navier"`, `"marcellus-max"`, `"marcellus-mhd"`).
    pub id: ValidatedName,
    /// Required Marcellus solver family.
    pub solver: PhysicsSolverKind,
    /// Conservation and residual bounds checked against each step receipt.
    pub bounds: PhysicsReceiptBounds,
}

/// Structured simulation step receipt emitted by `navier`, `max`, or `mhd` RL environments.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct MarcellusPhysicsReceipt {
    /// Solver family that generated this receipt.
    pub solver: PhysicsSolverKind,
    /// Whether the solver accepted the candidate action/step rather than refusing or cancelling.
    pub accepted: bool,
    /// Simulation timestep in seconds (must be finite and > 0 when present).
    #[serde(default)]
    pub dt_seconds: Option<f64>,
    /// Conservative transport mass/amount drift (`navier`).
    #[serde(default)]
    pub mass_drift: Option<f64>,
    /// Measured discrete velocity divergence residual (`navier`, `mhd`).
    #[serde(default)]
    pub divergence_residual: Option<f64>,
    /// Measured Stokes momentum residual (`mhd`).
    #[serde(default)]
    pub momentum_residual: Option<f64>,
    /// Measured circuit charge-continuity residual in amperes (`max`, `mhd`).
    #[serde(default)]
    pub current_residual_amperes: Option<f64>,
    /// Measured Ohmic dissipation (`max` watts or `mhd` joules, must be finite and >= 0).
    #[serde(default)]
    pub ohmic_heat: Option<f64>,
    /// Measured viscous dissipation (`navier` or `mhd`, must be finite and >= 0).
    #[serde(default)]
    pub viscous_loss: Option<f64>,
    /// Signed full-step energy or port-heat balance defect (`max` watts, `mhd` joules).
    #[serde(default)]
    pub energy_balance_defect: Option<f64>,
}

/// Deterministic RLVR verifier scoring `navier`, `max`, and `mhd` simulation receipts against
/// physical conservation, residual, and energy-ledger gates.
#[derive(Clone, Debug)]
pub struct MarcellusPhysicsVerifier {
    config: MarcellusPhysicsConfig,
}

impl MarcellusPhysicsVerifier {
    /// Validates tolerance bounds and constructs a [`MarcellusPhysicsVerifier`].
    pub fn new(config: MarcellusPhysicsConfig) -> Result<Self, &'static str> {
        config.bounds.validate()?;
        Ok(Self { config })
    }

    /// Evaluates a raw model or environment reply synchronously.
    pub fn evaluate_text(&self, content: &str) -> VerifierSignal {
        let Some(json_slice) = extract_json_object(content) else {
            return VerifierSignal::new(
                self.config.id.clone(),
                false,
                -10_000,
                1,
                "no marcellus physics receipt JSON object found",
            );
        };
        let receipt: MarcellusPhysicsReceipt = match serde_json::from_str(json_slice) {
            Ok(parsed) => parsed,
            Err(err) => {
                return VerifierSignal::new(
                    self.config.id.clone(),
                    false,
                    -10_000,
                    1,
                    format!("invalid physics receipt JSON: {err}"),
                );
            }
        };
        self.evaluate_receipt(&receipt)
    }

    /// Evaluates a parsed [`MarcellusPhysicsReceipt`] against the configured solver gates.
    pub fn evaluate_receipt(&self, r: &MarcellusPhysicsReceipt) -> VerifierSignal {
        let id = self.config.id.clone();
        if r.solver != self.config.solver {
            return VerifierSignal::new(
                id,
                false,
                -10_000,
                1,
                format!(
                    "solver mismatch: expected {}, got {}",
                    self.config.solver.as_str(),
                    r.solver.as_str()
                ),
            );
        }
        if !r.accepted {
            return VerifierSignal::new(
                id,
                false,
                -10_000,
                1,
                format!("{} step refused by solver", r.solver.as_str()),
            );
        }
        if let Some(dt) = r.dt_seconds
            && (!dt.is_finite() || dt <= 0.0)
        {
            return VerifierSignal::new(id, false, -10_000, 1, "dt_seconds must be finite and > 0");
        }
        if let Some(heat) = r.ohmic_heat
            && (!heat.is_finite() || heat < 0.0)
        {
            return VerifierSignal::new(id, false, -10_000, 1, "ohmic_heat must be finite and >= 0");
        }
        if let Some(visc) = r.viscous_loss
            && (!visc.is_finite() || visc < 0.0)
        {
            return VerifierSignal::new(
                id,
                false,
                -10_000,
                1,
                "viscous_loss must be finite and >= 0",
            );
        }

        let b = self.config.bounds;
        let check_bound = |name: &str, val: Option<f64>, max_abs: f64| -> Result<(), String> {
            let v = val.ok_or_else(|| format!("missing required field '{name}'"))?;
            if !v.is_finite() {
                return Err(format!("field '{name}' is non-finite"));
            }
            if v.abs() > max_abs {
                return Err(format!(
                    "field '{name}' |{v:.3e}| exceeds tolerance {max_abs:.3e}"
                ));
            }
            Ok(())
        };

        let gate_result = match self.config.solver {
            PhysicsSolverKind::Navier => {
                check_bound("mass_drift", r.mass_drift, b.max_mass_drift).and_then(|()| {
                    check_bound(
                        "divergence_residual",
                        r.divergence_residual,
                        b.max_divergence_residual,
                    )
                })
            }
            PhysicsSolverKind::Max => check_bound(
                "current_residual_amperes",
                r.current_residual_amperes,
                b.max_current_residual_amperes,
            )
            .and_then(|()| {
                if r.ohmic_heat.is_none() {
                    return Err("missing required field 'ohmic_heat'".to_owned());
                }
                check_bound(
                    "energy_balance_defect",
                    r.energy_balance_defect,
                    b.max_energy_balance_defect,
                )
            }),
            PhysicsSolverKind::Mhd => check_bound(
                "momentum_residual",
                r.momentum_residual,
                b.max_momentum_residual,
            )
            .and_then(|()| {
                check_bound(
                    "divergence_residual",
                    r.divergence_residual,
                    b.max_divergence_residual,
                )
            })
            .and_then(|()| {
                check_bound(
                    "current_residual_amperes",
                    r.current_residual_amperes,
                    b.max_current_residual_amperes,
                )
            })
            .and_then(|()| {
                if r.ohmic_heat.is_none() {
                    return Err("missing required field 'ohmic_heat'".to_owned());
                }
                if r.viscous_loss.is_none() {
                    return Err("missing required field 'viscous_loss'".to_owned());
                }
                check_bound(
                    "energy_balance_defect",
                    r.energy_balance_defect,
                    b.max_energy_balance_defect,
                )
            }),
        };

        match gate_result {
            Ok(()) => VerifierSignal::new(
                id,
                true,
                10_000,
                2,
                format!("{} physics conservation gates certified", r.solver.as_str()),
            ),
            Err(reason) => VerifierSignal::new(id, false, -10_000, 2, reason),
        }
    }
}

impl RlvrVerifier for MarcellusPhysicsVerifier {
    fn id(&self) -> &ValidatedName {
        &self.config.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let signal = self.evaluate_text(&response.content);
        Box::pin(async move { signal })
    }
}

/// Extracts the first JSON object from a ```` ```json ```` fenced block or balanced `{ ... }` span.
pub fn extract_json_object(content: &str) -> Option<&str> {
    if let Some(start) = content.find("```json") {
        let after = &content[start + "```json".len()..];
        if let Some(nl) = after.find('\n') {
            let body = &after[nl + 1..];
            if let Some(end) = body.find("```") {
                return Some(body[..end].trim());
            }
        }
    }
    let bytes = content.as_bytes();
    let start = content.find('{')?;
    let mut depth = 0usize;
    let mut in_string = false;
    let mut escaped = false;
    for (idx, &b) in bytes[start..].iter().enumerate() {
        if in_string {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_string = false;
            }
            continue;
        }
        match b {
            b'"' => in_string = true,
            b'{' => depth += 1,
            b'}' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(&content[start..=start + idx]);
                }
            }
            _ => {}
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use loup::{ModelMessage, RequestId, Role, SessionId, TokenUsage};

    use super::*;

    fn sample_req_resp(content: &str) -> (ChatRequest, ChatResponse) {
        let req = ChatRequest {
            session: SessionId(1),
            request_id: RequestId(0),
            route_hint: None,
            messages: vec![ModelMessage::new(Role::User, "prove it")],
            max_output_tokens: 128,
            max_cost_micro_usd: None,
            routing_seed: 0,
            task_group: None,
            prompt_tokens_upper_bound: Some(16),
        };
        let resp = ChatResponse {
            provider: ValidatedName::new("local").unwrap(),
            model: ValidatedName::new("stub").unwrap(),
            content: content.to_owned(),
            usage: TokenUsage {
                prompt_tokens: 8,
                completion_tokens: 8,
                cached_tokens: 0,
            },
            latency_us: 10,
        };
        (req, resp)
    }

    #[test]
    fn lean_source_extraction_and_nested_comment_sorry_scanner() {
        let fenced = "Here is the proof:\n```lean4\ntheorem id_eq (x : Nat) : x = x := rfl\n```\n";
        assert_eq!(
            extract_lean_source(fenced),
            "theorem id_eq (x : Nat) : x = x := rfl"
        );
        assert_eq!(find_forbidden_lean_token(extract_lean_source(fenced)), None);

        // `sorry` inside line comments or nested block comments must NOT trigger false positives.
        let commented = "-- sorry\n/- outer /- sorry -/ admit -/\ntheorem ok : True := trivial\n";
        assert_eq!(find_forbidden_lean_token(commented), None);

        // Real `sorry`, `admit`, `axiom`, and `implemented_by` outside comments are caught.
        assert_eq!(
            find_forbidden_lean_token("theorem bad : False := by sorry"),
            Some("sorry")
        );
        assert_eq!(
            find_forbidden_lean_token("axiom cheat : False"),
            Some("axiom")
        );
        assert_eq!(
            find_forbidden_lean_token("theorem incomplete : True := by admit"),
            Some("admit")
        );
    }

    #[test]
    fn libtest_summary_parser_sums_multiple_test_binaries() {
        let out = "running 3 tests\ntest result: ok. 3 passed; 0 failed; 0 ignored;\nrunning 4 tests\ntest result: FAILED. 2 passed; 2 failed; 0 ignored;\n";
        assert_eq!(parse_libtest_counts(out), Some((5, 2)));
        assert_eq!(parse_libtest_counts("error[E0425]: cannot find value"), None);
    }

    #[tokio::test]
    async fn lean_verifier_classifies_certified_sorry_error_missing_and_timeout() {
        let id = ValidatedName::new("merci-lean").unwrap();

        // 1. Exit 0 + clean proof -> Certified (+10_000 bps).
        let ok_verifier = LeanProofVerifier::new(LeanVerifierConfig {
            id: id.clone(),
            command: String::from("/bin/sh"),
            args: vec![String::from("-c"), String::from("test -s \"$1\""), String::from("--")],
            working_dir: None,
            timeout: Duration::from_secs(5),
            max_source_bytes: 4096,
            forbid_sorry: true,
        });
        let (req, resp_ok) = sample_req_resp("```lean\ntheorem t : True := trivial\n```");
        let sig_ok = ok_verifier.verify(&req, &resp_ok).await;
        assert!(sig_ok.passed);
        assert_eq!(sig_ok.score_bps(), 10_000);

        // 2. Exit 0 + sorry -> Refuted (-2_500 bps partial signal).
        let (_, resp_sorry) = sample_req_resp("```lean\ntheorem t : True := by sorry\n```");
        let sig_sorry = ok_verifier.verify(&req, &resp_sorry).await;
        assert!(!sig_sorry.passed);
        assert_eq!(sig_sorry.score_bps(), -2_500);
        assert!(sig_sorry.detail.contains("sorry"));

        // 3. Non-zero exit -> Refuted (-10_000 bps) with diagnostic line.
        let fail_verifier = LeanProofVerifier::new(LeanVerifierConfig {
            id: id.clone(),
            command: String::from("/bin/sh"),
            args: vec![
                String::from("-c"),
                String::from("echo 'error: unsolved goals' >&2; exit 1"),
                String::from("--"),
            ],
            working_dir: None,
            timeout: Duration::from_secs(5),
            max_source_bytes: 4096,
            forbid_sorry: true,
        });
        let sig_err = fail_verifier.verify(&req, &resp_ok).await;
        assert!(!sig_err.passed);
        assert_eq!(sig_err.score_bps(), -10_000);
        assert!(sig_err.detail.contains("unsolved goals"));

        // 4. Missing binary -> Refused (detail contains "refused:").
        let missing_verifier = LeanProofVerifier::new(LeanVerifierConfig {
            id: id.clone(),
            command: String::from("/nonexistent-lupum-lean-bin"),
            args: Vec::new(),
            working_dir: None,
            timeout: Duration::from_secs(2),
            max_source_bytes: 4096,
            forbid_sorry: true,
        });
        let sig_missing = missing_verifier.verify(&req, &resp_ok).await;
        assert!(!sig_missing.passed);
        assert!(sig_missing.detail.contains("refused:"));

        // 5. Timeout -> Refused and child killed promptly.
        let slow_verifier = LeanProofVerifier::new(LeanVerifierConfig {
            id,
            command: String::from("/bin/sh"),
            args: vec![String::from("-c"), String::from("sleep 10"), String::from("--")],
            working_dir: None,
            timeout: Duration::from_millis(120),
            max_source_bytes: 4096,
            forbid_sorry: true,
        });
        let sig_timeout = slow_verifier.verify(&req, &resp_ok).await;
        assert!(!sig_timeout.passed);
        assert!(sig_timeout.detail.contains("refused:"));
        assert!(sig_timeout.detail.contains("timed out"));
    }

    #[tokio::test]
    async fn cargo_verifier_scores_full_pass_and_partial_test_failure() {
        let id = ValidatedName::new("cargo-test-wolfgang").unwrap();
        let pkg = ValidatedName::new("wolfgang").unwrap();
        let (req, resp) = sample_req_resp("Applied patch");

        // Simulated passing test run.
        let pass_v = CargoVerifier::new(CargoVerifierConfig {
            id: id.clone(),
            mode: CargoVerifyMode::Test,
            manifest_path: PathBuf::from("Cargo.toml"),
            package: pkg.clone(),
            test_filter: None,
            cargo_bin: String::from("/bin/echo"),
            timeout: Duration::from_secs(5),
        });
        let sig_pass = pass_v.verify(&req, &resp).await;
        assert!(sig_pass.passed);
        assert_eq!(sig_pass.score_bps(), 10_000);

        // Simulated partial failure (3 passed, 1 failed) via tiny shell wrapper.
        let script_path = std::env::temp_dir().join(format!(
            "lupum-mock-cargo-{}.sh",
            std::process::id()
        ));
        std::fs::write(
            &script_path,
            "#!/bin/sh\necho 'test result: FAILED. 3 passed; 1 failed; 0 ignored;'\nexit 101\n",
        )
        .unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mut perms = std::fs::metadata(&script_path).unwrap().permissions();
            perms.set_mode(0o755);
            std::fs::set_permissions(&script_path, perms).unwrap();
        }
        let partial_v = CargoVerifier::new(CargoVerifierConfig {
            id,
            mode: CargoVerifyMode::Test,
            manifest_path: PathBuf::from("Cargo.toml"),
            package: pkg,
            test_filter: None,
            cargo_bin: script_path.to_string_lossy().into_owned(),
            timeout: Duration::from_secs(5),
        });
        let sig_partial = partial_v.verify(&req, &resp).await;
        let _ = std::fs::remove_file(&script_path);
        assert!(!sig_partial.passed);
        // 3/4 passed -> (3 * 14_000 / 4) - 9_000 = +1_500 bps (> -10_000 compile failure).
        assert_eq!(sig_partial.score_bps(), 1_500);
        assert!(sig_partial.detail.contains("3 passed, 1 failed"));
    }

    #[tokio::test]
    async fn marcellus_physics_verifier_checks_navier_max_and_mhd_receipts() {
        let navier_v = MarcellusPhysicsVerifier::new(MarcellusPhysicsConfig {
            id: ValidatedName::new("marcellus-navier").unwrap(),
            solver: PhysicsSolverKind::Navier,
            bounds: PhysicsReceiptBounds::default(),
        })
        .unwrap();
        let max_v = MarcellusPhysicsVerifier::new(MarcellusPhysicsConfig {
            id: ValidatedName::new("marcellus-max").unwrap(),
            solver: PhysicsSolverKind::Max,
            bounds: PhysicsReceiptBounds::default(),
        })
        .unwrap();
        let mhd_v = MarcellusPhysicsVerifier::new(MarcellusPhysicsConfig {
            id: ValidatedName::new("marcellus-mhd").unwrap(),
            solver: PhysicsSolverKind::Mhd,
            bounds: PhysicsReceiptBounds::default(),
        })
        .unwrap();

        // 1. Navier accepted periodic transport + Stokes step passes.
        let (req, resp) = sample_req_resp(
            r#"[lupum-hosted] {"solver":"navier","accepted":true,"dt_seconds":0.01,"mass_drift":1e-12,"divergence_residual":2e-9,"viscous_loss":0.04}"#,
        );
        let s = navier_v.verify(&req, &resp).await;
        assert!(s.passed, "navier failed: {}", s.detail);
        assert_eq!(s.score_bps(), 10_000);

        // 2. Max steady current + Ohmic heat certificate passes; negative Ohmic heat is refused.
        let (req, resp_max_ok) = sample_req_resp(
            r#"```json
{"solver":"max","accepted":true,"current_residual_amperes":0.0,"ohmic_heat":4.0,"energy_balance_defect":1e-11}
```"#,
        );
        assert!(max_v.verify(&req, &resp_max_ok).await.passed);
        let (_, resp_max_bad) = sample_req_resp(
            r#"{"solver":"max","accepted":true,"current_residual_amperes":0.0,"ohmic_heat":-0.5,"energy_balance_defect":0.0}"#,
        );
        let s_bad = max_v.verify(&req, &resp_max_bad).await;
        assert!(!s_bad.passed);
        assert!(s_bad.detail.contains("ohmic_heat"));

        // 3. MHD coupled step passes within tolerances and fails when energy ledger drifts.
        let (_, resp_mhd_ok) = sample_req_resp(
            r#"{"solver":"mhd","accepted":true,"dt_seconds":0.005,"momentum_residual":5e-9,"divergence_residual":1e-10,"current_residual_amperes":2e-10,"ohmic_heat":0.12,"viscous_loss":0.03,"energy_balance_defect":4e-9}"#,
        );
        assert!(mhd_v.verify(&req, &resp_mhd_ok).await.passed);

        let (_, resp_mhd_drift) = sample_req_resp(
            r#"{"solver":"mhd","accepted":true,"dt_seconds":0.005,"momentum_residual":5e-9,"divergence_residual":1e-10,"current_residual_amperes":2e-10,"ohmic_heat":0.12,"viscous_loss":0.03,"energy_balance_defect":2e-2}"#,
        );
        let s_drift = mhd_v.verify(&req, &resp_mhd_drift).await;
        assert!(!s_drift.passed);
        assert!(s_drift.detail.contains("energy_balance_defect"));

        // 4. Solver mismatch and refused steps fail closed.
        let s_mismatch = mhd_v.verify(&req, &resp).await;
        assert!(!s_mismatch.passed);
        assert!(s_mismatch.detail.contains("solver mismatch"));
    }
}
