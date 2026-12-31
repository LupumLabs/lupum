//! External process RLVR verifiers (Lean 4 / MerCI proof checker and Cargo compiler/test runner).

use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use loup::{ChatRequest, ChatResponse, ValidatedName, VerifierSignal};

use super::{RlvrVerifier, VerifierFuture};
use maximum::audit::{is_in_a_lean_name, lean_code, names_doc_verso};

/// Hard ceiling on captured stdout/stderr bytes per external verifier invocation.
const MAX_VERIFIER_OUTPUT_BYTES: usize = 16 * 1024;

/// Maximum redacted diagnostic summary bytes recorded inside `VerifierSignal::detail`.
const MAX_VERIFIER_DETAIL_BYTES: usize = 240;

/// Monotonic counter for collision-free temporary `.lean` filenames.
static NEXT_TEMP_FILE_SEQ: AtomicU64 = AtomicU64::new(1);

/// Configuration for [`LeanProofVerifier`] (Lean 4 / MerCI proof checking).
///
/// # Security / Sandbox Boundary
///
/// Lexical pre-screening (`find_forbidden_lean_token`, `find_forbidden_lean_command`) is
/// defense-in-depth only and cannot substitute for OS-level sandboxing when invoking `lean` on
/// untrusted model output. Always run `LeanProofVerifier` inside an isolated container or OS
/// sandbox (unprivileged user, seccomp, read-only filesystem, disabled network, bounded CPU/RAM).
///
/// Whoever writes a proof is not trusted, but whoever writes this is. What it names decides what a proof can do:
///
/// - Every module that the program can import is trusted too. None may define a parser that reads what is in a
///   comment as code, as the text of a proof is searched for forbidden words without its comments.
/// - A program that is called `lean` has to be Lean itself, or one that calls it with the same arguments. If it
///   adds any, such as `-Ddoc.verso=true`, call it something else. Then documentation is searched too.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LeanVerifierConfig {
    /// Validated verifier ID exposed in episode records and API selection.
    pub id: ValidatedName,
    /// Executable name or path (for example `"lean"`, `"lake"`, or `"merci"`). It is trusted, as said above.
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
///
/// Lexical pre-screening is defense-in-depth only; untrusted model outputs must still be checked
/// inside an OS-level sandbox (unprivileged container, seccomp, read-only FS, no network).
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
        use std::collections::hash_map::RandomState;
        use std::hash::BuildHasher;
        use std::io::Write;
        use std::time::SystemTime;

        let pid = std::process::id();
        let dir = std::env::temp_dir();
        let mut last_err = None;
        for _ in 0..8 {
            let seq = NEXT_TEMP_FILE_SEQ.fetch_add(1, Ordering::Relaxed);
            let now_ns = SystemTime::now()
                .duration_since(SystemTime::UNIX_EPOCH)
                .map_or(0u128, |d| d.as_nanos());
            let nonce = RandomState::new().hash_one((pid, seq, now_ns, Instant::now()));
            let path = dir.join(format!("lupum-lean-{pid}-{seq}-{nonce:016x}.lean"));
            match std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&path)
            {
                Ok(mut file) => {
                    file.write_all(source.as_bytes())?;
                    file.flush()?;
                    return Ok(Self { path });
                }
                Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => {
                    last_err = Some(err);
                }
                Err(err) => return Err(err),
            }
        }
        Err(last_err.unwrap_or_else(|| {
            std::io::Error::new(
                std::io::ErrorKind::AlreadyExists,
                "failed to allocate unique temporary lean file",
            )
        }))
    }
}

impl Drop for TempLeanFile {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

/// Runs Lean / MerCI in a blocking task against an isolated temporary file.
fn verify_lean_blocking(cfg: &LeanVerifierConfig, source: &str) -> VerifierSignal {
    // Before and after Lean runs, the same is taken for a comment.
    let code = lean_code(source, runs_docs(cfg, source));
    if let Some(construct) = forbidden_command_in(&code) {
        return VerifierSignal::new(
            cfg.id.clone(),
            false,
            -10_000,
            1,
            format!("refused: disallowed Lean execution/IO construct '{construct}'"),
        );
    }
    if cfg.forbid_sorry
        && let Some(token) = forbidden_token_in(&code)
    {
        return VerifierSignal::new(
            cfg.id.clone(),
            false,
            -2_500,
            1,
            format!("incomplete proof: forbidden token '{token}'"),
        );
    }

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
    cmd.args(&cfg.args);
    if cfg.forbid_sorry && lean_invocation_options(cfg).is_some() {
        cmd.arg("-Dwarn.sorry=true");
    }
    cmd.arg(&temp.path);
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
            format!(
                "refused: lean verifier timed out after {}ms",
                cfg.timeout.as_millis()
            ),
        );
    }

    if outcome.exit_code == Some(0) {
        if cfg.forbid_sorry {
            if let Some(token) = forbidden_token_in(&code) {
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
        return VerifierSignal::new(
            cfg.id.clone(),
            true,
            10_000,
            cost_work,
            "lean proof verified",
        );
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
            format!(
                "refused: cargo timed out after {}ms",
                cfg.timeout.as_millis()
            ),
        );
    }

    if outcome.exit_code == Some(0) {
        let detail = match cfg.mode {
            CargoVerifyMode::Check => format!("cargo check passed for {}", cfg.package),
            CargoVerifyMode::Test => match parse_libtest_counts(&combined) {
                Some((passed, _)) => {
                    format!("cargo test passed ({passed} passed) for {}", cfg.package)
                }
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

/// Spawns `cmd` with bounded pipe readers, isolated process group on Unix,
/// and hard wall-clock timeout kill.
fn run_bounded_command(mut cmd: Command, timeout: Duration) -> Result<CommandOutcome, String> {
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt as _;
        cmd.process_group(0);
    }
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

/// Returns the Lean CLI option slice when `cfg` invokes `lean` directly or via `lake env lean`.
fn lean_invocation_options(cfg: &LeanVerifierConfig) -> Option<&[String]> {
    let is = |command: &str, names: [&str; 2]| {
        let name = Path::new(command).file_name();
        name.is_some_and(|name| names.iter().any(|it| name == *it))
    };
    let is_lean = |command: &str| is(command, ["lean", "lean.exe"]);
    match &cfg.args[..] {
        options if is_lean(&cfg.command) => Some(options),
        [env, lean, options @ ..]
            if is(&cfg.command, ["lake", "lake.exe"]) && env == "env" && is_lean(lean) =>
        {
            Some(options)
        }
        _ => None,
    }
}

/// Whether Lean may run what is in the documentation, as the option `doc.verso` has it do. It is only known not
/// to if Lean itself is called, and neither the `source` nor the options name that one. Another program, such as
/// `lake lean`, may set it, and so may what Lean loads. By [`LeanVerifierConfig`], what is called `lean` is Lean.
fn runs_docs(cfg: &LeanVerifierConfig, source: &str) -> bool {
    let Some(options) = lean_invocation_options(cfg) else {
        return true;
    };
    let loads = ["--load-dynlib", "--plugin", "--setup"];
    names_doc_verso(source)
        || options.iter().any(|option| {
            // Lean also takes only the first letters of a long name.
            let name = option.split('=').next().unwrap_or_default();
            name.len() > 2 && loads.iter().any(|it| it.starts_with(name))
        })
        || sets_doc_verso(options)
}

/// Whether one of the `options` of Lean may be a `-D` for `doc.verso`, or for one below it. The `-D` can come after
/// others of one letter, as in `-qDdoc.verso=true`, or be the argument before. Which of those take a value is not
/// looked at: whatever is such a setting counts, as Lean has no use for one anywhere else.
fn sets_doc_verso(options: &[String]) -> bool {
    let sets = |option: &str| {
        // Without a value, Lean refuses it.
        let name = option.split_once('=').map_or("", |(name, _)| name);
        let name = name.replace(['«', '»'], "");
        // With this before it, Lean does not mind if there is no such option.
        let name = name.strip_prefix("weak.").unwrap_or(&name);
        let below = name.strip_prefix("doc.verso");
        below.is_some_and(|below| below.is_empty() || below.starts_with('.'))
    };
    options.iter().any(|option| {
        let is_short = option.starts_with('-') && !option.starts_with("--");
        let mut after_d = option.match_indices('D').filter(|_| is_short);
        sets(option) || after_d.any(|(at, _)| sets(&option[at + 1..]))
    })
}

/// Scans Lean source outside what surely is a comment (`-- ...` or nested `/- ... -/`,
/// after white space) for forbidden proof-bypassing tokens (`sorry`, `sorryAx`, `warn.sorry`,
/// `admit`, `axiom`, `implemented_by`).
///
/// If the source names the option `doc.verso`, its documentation is no comment. This cannot see whether Lean
/// is given that option in another way, but [`LeanProofVerifier`] does.
pub fn find_forbidden_lean_token(source: &str) -> Option<&'static str> {
    forbidden_token_in(&lean_code(source, names_doc_verso(source)))
}

fn forbidden_token_in(code: &str) -> Option<&'static str> {
    if names_warn_sorry(code) {
        return Some("warn.sorry");
    }
    for token in code.split(|ch: char| !(ch.is_ascii_alphanumeric() || ch == '_')) {
        match token {
            "sorry" => return Some("sorry"),
            "sorryAx" => return Some("sorryAx"),
            "admit" => return Some("admit"),
            "axiom" => return Some("axiom"),
            "implemented_by" => return Some("implemented_by"),
            _ => {}
        }
    }
    None
}

/// Scans Lean source, as [`find_forbidden_lean_token`] does, for disallowed metaprogramming, IO, or FFI
/// execution constructs (`#eval`, `run_cmd`, `run_tac`, `elab`, `elab_rules`, `macro`, `macro_rules`,
/// `syntax`, `initialize`, `builtin_initialize`, `csimp`, `IO.Process`, `IO.FS`, `open IO`,
/// `extern_lib`, `extern`, which is an attribute, `unsafe`) before spawning an external `lean` process.
pub fn find_forbidden_lean_command(source: &str) -> Option<&'static str> {
    forbidden_command_in(&lean_code(source, names_doc_verso(source)))
}

fn forbidden_command_in(code: &str) -> Option<&'static str> {
    // Check `#eval` (allowing any whitespace or stripped comments between `#` and `eval`).
    let mut rest = code;
    while let Some(hash_idx) = rest.find('#') {
        let after_hash = rest[hash_idx + 1..].trim_start();
        if let Some(after_kw) = after_hash.strip_prefix("eval") {
            let next_is_ident = after_kw
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
            if !next_is_ident {
                return Some("#eval");
            }
        }
        rest = &rest[hash_idx + 1..];
    }

    // Check normalized dotted IO/Process/FS paths (`IO.Process`, `IO . Process`, `«IO».Process`,
    // `Process.output`, `FS.readFile`, ...) and `open IO` clauses in a single linear scan.
    if let Some(found) = scan_normalized_io_constructs(code) {
        return Some(found);
    }

    // Check standalone dangerous keywords and metaprogramming/elaborator entry points.
    for token in code.split(|ch: char| !(ch.is_ascii_alphanumeric() || ch == '_')) {
        match token {
            "run_cmd" => return Some("run_cmd"),
            "run_tac" => return Some("run_tac"),
            "elab" => return Some("elab"),
            "elab_rules" => return Some("elab_rules"),
            "macro" => return Some("macro"),
            "macro_rules" => return Some("macro_rules"),
            "syntax" => return Some("syntax"),
            "initialize" => return Some("initialize"),
            "builtin_initialize" => return Some("builtin_initialize"),
            "extern_lib" => return Some("extern_lib"),
            "unsafe" => return Some("unsafe"),
            "csimp" => return Some("csimp"),
            _ => {}
        }
    }

    // Where the list of attributes ends that this is in is not clear if a comment or a string in it has a
    // bracket. As part of a longer unquoted name (such as `extern'` or `a.«extern»`), or a quoted name
    // after white space before conservative fallback, it is no attribute; quoted names after punctuation
    // such as `(«my extern name»)` stay conservatively refused.
    let is_in_a_name =
        |c: char| c.is_alphanumeric() || is_in_a_lean_name(c) || matches!(c, '.' | '«' | '»');
    let mut names = code.split(|c| !is_in_a_name(c));
    let is_there = names.any(|name| name.trim_matches(['«', '»']) == "extern");
    is_there.then_some("@[extern]")
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum LeanScanTok<'a> {
    Word(&'a str),
    Dot,
    Newline,
    Other,
}

fn next_lean_scan_tok(rest: &str) -> Option<(LeanScanTok<'_>, &str)> {
    let mut s = rest;
    loop {
        let ch = s.chars().next()?;
        if ch == '\n' {
            return Some((LeanScanTok::Newline, &s[1..]));
        }
        if ch.is_whitespace() {
            s = &s[ch.len_utf8()..];
            continue;
        }
        if ch == '.' {
            return Some((LeanScanTok::Dot, &s[1..]));
        }
        if ch.is_alphanumeric() || is_in_a_lean_name(ch) || matches!(ch, '«' | '»') {
            let end = s
                .find(|c: char| {
                    !(c.is_alphanumeric() || is_in_a_lean_name(c) || matches!(c, '«' | '»'))
                })
                .unwrap_or(s.len());
            let word = s[..end].trim_matches(['«', '»']);
            return Some((LeanScanTok::Word(word), &s[end..]));
        }
        return Some((LeanScanTok::Other, &s[ch.len_utf8()..]));
    }
}

/// Checks whether `code` names the Lean option `warn.sorry` (or `weak.warn.sorry`), including
/// guillemet-quoted (`«warn».«sorry»`) or dot-spaced (`warn . sorry`) forms.
fn names_warn_sorry(code: &str) -> bool {
    let mut rest = code;
    let mut prev_prev: Option<&str> = None;
    let mut prev_word: Option<&str> = None;
    let mut saw_dot = false;
    while let Some((tok, next)) = next_lean_scan_tok(rest) {
        rest = next;
        match tok {
            LeanScanTok::Word(w) => {
                if saw_dot && prev_word == Some("warn") && w == "sorry" {
                    let allowed_prefix = prev_prev.is_none() || prev_prev == Some("weak");
                    if allowed_prefix {
                        return true;
                    }
                }
                prev_prev = if saw_dot { prev_word } else { None };
                prev_word = Some(w);
                saw_dot = false;
            }
            LeanScanTok::Dot => {
                if prev_word.is_some() {
                    saw_dot = true;
                }
            }
            LeanScanTok::Newline | LeanScanTok::Other => {
                prev_prev = None;
                prev_word = None;
                saw_dot = false;
            }
        }
    }
    false
}

/// Scans `code` in a single linear pass for normalized `IO.Process` / `IO.FS` references,
/// unqualified `Process.{spawn,output,run}` / `FS.{readFile,writeFile,lines,Handle,removeFile,createDir,createDirAll}`
/// calls, and `open IO` namespace directives.
fn scan_normalized_io_constructs(code: &str) -> Option<&'static str> {
    let mut rest = code;
    let mut prev_word: Option<&str> = None;
    let mut saw_dot = false;
    let mut in_open_clause = false;

    while let Some((tok, next)) = next_lean_scan_tok(rest) {
        rest = next;
        match tok {
            LeanScanTok::Word(w) => {
                if saw_dot {
                    match (prev_word, w) {
                        (Some("IO"), "Process") => return Some("IO.Process"),
                        (Some("IO"), "FS") => return Some("IO.FS"),
                        (Some("Process"), "spawn" | "output" | "run") => {
                            return Some("IO.Process");
                        }
                        (
                            Some("FS"),
                            "readFile" | "writeFile" | "lines" | "Handle" | "removeFile"
                            | "createDir" | "createDirAll",
                        ) => return Some("IO.FS"),
                        _ => {}
                    }
                }
                if in_open_clause {
                    if w == "IO" && !saw_dot {
                        return Some("open IO");
                    }
                    if matches!(
                        w,
                        "in" | "hiding"
                            | "renaming"
                            | "only"
                            | "def"
                            | "theorem"
                            | "lemma"
                            | "example"
                            | "structure"
                            | "inductive"
                            | "class"
                            | "instance"
                            | "namespace"
                            | "section"
                            | "end"
                            | "private"
                            | "protected"
                            | "noncomputable"
                            | "abbrev"
                            | "where"
                    ) {
                        in_open_clause = false;
                    }
                } else if w == "open" && !saw_dot {
                    in_open_clause = true;
                }
                prev_word = Some(w);
                saw_dot = false;
            }
            LeanScanTok::Dot => {
                if prev_word.is_some() {
                    saw_dot = true;
                }
            }
            LeanScanTok::Newline => {
                prev_word = None;
                saw_dot = false;
                in_open_clause = false;
            }
            LeanScanTok::Other => {
                prev_word = None;
                saw_dot = false;
            }
        }
    }
    None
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
