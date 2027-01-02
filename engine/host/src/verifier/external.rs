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

/// Distinguishes concurrent name candidates. Exclusive creation decides ownership.
static NEXT_TEMP_FILE_SEQ: AtomicU64 = AtomicU64::new(1);

/// Configuration for [`LeanProofVerifier`] (Lean 4 / MerCI proof checking).
///
/// # Sandbox boundary
///
/// Lexical checks cannot isolate untrusted proofs. The operator must sandbox the verifier
/// with restricted filesystem access, no network, and bounded CPU and memory.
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
/// Untrusted proofs require the isolation described in [`LeanVerifierConfig`].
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

/// Owns cleanup of an exclusively created proof file, including a partial write.
struct TempLeanFile {
    path: PathBuf,
}

impl TempLeanFile {
    fn create(source: &str) -> std::io::Result<Self> {
        use std::io::Write;

        Self::create_with(Self::candidate, |mut file| {
            file.write_all(source.as_bytes())?;
            file.flush()
        })
    }

    fn candidate() -> PathBuf {
        use std::collections::hash_map::RandomState;
        use std::hash::BuildHasher;

        let pid = std::process::id();
        let seq = NEXT_TEMP_FILE_SEQ.fetch_add(1, Ordering::Relaxed);
        let nonce = RandomState::new().hash_one((pid, seq, Instant::now()));
        std::env::temp_dir().join(format!("lupum-lean-{nonce:016x}.lean"))
    }

    fn create_with(
        mut candidate: impl FnMut() -> PathBuf,
        write: impl FnOnce(std::fs::File) -> std::io::Result<()>,
    ) -> std::io::Result<Self> {
        use std::io::ErrorKind;

        let mut options = std::fs::OpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        for _ in 0..8 {
            let path = candidate();
            let file = match options.open(&path) {
                Ok(file) => file,
                Err(err) if err.kind() == ErrorKind::AlreadyExists => continue,
                Err(err) => return Err(err),
            };
            let proof = Self { path };
            write(file)?;
            return Ok(proof);
        }
        Err(std::io::Error::new(
            ErrorKind::AlreadyExists,
            "temporary Lean file name collisions exhausted all attempts",
        ))
    }
}

impl Drop for TempLeanFile {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

/// Runs Lean / MerCI in a blocking task against an isolated temporary file.
fn verify_lean_blocking(cfg: &LeanVerifierConfig, source: &str) -> VerifierSignal {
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
    let cmd = lean_command(cfg, &temp.path);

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
            if combined.contains("declaration uses `sorry`")
                || combined.contains("declaration uses 'sorry'")
            {
                return VerifierSignal::new(
                    cfg.id.clone(),
                    false,
                    -2_500,
                    cost_work,
                    "incomplete proof: lean reported declaration uses 'sorry'",
                );
            }
            if outcome.output_truncated {
                return VerifierSignal::new(
                    cfg.id.clone(),
                    false,
                    -10_000,
                    cost_work,
                    "refused: lean diagnostics exceeded the capture limit",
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
    output_truncated: bool,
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

    let (Ok(stdout), Ok(stderr)) = (stdout_thread.join(), stderr_thread.join()) else {
        return Err("verifier output reader panicked".into());
    };
    let stdout = stdout.map_err(|err| format!("verifier stdout read failed: {err}"))?;
    let stderr = stderr.map_err(|err| format!("verifier stderr read failed: {err}"))?;
    Ok(CommandOutcome {
        exit_code,
        timed_out,
        stdout: stdout.text,
        stderr: stderr.text,
        output_truncated: stdout.truncated || stderr.truncated,
    })
}

struct CapturedPipe {
    text: String,
    truncated: bool,
}

/// Drain past the cap so the child can finish. Strict Lean needs complete diagnostics.
fn read_pipe_bounded<R: Read>(pipe: Option<R>) -> std::io::Result<CapturedPipe> {
    let mut reader = pipe.ok_or_else(|| std::io::Error::other("missing verifier pipe"))?;
    let mut kept = Vec::new();
    reader
        .by_ref()
        .take(MAX_VERIFIER_OUTPUT_BYTES as u64)
        .read_to_end(&mut kept)?;
    let discarded = std::io::copy(&mut reader, &mut std::io::sink())?;
    let mut text = String::from_utf8_lossy(&kept).into_owned();
    let truncated = discarded != 0 || text.len() > MAX_VERIFIER_OUTPUT_BYTES;
    text.truncate(text.floor_char_boundary(MAX_VERIFIER_OUTPUT_BYTES));
    Ok(CapturedPipe { text, truncated })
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

fn lean_command(cfg: &LeanVerifierConfig, proof: &Path) -> Command {
    let mut cmd = Command::new(&cfg.command);
    if cfg.forbid_sorry
        && let Some(lean_args) = lean_invocation_options(cfg)
    {
        // Override earlier settings before Lean treats further arguments as file names.
        let end = cfg.args.len() - lean_args.len() + lean_options_end(lean_args);
        let (options, rest) = cfg.args.split_at(end);
        cmd.args(options).arg("-Dwarn.sorry=true").args(rest);
    } else {
        cmd.args(&cfg.args);
    }
    cmd.arg(proof);
    if let Some(dir) = &cfg.working_dir {
        cmd.current_dir(dir);
    }
    cmd
}

/// Lean 4.31 consumes separate option values before recognizing `--` or `--run`.
fn lean_options_end(args: &[String]) -> usize {
    const LONG_WITH_VALUE: &[&str] = &[
        "o",
        "i",
        "c",
        "bc",
        "root",
        "trust",
        "memory",
        "timeout",
        "threads",
        "tstack",
        "plugin",
        "load-dynlib",
        "setup",
        "error",
        "debug",
    ];
    let mut options = args.iter().enumerate();
    while let Some((index, arg)) = options.next() {
        if matches!(arg.as_str(), "--" | "--run" | "--ru") {
            return index;
        }
        let takes_next = if let Some(name) = arg.strip_prefix("--") {
            // Long names admit prefixes. An attached `=value` never matches.
            LONG_WITH_VALUE.iter().any(|full| full.starts_with(name))
        } else if let Some(short) = arg.strip_prefix('-') {
            // The first option needing a value consumes the rest of its cluster, if any.
            let mut flags = short.bytes();
            match flags.find(|flag| b"roicbRtMTjspluEDB".contains(flag)) {
                Some(b'r') => return index,
                Some(_) => flags.len() == 0,
                None => false,
            }
        } else {
            false
        };
        if takes_next {
            options.next();
        }
    }
    args.len()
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
/// after white space) for forbidden proof-bypassing tokens (`sorry`, `admit`, `axiom`,
/// `implemented_by`).
///
/// If the source names the option `doc.verso`, its documentation is no comment. This cannot see whether Lean
/// is given that option in another way, but [`LeanProofVerifier`] does.
pub fn find_forbidden_lean_token(source: &str) -> Option<&'static str> {
    forbidden_token_in(&lean_code(source, names_doc_verso(source)))
}

fn forbidden_token_in(code: &str) -> Option<&'static str> {
    for token in code.split(|ch: char| !(ch.is_ascii_alphanumeric() || ch == '_')) {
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

/// Scans Lean source, as [`find_forbidden_lean_token`] does, for disallowed metaprogramming, IO, or FFI
/// execution constructs (`#eval`, `run_cmd`, `IO.Process`, `IO.FS`, `extern_lib`,
/// `extern`, which is an attribute, `unsafe`) before spawning an external `lean` process.
pub fn find_forbidden_lean_command(source: &str) -> Option<&'static str> {
    forbidden_command_in(&lean_code(source, names_doc_verso(source)))
}

fn forbidden_command_in(code: &str) -> Option<&'static str> {
    // Check `#eval` (allowing optional spaces between `#` and `eval`).
    let mut rest = code;
    while let Some(hash_idx) = rest.find('#') {
        let after_hash = rest[hash_idx + 1..].trim_start_matches([' ', '\t']);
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

    // Check dotted IO / FFI module prefixes at identifier boundaries.
    for needle in ["IO.Process", "IO.FS"] {
        if contains_bounded_dotted_ident(code, needle) {
            return Some(needle);
        }
    }

    // Check standalone dangerous keywords.
    for token in code.split(|ch: char| !(ch.is_ascii_alphanumeric() || ch == '_')) {
        match token {
            "run_cmd" => return Some("run_cmd"),
            "extern_lib" => return Some("extern_lib"),
            "unsafe" => return Some("unsafe"),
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

fn contains_bounded_dotted_ident(haystack: &str, needle: &str) -> bool {
    let mut from = 0;
    while let Some(rel) = haystack[from..].find(needle) {
        let start = from + rel;
        let end = start + needle.len();
        let prev_ok = haystack[..start]
            .chars()
            .next_back()
            .is_none_or(|c| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'));
        let next_ok = haystack[end..]
            .chars()
            .next()
            .is_none_or(|c| !(c.is_ascii_alphanumeric() || c == '_'));
        if prev_ok && next_ok {
            return true;
        }
        from = start + 1;
    }
    false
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

#[cfg(test)]
mod lean_command_tests {
    use super::*;

    fn check(command: &str, args: &[&str], strict: bool, expected: &[&str]) {
        let mut cfg = LeanVerifierConfig::new(ValidatedName::new("lean").unwrap());
        cfg.command = command.to_owned();
        cfg.args = args.iter().map(|s| (*s).to_owned()).collect();
        cfg.forbid_sorry = strict;
        let cmd = lean_command(&cfg, Path::new("proof.lean"));
        assert_eq!(cmd.get_program(), command);
        assert_eq!(cmd.get_args().collect::<Vec<_>>(), expected);
    }

    #[test]
    fn strict_warnings_override_lean_options_before_the_terminator() {
        let off = "-Dwarn.sorry=false";
        let on = "-Dwarn.sorry=true";
        check("lean", &[off, "--"], true, &[off, on, "--", "proof.lean"]);
        check(
            "bin/lake",
            &["env", "bin/lean", off, "--"],
            true,
            &["env", "bin/lean", off, on, "--", "proof.lean"],
        );
        check("lean.exe", &[off], true, &[off, on, "proof.lean"]);
        check("lean", &["--"], false, &["--", "proof.lean"]);
        check("merci", &["--"], true, &["--", "proof.lean"]);
    }

    #[test]
    fn lean_checker_scripts_keep_the_proof_as_their_argument() {
        let on = "-Dwarn.sorry=true";
        for run in ["--run", "--ru", "-r", "-qr"] {
            check(
                "lean",
                &[run, "checker.lean"],
                true,
                &[on, run, "checker.lean", "proof.lean"],
            );
            check(
                "lake",
                &["env", "lean", run, "checker.lean", "--"],
                true,
                &["env", "lean", on, run, "checker.lean", "--", "proof.lean"],
            );
        }
        check(
            "lean",
            &["-R", "--run", "-q"],
            true,
            &["-R", "--run", "-q", on, "proof.lean"],
        );
        check(
            "lean",
            &["-Rrun", "-q"],
            true,
            &["-Rrun", "-q", on, "proof.lean"],
        );
    }

    #[test]
    fn lean_root_values_are_distinct_from_the_option_terminator() {
        let on = "-Dwarn.sorry=true";
        for root in ["-R", "-qR", "--root", "--roo"] {
            check(
                "lean",
                &[root, "--", "-q"],
                true,
                &[root, "--", "-q", on, "proof.lean"],
            );
            check(
                "lake",
                &["env", "lean", root, "--", "--"],
                true,
                &["env", "lean", root, "--", on, "--", "proof.lean"],
            );
        }
        for root in ["-qRsrcR", "--root=--"] {
            check("lean", &[root, "--"], true, &[root, on, "--", "proof.lean"]);
        }
    }
}

#[cfg(test)]
mod temp_lean_file_tests {
    use super::TempLeanFile;
    use std::fs;
    use std::io::{ErrorKind, Write};

    #[test]
    fn proof_is_private_until_removed_on_drop() {
        let source = "example : True := trivial\n";
        let file = TempLeanFile::create(source).unwrap();
        let path = file.path.clone();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(
                fs::metadata(&path).unwrap().permissions().mode() & 0o777,
                0o600
            );
        }
        assert_eq!(fs::read_to_string(&path).unwrap(), source);
        drop(file);
        assert!(!path.try_exists().unwrap());
    }

    #[test]
    fn repeated_collisions_leave_the_existing_file_intact() {
        let existing = TempLeanFile::create("original").unwrap();
        let mut attempts = 0;
        let result = TempLeanFile::create_with(
            || {
                attempts += 1;
                existing.path.clone()
            },
            |_| panic!("opened an existing file"),
        );
        assert!(matches!(result, Err(err) if err.kind() == ErrorKind::AlreadyExists));
        assert_eq!(attempts, 8);
        assert_eq!(fs::read_to_string(&existing.path).unwrap(), "original");
    }

    #[test]
    fn failed_staging_removes_the_partial_proof() {
        let existing = TempLeanFile::create("original").unwrap();
        let path = TempLeanFile::candidate();
        let mut candidates = [existing.path.clone(), path.clone()].into_iter();
        let result = TempLeanFile::create_with(
            || candidates.next().expect("retried a write failure"),
            |mut file| {
                file.write_all(b"partial")?;
                Err(ErrorKind::WriteZero.into())
            },
        );
        assert!(matches!(result, Err(err) if err.kind() == ErrorKind::WriteZero));
        assert_eq!(fs::read_to_string(&existing.path).unwrap(), "original");
        assert!(!path.try_exists().unwrap());
    }
}

#[cfg(test)]
mod capture_tests {
    use super::*;

    #[cfg(unix)]
    fn check(script: &str, forbid_sorry: bool) -> VerifierSignal {
        let mut cfg = LeanVerifierConfig::new(ValidatedName::new("lean").unwrap());
        cfg.command = "/bin/sh".into();
        cfg.args = vec!["-c".into(), script.into()];
        cfg.forbid_sorry = forbid_sorry;
        verify_lean_blocking(&cfg, "theorem t : True := trivial")
    }

    #[cfg(unix)]
    #[test]
    fn lean_warnings_on_either_pipe_refute_a_successful_exit() {
        for script in [
            "printf '%s' 'warning: declaration uses `sorry`'",
            "printf '%s' \"warning: declaration uses 'sorry'\" >&2",
        ] {
            let result = check(script, true);
            assert!(!result.passed);
            assert_eq!(result.score_bps(), -2_500);
        }
    }

    #[cfg(unix)]
    #[test]
    fn strict_lean_requires_the_whole_diagnostic_stream() {
        let full = format!("printf '%{MAX_VERIFIER_OUTPUT_BYTES}s' ''");
        assert!(check(&full, true).passed);
        let late = format!("{full}; printf '%s' 'declaration uses `sorry`'");
        let stderr = format!("({late}) >&2");
        for script in [late, stderr] {
            let result = check(&script, true);
            assert!(!result.passed);
            assert_eq!(result.score_bps(), -10_000);
            assert!(result.detail.contains("capture limit"));
            assert!(check(&script, false).passed);
        }
    }

    #[test]
    fn interrupted_reads_retry_and_drain_errors_propagate() {
        struct Fault(Option<std::io::ErrorKind>);
        impl Read for Fault {
            fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
                self.0.take().map_or(Ok(0), |kind| Err(kind.into()))
            }
        }
        let interrupted = Fault(Some(std::io::ErrorKind::Interrupted));
        let pipe = read_pipe_bounded(Some(interrupted.chain("ok".as_bytes()))).unwrap();
        assert_eq!(pipe.text, "ok");
        assert!(!pipe.truncated);
        let full = std::io::repeat(0).take(MAX_VERIFIER_OUTPUT_BYTES as u64);
        let failed = Fault(Some(std::io::ErrorKind::BrokenPipe));
        let result = read_pipe_bounded(Some(full.chain(failed)));
        assert!(matches!(result, Err(err) if err.kind() == std::io::ErrorKind::BrokenPipe));
    }
}
