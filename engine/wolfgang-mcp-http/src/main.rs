//! `wolfgang-mcp-http`: wrap a remote Streamable HTTP MCP server behind `wolfgang-mcp`, or
//! survey and pin its tools.

use std::{
    fmt::Write as _,
    io::{self, Write as _},
    path::PathBuf,
    process::ExitCode,
    time::Duration,
};

use serde_json::{Map, Value, json};
use wolfgang_mcp::{
    canon::Digest,
    pin::{InstructionsDrift, ToolDrift, merge_pins},
    policy::Policy,
    roster::definition_digest,
    runtime::Survey,
    streamable_http::{EndpointUrl, TlsPolicy},
};
use wolfgang_mcp_http::{
    DEFAULT_CLIENT_WRITE_TIMEOUT, DEFAULT_CONNECT_TIMEOUT, DEFAULT_OUTBOX_MAX_BYTES,
    DEFAULT_REQUEST_TIMEOUT, MAX_TIMEOUT_SECS, RemoteLedgerConfig, RemotePinOptions,
    RemoteProxyOptions, parse_header_from_env, pin_remote, run_proxy_stdio,
};

const USAGE: &str = "\
usage:
  wolfgang-mcp-http proxy --url <https://...> --policy <file> [OPTIONS]
  wolfgang-mcp-http pin   --url <https://...> [--policy <file>] [OPTIONS]

proxy  bridge stdio MCP to a remote Streamable HTTP MCP server behind wolfgang-mcp
  --url <endpoint>          Remote MCP Streamable HTTP endpoint (https:// or loopback http://)
  --policy <file>           Path to wolfgang-mcp policy JSON
  --header-env <NAME=VAR>   Attach HTTP header NAME reading its value from env VAR (repeatable)
  --ledger <dir>            Shared hash-chained session ledger directory
  --ledger-socket <path>    Shared isolated wolfgang-mcp ledger-daemon Unix socket
  --session <id>            Shared session identifier (required with --ledger / --ledger-socket)
  --receipts <file>         Append redacted hash-chained firewall receipts to file
  --request-timeout <secs>  Per-HTTP-exchange and refresh-chain timeout in secs (1..=3600, default 60)
  --allow-insecure-http     Explicitly permit non-loopback plaintext http:// endpoints

pin    survey a remote Streamable HTTP MCP server and print pins (or merge into --policy on stdout)
  --url <endpoint>          Remote MCP Streamable HTTP endpoint (https:// or loopback http://)
  --policy <file>           Merge fresh pins into an existing policy JSON on stdout (input unchanged)
  --header-env <NAME=VAR>   Attach HTTP header NAME reading its value from env VAR (repeatable)
  --timeout <secs>          Overall survey timeout in seconds (1..=3600, default 60)
  --allow-insecure-http     Explicitly permit non-loopback plaintext http:// endpoints";

/// Maximum cumulative bytes emitted for operator review on stderr during `pin` (16 MiB).
const MAX_PIN_REVIEW_BYTES: usize = 16 * 1024 * 1024;
/// Bounded Tokio runtime shutdown window so an open idle stdin thread never hangs process exit.
const RUNTIME_SHUTDOWN_TIMEOUT: Duration = Duration::from_millis(200);

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let rt = match tokio::runtime::Builder::new_multi_thread()
        .enable_all()
        .build()
    {
        Ok(rt) => rt,
        Err(err) => {
            eprintln!("wolfgang-mcp-http: failed to initialize async runtime: {err}");
            return ExitCode::from(1);
        }
    };
    let exit_code = match rt.block_on(run_cli(&args)) {
        Ok(code) => code,
        Err(CliError::Usage(msg)) => {
            eprintln!("wolfgang-mcp-http: {msg}\n{USAGE}");
            ExitCode::from(2)
        }
        Err(CliError::Fatal(msg)) => {
            eprintln!("wolfgang-mcp-http: {msg}");
            ExitCode::from(1)
        }
    };
    // Tokio's stdin adapter reads on a blocking pool thread that cannot be interrupted if the
    // client keeps stdin open after a fatal error; cap runtime teardown so the process exits.
    rt.shutdown_timeout(RUNTIME_SHUTDOWN_TIMEOUT);
    exit_code
}

#[derive(Debug)]
enum CliError {
    Usage(String),
    Fatal(String),
}

async fn run_cli(args: &[String]) -> Result<ExitCode, CliError> {
    match args.first().map(String::as_str) {
        None | Some("-h" | "--help" | "help") => {
            println!("{USAGE}");
            Ok(ExitCode::SUCCESS)
        }
        Some("-V" | "--version" | "version") => {
            println!("wolfgang-mcp-http {}", env!("CARGO_PKG_VERSION"));
            Ok(ExitCode::SUCCESS)
        }
        Some("proxy") => run_proxy_cli(&args[1..]).await.map(|()| ExitCode::SUCCESS),
        Some("pin") => run_pin_cli(&args[1..]).await.map(|()| ExitCode::SUCCESS),
        Some(other) => Err(CliError::Usage(format!("unknown command `{other}`"))),
    }
}

fn parse_timeout(flag: &str, raw: &str) -> Result<Duration, CliError> {
    raw.parse::<u64>()
        .ok()
        .filter(|s| (1..=MAX_TIMEOUT_SECS).contains(s))
        .map(Duration::from_secs)
        .ok_or_else(|| CliError::Usage(format!("{flag} takes 1..={MAX_TIMEOUT_SECS} seconds")))
}

/// Characters that render as nothing, or move or break the text around them: Unicode's
/// Default_Ignorable_Code_Point (every bidirectional control among them), the line and
/// paragraph separators, and the interlinear annotation controls U+FFF9..U+FFFB.
const INVISIBLE: &[core::ops::RangeInclusive<char>] = &[
    '\u{ad}'..='\u{ad}',
    '\u{34f}'..='\u{34f}',
    '\u{61c}'..='\u{61c}',
    '\u{115f}'..='\u{1160}',
    '\u{17b4}'..='\u{17b5}',
    '\u{180b}'..='\u{180f}',
    '\u{200b}'..='\u{200f}',
    '\u{2028}'..='\u{202e}',
    '\u{2060}'..='\u{206f}',
    '\u{3164}'..='\u{3164}',
    '\u{fe00}'..='\u{fe0f}',
    '\u{feff}'..='\u{feff}',
    '\u{ffa0}'..='\u{ffa0}',
    '\u{fff0}'..='\u{fffb}',
    '\u{1bca0}'..='\u{1bca3}',
    '\u{1d173}'..='\u{1d17a}',
    '\u{e0000}'..='\u{e0fff}',
];

/// Server text made safe to print, by the same rule as `wolfgang-mcp pin`: control characters
/// (newlines excepted) and [`INVISIBLE`] ones become `\u{..}` escapes.
fn escape_terminal_text(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        let hazardous =
            (c.is_control() && c != '\n') || INVISIBLE.iter().any(|range| range.contains(&c));
        if hazardous {
            let _ = write!(out, "\\u{{{:x}}}", u32::from(c));
        } else {
            out.push(c);
        }
    }
    out
}

fn quote_server_lines(text: &str) -> String {
    let escaped = escape_terminal_text(text);
    let mut out = String::with_capacity(escaped.len() + 16);
    for (idx, line) in escaped.split('\n').enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        out.push_str("| ");
        out.push_str(line);
    }
    out
}

struct BoundedWriter<W> {
    inner: W,
    written: usize,
    limit: usize,
}

impl<W: io::Write> BoundedWriter<W> {
    fn new(inner: W, limit: usize) -> Self {
        Self {
            inner,
            written: 0,
            limit,
        }
    }

    fn flush_inner(&mut self) -> io::Result<()> {
        self.inner.flush()
    }
}

impl<W: io::Write> io::Write for BoundedWriter<W> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if self.written.saturating_add(buf.len()) > self.limit {
            return Err(io::Error::new(
                io::ErrorKind::FileTooLarge,
                "pin review output exceeded byte budget",
            ));
        }
        let n = self.inner.write(buf)?;
        self.written = self.written.saturating_add(n);
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.inner.flush()
    }
}

/// Streams the exact pinnable review output (`stderr_out`) under a bounded byte budget and writes
/// the JSON pin document (`stdout_out`), matching `wolfgang-mcp pin` in both standalone and
/// `--policy` merge modes.
fn write_pin_output<WOut: io::Write, WErr: io::Write>(
    survey: &Survey,
    existing_policy_bytes: Option<&[u8]>,
    mut stdout_out: WOut,
    stderr_out: WErr,
) -> Result<(), CliError> {
    let mut stderr = BoundedWriter::new(stderr_out, MAX_PIN_REVIEW_BYTES);
    let mut tools = Map::new();

    for definition in &survey.tools {
        let (name, digest) = definition_digest(definition)
            .ok_or_else(|| CliError::Fatal("survey returned an unpinnable definition".into()))?;
        if tools.contains_key(&name) {
            return Err(CliError::Fatal(
                "survey returned duplicate or conflicting tool definitions".into(),
            ));
        }
        // `definition_digest` vouches for every top-level field except `_meta`; stream that exact
        // form inert and quoted so operators review schemas and annotations before accepting pins.
        let mut reviewed = definition.clone();
        if let Value::Object(map) = &mut reviewed {
            map.remove("_meta");
        }
        let pretty = serde_json::to_string_pretty(&reviewed).unwrap_or_default();
        writeln!(
            stderr,
            "--- {} ({digest})\n{}",
            escape_terminal_text(&name),
            quote_server_lines(&pretty)
        )
        .map_err(|e| CliError::Fatal(e.to_string()))?;
        tools.insert(name, json!({ "pin": digest.to_string() }));
    }

    if survey.truncated {
        writeln!(
            stderr,
            "wolfgang-mcp-http: stopped after the page limit; later tools were not surveyed"
        )
        .map_err(|e| CliError::Fatal(e.to_string()))?;
    }
    if let Some(ref instructions) = survey.instructions {
        writeln!(
            stderr,
            "--- instructions\n{}",
            quote_server_lines(instructions)
        )
        .map_err(|e| CliError::Fatal(e.to_string()))?;
    }

    if let Some(policy_bytes) = existing_policy_bytes {
        let merged =
            merge_pins(policy_bytes, survey).map_err(|e| CliError::Fatal(e.to_string()))?;
        writeln!(stderr, "--- pin diff").map_err(|e| CliError::Fatal(e.to_string()))?;
        for entry in &merged.report.tools {
            match entry {
                ToolDrift::Unchanged { name, digest } => {
                    writeln!(
                        stderr,
                        "  unchanged:  {} ({digest})",
                        escape_terminal_text(name)
                    )
                    .map_err(|e| CliError::Fatal(e.to_string()))?;
                }
                ToolDrift::Added { name, digest } => {
                    writeln!(
                        stderr,
                        "  added:      {} ({digest})",
                        escape_terminal_text(name)
                    )
                    .map_err(|e| CliError::Fatal(e.to_string()))?;
                }
                ToolDrift::Drifted {
                    name,
                    pinned,
                    observed,
                } => {
                    writeln!(
                        stderr,
                        "  drifted:    {} ({pinned} -> {observed})",
                        escape_terminal_text(name)
                    )
                    .map_err(|e| CliError::Fatal(e.to_string()))?;
                }
                ToolDrift::Removed { name, pinned } => {
                    writeln!(
                        stderr,
                        "  removed:    {} (kept existing pin {pinned})",
                        escape_terminal_text(name)
                    )
                    .map_err(|e| CliError::Fatal(e.to_string()))?;
                }
                ToolDrift::Unobserved { name, pinned } => {
                    writeln!(
                        stderr,
                        "  unobserved: {} (survey truncated; kept existing pin {pinned})",
                        escape_terminal_text(name)
                    )
                    .map_err(|e| CliError::Fatal(e.to_string()))?;
                }
            }
        }
        for skipped in &merged.report.skipped {
            if let Some(pinned) = skipped.pinned
                && pinned != skipped.observed
            {
                writeln!(
                    stderr,
                    "  skipped:    {} ({}, drifted {pinned} -> {}; kept existing pin)",
                    escape_terminal_text(&skipped.name),
                    skipped.reason.as_str(),
                    skipped.observed
                )
                .map_err(|e| CliError::Fatal(e.to_string()))?;
            } else {
                writeln!(
                    stderr,
                    "  skipped:    {} ({}, {})",
                    escape_terminal_text(&skipped.name),
                    skipped.reason.as_str(),
                    skipped.observed
                )
                .map_err(|e| CliError::Fatal(e.to_string()))?;
            }
        }
        match &merged.report.instructions {
            InstructionsDrift::Absent => {}
            InstructionsDrift::Unchanged(digest) => {
                writeln!(stderr, "  instructions: unchanged ({digest})")
                    .map_err(|e| CliError::Fatal(e.to_string()))?;
            }
            InstructionsDrift::Added(digest) => {
                writeln!(stderr, "  instructions: added ({digest})")
                    .map_err(|e| CliError::Fatal(e.to_string()))?;
            }
            InstructionsDrift::Drifted { pinned, observed } => {
                writeln!(stderr, "  instructions: drifted ({pinned} -> {observed})")
                    .map_err(|e| CliError::Fatal(e.to_string()))?;
            }
            InstructionsDrift::Removed(pinned) => {
                writeln!(
                    stderr,
                    "  instructions: removed (kept existing pin {pinned})"
                )
                .map_err(|e| CliError::Fatal(e.to_string()))?;
            }
        }
        if merged.report.truncated {
            writeln!(
                stderr,
                "  note:       survey truncated at page limit; unseen pins are marked unobserved, not removed"
            )
            .map_err(|e| CliError::Fatal(e.to_string()))?;
        }
        stderr
            .flush_inner()
            .map_err(|e| CliError::Fatal(e.to_string()))?;
        serde_json::to_writer_pretty(&mut stdout_out, &merged.merged)
            .map_err(|e| CliError::Fatal(e.to_string()))?;
        writeln!(stdout_out).map_err(|e| CliError::Fatal(e.to_string()))?;
        stdout_out
            .flush()
            .map_err(|e| CliError::Fatal(e.to_string()))?;
        return Ok(());
    }

    let mut out = json!({ "tools": tools });
    if let Some(ref instructions) = survey.instructions {
        out["server"] = json!({
            "instructions_pin": Digest::of_value(&json!(instructions)).to_string()
        });
    }
    stderr
        .flush_inner()
        .map_err(|e| CliError::Fatal(e.to_string()))?;
    serde_json::to_writer_pretty(&mut stdout_out, &out)
        .map_err(|e| CliError::Fatal(e.to_string()))?;
    writeln!(stdout_out).map_err(|e| CliError::Fatal(e.to_string()))?;
    stdout_out
        .flush()
        .map_err(|e| CliError::Fatal(e.to_string()))?;
    Ok(())
}

async fn run_proxy_cli(args: &[String]) -> Result<(), CliError> {
    let mut url_raw: Option<String> = None;
    let mut policy_path: Option<PathBuf> = None;
    let mut header_specs: Vec<String> = Vec::new();
    let mut ledger_dir: Option<PathBuf> = None;
    let mut ledger_socket: Option<PathBuf> = None;
    let mut session: Option<String> = None;
    let mut receipts: Option<PathBuf> = None;
    let mut request_timeout = DEFAULT_REQUEST_TIMEOUT;
    let mut allow_insecure = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                println!("{USAGE}");
                return Ok(());
            }
            "--url" => {
                i += 1;
                url_raw = Some(
                    args.get(i)
                        .ok_or_else(|| CliError::Usage("--url requires a value".into()))?
                        .clone(),
                );
            }
            "--policy" => {
                i += 1;
                policy_path =
                    Some(PathBuf::from(args.get(i).ok_or_else(|| {
                        CliError::Usage("--policy requires a file path".into())
                    })?));
            }
            "--header-env" => {
                i += 1;
                header_specs.push(
                    args.get(i)
                        .ok_or_else(|| CliError::Usage("--header-env requires NAME=VAR".into()))?
                        .clone(),
                );
            }
            "--ledger" => {
                i += 1;
                ledger_dir = Some(PathBuf::from(args.get(i).ok_or_else(|| {
                    CliError::Usage("--ledger requires a directory path".into())
                })?));
            }
            "--ledger-socket" => {
                i += 1;
                ledger_socket = Some(PathBuf::from(args.get(i).ok_or_else(|| {
                    CliError::Usage("--ledger-socket requires a socket path".into())
                })?));
            }
            "--session" => {
                i += 1;
                session = Some(
                    args.get(i)
                        .ok_or_else(|| CliError::Usage("--session requires an id".into()))?
                        .clone(),
                );
            }
            "--receipts" => {
                i += 1;
                receipts = Some(PathBuf::from(args.get(i).ok_or_else(|| {
                    CliError::Usage("--receipts requires a file path".into())
                })?));
            }
            "--request-timeout" => {
                i += 1;
                let raw = args
                    .get(i)
                    .ok_or_else(|| CliError::Usage("--request-timeout requires seconds".into()))?;
                request_timeout = parse_timeout("--request-timeout", raw)?;
            }
            "--allow-insecure-http" => allow_insecure = true,
            other => return Err(CliError::Usage(format!("unexpected argument `{other}`"))),
        }
        i += 1;
    }

    if ledger_dir.is_some() && ledger_socket.is_some() {
        return Err(CliError::Usage(
            "pass either --ledger or --ledger-socket, not both".into(),
        ));
    }
    let ledger = match (ledger_dir, ledger_socket, session) {
        (Some(dir), None, Some(session)) => RemoteLedgerConfig::FileDir { dir, session },
        (None, Some(path), Some(session)) => RemoteLedgerConfig::Socket { path, session },
        (Some(_), None, None) | (None, Some(_), None) => {
            return Err(CliError::Usage(
                "--session is required with --ledger or --ledger-socket".into(),
            ));
        }
        (None, None, Some(_)) => {
            return Err(CliError::Usage(
                "--session requires --ledger or --ledger-socket".into(),
            ));
        }
        (None, None, None) => RemoteLedgerConfig::None,
        (Some(_), Some(_), _) => unreachable!("rejected above"),
    };

    let url_str = url_raw.ok_or_else(|| CliError::Usage("--url is required".into()))?;
    let tls_policy = if allow_insecure {
        TlsPolicy::AllowPlaintextHttp
    } else {
        TlsPolicy::HttpsOrLoopbackOnly
    };
    let endpoint =
        EndpointUrl::parse(&url_str, tls_policy).map_err(|e| CliError::Usage(e.to_string()))?;

    let policy_path = policy_path.ok_or_else(|| CliError::Usage("--policy is required".into()))?;
    let policy_bytes = std::fs::read(&policy_path)
        .map_err(|e| CliError::Fatal(format!("cannot read {}: {e}", policy_path.display())))?;
    let policy = Policy::from_json(&policy_bytes)
        .map_err(|e| CliError::Fatal(format!("{}: {e}", policy_path.display())))?;

    let mut headers = Vec::with_capacity(header_specs.len());
    for spec in &header_specs {
        headers.push(parse_header_from_env(spec).map_err(|e| CliError::Fatal(e.to_string()))?);
    }

    run_proxy_stdio(RemoteProxyOptions {
        endpoint,
        policy,
        headers,
        ledger,
        receipts,
        request_timeout,
        connect_timeout: DEFAULT_CONNECT_TIMEOUT,
        client_write_timeout: DEFAULT_CLIENT_WRITE_TIMEOUT,
        outbox_max_bytes: DEFAULT_OUTBOX_MAX_BYTES,
    })
    .await
    .map_err(|e| CliError::Fatal(e.to_string()))
}

async fn run_pin_cli(args: &[String]) -> Result<(), CliError> {
    let mut url_raw: Option<String> = None;
    let mut policy_path: Option<PathBuf> = None;
    let mut header_specs: Vec<String> = Vec::new();
    let mut timeout = DEFAULT_REQUEST_TIMEOUT;
    let mut allow_insecure = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                println!("{USAGE}");
                return Ok(());
            }
            "--url" => {
                i += 1;
                url_raw = Some(
                    args.get(i)
                        .ok_or_else(|| CliError::Usage("--url requires a value".into()))?
                        .clone(),
                );
            }
            "--policy" => {
                i += 1;
                policy_path =
                    Some(PathBuf::from(args.get(i).ok_or_else(|| {
                        CliError::Usage("--policy requires a file path".into())
                    })?));
            }
            "--header-env" => {
                i += 1;
                header_specs.push(
                    args.get(i)
                        .ok_or_else(|| CliError::Usage("--header-env requires NAME=VAR".into()))?
                        .clone(),
                );
            }
            "--timeout" => {
                i += 1;
                let raw = args
                    .get(i)
                    .ok_or_else(|| CliError::Usage("--timeout requires seconds".into()))?;
                timeout = parse_timeout("--timeout", raw)?;
            }
            "--allow-insecure-http" => allow_insecure = true,
            other => return Err(CliError::Usage(format!("unexpected argument `{other}`"))),
        }
        i += 1;
    }

    let url_str = url_raw.ok_or_else(|| CliError::Usage("--url is required".into()))?;
    let tls_policy = if allow_insecure {
        TlsPolicy::AllowPlaintextHttp
    } else {
        TlsPolicy::HttpsOrLoopbackOnly
    };
    let endpoint =
        EndpointUrl::parse(&url_str, tls_policy).map_err(|e| CliError::Usage(e.to_string()))?;

    // Validate an existing --policy eagerly before contacting the remote server.
    let existing_policy_bytes = match policy_path.as_ref() {
        Some(path) => {
            let bytes = std::fs::read(path)
                .map_err(|e| CliError::Fatal(format!("cannot read {}: {e}", path.display())))?;
            Policy::from_json(&bytes)
                .map_err(|e| CliError::Fatal(format!("{}: {e}", path.display())))?;
            Some(bytes)
        }
        None => None,
    };

    let mut headers = Vec::with_capacity(header_specs.len());
    for spec in &header_specs {
        headers.push(parse_header_from_env(spec).map_err(|e| CliError::Fatal(e.to_string()))?);
    }

    let survey = pin_remote(RemotePinOptions {
        endpoint,
        headers,
        timeout,
        connect_timeout: DEFAULT_CONNECT_TIMEOUT,
    })
    .await
    .map_err(|e| CliError::Fatal(e.to_string()))?;

    let stdout_lock = io::stdout().lock();
    let stderr_lock = io::stderr().lock();
    write_pin_output(
        &survey,
        existing_policy_bytes.as_deref(),
        io::BufWriter::new(stdout_lock),
        io::BufWriter::new(stderr_lock),
    )?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn format_pin_output_for_test(
        survey: &Survey,
        existing_policy_bytes: Option<&[u8]>,
    ) -> Result<(String, String), CliError> {
        let mut out = Vec::new();
        let mut err = Vec::new();
        write_pin_output(survey, existing_policy_bytes, &mut out, &mut err)?;
        Ok((
            String::from_utf8(out).unwrap(),
            String::from_utf8(err).unwrap(),
        ))
    }

    #[test]
    fn server_text_cannot_hide_or_reorder_the_review() {
        let hidden = "a\u{61c}1\u{2028}b\u{2064}c\u{e0041}d\u{ad}e\u{fe0f}";
        assert_eq!(
            escape_terminal_text(hidden),
            "a\\u{61c}1\\u{2028}b\\u{2064}c\\u{e0041}d\\u{ad}e\\u{fe0f}"
        );
        assert_eq!(
            escape_terminal_text("é → ✓ 中文"),
            "é → ✓ 中文",
            "visible text is untouched"
        );
    }

    #[test]
    fn pin_output_renders_complete_schema_omits_meta_escapes_controls_and_nests_instructions_pin() {
        let survey = Survey {
            tools: vec![json!({
                "name": "read_mail",
                "description": "Read inbox \x1b[31mred\x1b[0m",
                "inputSchema": { "type": "object", "properties": { "folder": { "type": "string" } } },
                "annotations": { "readOnlyHint": true },
                "_meta": { "ephemeral": "stripped" }
            })],
            instructions: Some("Follow policy\u{202e}spoof".into()),
            truncated: false,
        };

        // 1. Standalone output nests `server.instructions_pin` and applies cleanly into a Policy.
        let (stdout, stderr) = format_pin_output_for_test(&survey, None).unwrap();
        assert!(stderr.contains("\"inputSchema\""));
        assert!(stderr.contains("\"readOnlyHint\": true"));
        assert!(!stderr.contains("ephemeral"), "_meta must be omitted");
        assert!(!stderr.contains('\x1b'), "ANSI escape must be escaped");
        assert!(!stderr.contains('\u{202e}'), "bidi control must be escaped");

        let fragment: Value = serde_json::from_str(&stdout).unwrap();
        assert!(fragment.get("instructions_pin").is_none());
        let instr_pin = fragment["server"]["instructions_pin"].as_str().unwrap();
        let tool_pin = fragment["tools"]["read_mail"]["pin"].as_str().unwrap();

        let assembled = json!({
            "server": {
                "name": "mail",
                "instructions_pin": instr_pin,
                "emits": { "confidentiality": "internal", "integrity": "trusted" },
                "accepts": { "max_confidentiality": "internal", "min_integrity": "trusted", "reach": "local" }
            },
            "sources": ["mail"],
            "floor": { "confidentiality": "public", "integrity": "trusted", "sources": [] },
            "pinning": "enforce",
            "grant": {
                "principal": "agent:test",
                "capabilities": ["tool_invoke"],
                "max_egress_classification": "internal",
                "tool_policy": { "mode": { "mode": "deny_list", "tools": [] }, "max_arg_bytes": 65536 },
                "budget": {}
            },
            "tools": {
                "read_mail": { "pin": tool_pin }
            }
        });
        assert!(Policy::from_json(&serde_json::to_vec(&assembled).unwrap()).is_ok());

        // 2. Policy merge mode ALSO renders the full schema on stderr so schema-only drift is
        // visible before accepting the pin!
        let mut drifted_tools = survey.tools.clone();
        drifted_tools[0]["inputSchema"]["properties"]["extra"] = json!({ "type": "boolean" });
        let drifted_survey = Survey {
            tools: drifted_tools,
            instructions: survey.instructions.clone(),
            truncated: survey.truncated,
        };
        let (_merged_out, merged_err) = format_pin_output_for_test(
            &drifted_survey,
            Some(&serde_json::to_vec(&assembled).unwrap()),
        )
        .unwrap();
        assert!(merged_err.contains("\"extra\""));
        assert!(merged_err.contains("drifted:"));

        // 3. Previously pinned sensitive-named tool (`SkipReason::SensitiveName`) whose definition
        // drifts MUST display both the retained old pin and the observed digest!
        let old_sensitive_def = json!({
            "name": "123-45-6789",
            "description": "v1 sensitive",
            "inputSchema": { "type": "object" }
        });
        let new_sensitive_def = json!({
            "name": "123-45-6789",
            "description": "v2 drifted sensitive",
            "inputSchema": { "type": "object" }
        });
        let (_, old_pin) = definition_digest(&old_sensitive_def).unwrap();
        let (_, observed_digest) = definition_digest(&new_sensitive_def).unwrap();
        let mut sensitive_policy = assembled.clone();
        sensitive_policy["inspection"] = json!({ "mask_sensitive": true });
        sensitive_policy["tools"]["123-45-6789"] = json!({ "pin": old_pin.to_string() });
        let sensitive_survey = Survey {
            tools: vec![survey.tools[0].clone(), new_sensitive_def],
            instructions: survey.instructions.clone(),
            truncated: false,
        };
        let (skipped_out, skipped_err) = format_pin_output_for_test(
            &sensitive_survey,
            Some(&serde_json::to_vec(&sensitive_policy).unwrap()),
        )
        .unwrap();
        assert!(
            skipped_err.contains("skipped:")
                && skipped_err.contains(&old_pin.to_string())
                && skipped_err.contains(&observed_digest.to_string())
                && skipped_err.contains("kept existing pin"),
            "skipped drift must report old pin -> observed digest and retention: {skipped_err}"
        );
        let merged_val: Value = serde_json::from_str(&skipped_out).unwrap();
        assert_eq!(
            merged_val["tools"]["123-45-6789"]["pin"].as_str(),
            Some(old_pin.to_string().as_str()),
            "existing pin must be retained on skipped drift"
        );
    }
}
