//! `wolfgang-mcp`: run an MCP server behind the spoor firewall, pin its tools, or check a policy.

use std::{ffi::OsString, fmt::Write as _, path::PathBuf, process::ExitCode, time::Duration};

use serde_json::{Map, Value, json};
use wolfgang_mcp::{
    canon::Digest,
    pin::{InstructionsDrift, PinReport, ToolDrift, merge_pins},
    policy::Policy,
    receipt::label_json,
    roster::definition_digest,
    runtime::{self, Options},
};

const USAGE: &str = "\
usage:
  wolfgang-mcp run --policy <file> [--ledger <dir> | --ledger-socket <path>] [--session <id>]
                   [--receipts <file>] [--stall-timeout <secs>] -- <server> [args...]
  wolfgang-mcp ledger-daemon --socket <path> [--ledger <dir>]
  wolfgang-mcp pin [--policy <file>] [--timeout <secs>] -- <server> [args...]
  wolfgang-mcp check --policy <file>

run            relay MCP over stdio between this process's client and <server>, enforcing the
               policy; a peer that accepts nothing for --stall-timeout (default 30) ends the
               session
ledger-daemon  serve an isolated raise-only session ledger over a private (0600) Unix socket,
               optionally backed by hash-chained files under --ledger <dir>
pin            start <server> directly, list its tools within --timeout (default 60), and print
               pins (or merge them into --policy <file> on stdout while showing drift on stderr)
check          validate a policy and print what it compiles to";

/// Longest timeout a flag accepts, in seconds.
const MAX_TIMEOUT_SECS: u64 = 24 * 60 * 60;

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1);
    let Some(command) = args.next() else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    let rest: Vec<OsString> = args.collect();
    // Only right after the command: past `--` the flags belong to the server.
    let wants_help = rest
        .first()
        .is_some_and(|arg| arg == "-h" || arg == "--help");
    let result = match command.to_str() {
        Some("run" | "ledger-daemon" | "pin" | "check") if wants_help => {
            println!("{USAGE}");
            return ExitCode::SUCCESS;
        }
        Some("run") => run(rest),
        Some("ledger-daemon") => ledger_daemon(rest),
        Some("pin") => pin(rest),
        Some("check") => check(rest),
        Some("-h" | "--help" | "help") => {
            println!("{USAGE}");
            return ExitCode::SUCCESS;
        }
        Some("-V" | "--version" | "version") => {
            println!("wolfgang-mcp {}", env!("CARGO_PKG_VERSION"));
            return ExitCode::SUCCESS;
        }
        _ => Err(Failure::Usage("unknown command".into())),
    };
    match result {
        Ok(code) => code,
        Err(Failure::Usage(message)) => {
            eprintln!("wolfgang-mcp: {message}\n{USAGE}");
            ExitCode::from(2)
        }
        Err(Failure::Fatal(message)) => {
            eprintln!("wolfgang-mcp: {message}");
            ExitCode::from(1)
        }
    }
}

enum Failure {
    Usage(String),
    Fatal(String),
}

#[derive(Default)]
struct Flags {
    policy: Option<PathBuf>,
    ledger: Option<PathBuf>,
    ledger_socket: Option<PathBuf>,
    socket: Option<PathBuf>,
    session: Option<String>,
    receipts: Option<PathBuf>,
    stall_timeout: Option<Duration>,
    timeout: Option<Duration>,
    command: Vec<OsString>,
}

fn parse(args: Vec<OsString>, allowed: &[&str]) -> Result<Flags, Failure> {
    let mut flags = Flags::default();
    let mut args = args.into_iter();
    while let Some(arg) = args.next() {
        let name = arg.to_str().unwrap_or_default().to_owned();
        if name == "--" {
            flags.command = args.collect();
            break;
        }
        if !allowed.contains(&name.as_str()) {
            return Err(Failure::Usage(format!("unexpected argument {arg:?}")));
        }
        let value = args
            .next()
            .ok_or_else(|| Failure::Usage(format!("{name} needs a value")))?;
        match name.as_str() {
            "--policy" => flags.policy = Some(value.into()),
            "--ledger" => flags.ledger = Some(value.into()),
            "--ledger-socket" => flags.ledger_socket = Some(value.into()),
            "--socket" => flags.socket = Some(value.into()),
            "--receipts" => flags.receipts = Some(value.into()),
            "--stall-timeout" => flags.stall_timeout = Some(seconds(&name, &value)?),
            "--timeout" => flags.timeout = Some(seconds(&name, &value)?),
            "--session" => {
                flags.session = Some(
                    value
                        .into_string()
                        .map_err(|_| Failure::Usage("--session must be UTF-8".into()))?,
                );
            }
            _ => unreachable!("allowed flags are matched above"),
        }
    }
    Ok(flags)
}

fn seconds(name: &str, value: &OsString) -> Result<Duration, Failure> {
    value
        .to_str()
        .and_then(|text| text.parse::<u64>().ok())
        .filter(|secs| (1..=MAX_TIMEOUT_SECS).contains(secs))
        .map(Duration::from_secs)
        .ok_or_else(|| Failure::Usage(format!("{name} takes 1..={MAX_TIMEOUT_SECS} seconds")))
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

/// Server text made safe to print: control characters (newlines excepted) and [`INVISIBLE`] ones
/// become `\u{..}` escapes, so it cannot drive the terminal or hide or reorder the review.
fn inert(text: &str) -> String {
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

/// Quotes server-authored text line-by-line with `| ` after escaping hazardous characters so
/// server stderr, descriptions, or instructions can never spoof `--- pin diff` headers or status
/// lines on the shared stderr review stream.
fn quote_server_lines(text: &str) -> String {
    let escaped = inert(text);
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

fn load(path: Option<&PathBuf>) -> Result<Policy, Failure> {
    let path = path.ok_or_else(|| Failure::Usage("--policy is required".into()))?;
    let bytes = std::fs::read(path)
        .map_err(|e| Failure::Fatal(format!("cannot read {}: {e}", path.display())))?;
    Policy::from_json(&bytes).map_err(|e| Failure::Fatal(format!("{}: {e}", path.display())))
}

fn run(args: Vec<OsString>) -> Result<ExitCode, Failure> {
    let flags = parse(
        args,
        &[
            "--policy",
            "--ledger",
            "--ledger-socket",
            "--session",
            "--receipts",
            "--stall-timeout",
        ],
    )?;
    if flags.ledger.is_some() && flags.ledger_socket.is_some() {
        return Err(Failure::Usage(
            "pass either --ledger or --ledger-socket, not both".into(),
        ));
    }
    let policy = load(flags.policy.as_ref())?;
    if flags.command.is_empty() {
        return Err(Failure::Usage("no server command given after --".into()));
    }
    let status = runtime::run(Options {
        policy,
        ledger_dir: flags.ledger,
        ledger_socket: flags.ledger_socket,
        session: flags.session,
        receipts: flags.receipts,
        stall_timeout: flags
            .stall_timeout
            .unwrap_or(runtime::DEFAULT_STALL_TIMEOUT),
        command: flags.command,
    })
    .map_err(|e| Failure::Fatal(e.to_string()))?;
    Ok(status
        .code()
        .and_then(|code| u8::try_from(code).ok())
        .map_or(ExitCode::FAILURE, ExitCode::from))
}

fn ledger_daemon(args: Vec<OsString>) -> Result<ExitCode, Failure> {
    let flags = parse(args, &["--socket", "--ledger"])?;
    if !flags.command.is_empty() {
        return Err(Failure::Usage(
            "ledger-daemon does not accept a server command".into(),
        ));
    }
    let socket = flags
        .socket
        .ok_or_else(|| Failure::Usage("--socket is required".into()))?;
    #[cfg(unix)]
    {
        let daemon = wolfgang_mcp::daemon::LedgerDaemon::bind(&socket, flags.ledger)
            .map_err(|e| Failure::Fatal(format!("cannot bind {}: {e}", socket.display())))?;
        eprintln!(
            "wolfgang-mcp: ledger-daemon listening on {}",
            socket.display()
        );
        daemon
            .run()
            .map_err(|e| Failure::Fatal(format!("ledger-daemon failed: {e}")))?;
        Ok(ExitCode::SUCCESS)
    }
    #[cfg(not(unix))]
    {
        let _ = (socket, flags.ledger);
        Err(Failure::Fatal(
            "ledger-daemon requires Unix domain sockets".into(),
        ))
    }
}

fn print_pin_report(report: &PinReport) {
    eprintln!("--- pin diff");
    for entry in &report.tools {
        match entry {
            ToolDrift::Unchanged { name, digest } => {
                eprintln!("  unchanged: {} ({digest})", inert(name));
            }
            ToolDrift::Added { name, digest } => {
                eprintln!("  added:     {} ({digest})", inert(name));
            }
            ToolDrift::Drifted {
                name,
                pinned,
                observed,
            } => {
                eprintln!("  drifted:   {} ({pinned} -> {observed})", inert(name));
            }
            ToolDrift::Removed { name, pinned } => {
                eprintln!("  removed:    {} (kept existing pin {pinned})", inert(name));
            }
            ToolDrift::Unobserved { name, pinned } => {
                eprintln!(
                    "  unobserved: {} (survey truncated; kept existing pin {pinned})",
                    inert(name)
                );
            }
        }
    }
    for skipped in &report.skipped {
        if let Some(pinned) = skipped.pinned
            && pinned != skipped.observed
        {
            eprintln!(
                "  skipped:    {} ({}, drifted {pinned} -> {}; kept existing pin)",
                inert(&skipped.name),
                skipped.reason.as_str(),
                skipped.observed
            );
        } else {
            eprintln!(
                "  skipped:    {} ({}, {})",
                inert(&skipped.name),
                skipped.reason.as_str(),
                skipped.observed
            );
        }
    }
    match report.instructions {
        InstructionsDrift::Absent => {}
        InstructionsDrift::Unchanged(digest) => {
            eprintln!("  instructions: unchanged ({digest})");
        }
        InstructionsDrift::Added(digest) => {
            eprintln!("  instructions: added ({digest})");
        }
        InstructionsDrift::Drifted { pinned, observed } => {
            eprintln!("  instructions: drifted ({pinned} -> {observed})");
        }
        InstructionsDrift::Removed(pinned) => {
            eprintln!("  instructions: removed (kept existing pin {pinned})");
        }
    }
    if report.truncated {
        eprintln!(
            "  note:       survey truncated at page limit; unseen pins are marked unobserved, not removed"
        );
    }
}

fn pin(args: Vec<OsString>) -> Result<ExitCode, Failure> {
    let flags = parse(args, &["--policy", "--timeout"])?;
    // Validate an existing --policy before spawning the server so bad input fails fast.
    let existing_policy_bytes = match flags.policy.as_ref() {
        Some(path) => {
            let bytes = std::fs::read(path)
                .map_err(|e| Failure::Fatal(format!("cannot read {}: {e}", path.display())))?;
            Policy::from_json(&bytes)
                .map_err(|e| Failure::Fatal(format!("{}: {e}", path.display())))?;
            Some(bytes)
        }
        None => None,
    };
    let report = runtime::survey(
        &flags.command,
        flags.timeout.unwrap_or(runtime::DEFAULT_SURVEY_TIMEOUT),
    );
    // Everything below the server wrote, so none of it reaches the terminal unescaped or unquoted.
    if !report.stderr.is_empty() {
        eprintln!(
            "--- server stderr\n{}",
            quote_server_lines(&String::from_utf8_lossy(&report.stderr))
        );
    }
    let survey = report.outcome.map_err(|e| Failure::Fatal(e.to_string()))?;
    let mut tools = Map::new();
    for definition in &survey.tools {
        // The survey admits only definitions that have a pinnable form.
        let (name, digest) = definition_digest(definition)
            .ok_or_else(|| Failure::Fatal("the survey returned an unpinnable definition".into()))?;
        // The pin vouches for everything but `_meta`; the operator reviews exactly that.
        let mut reviewed = definition.clone();
        if let Value::Object(map) = &mut reviewed {
            map.remove("_meta");
        }
        eprintln!(
            "--- {} ({digest})\n{}",
            inert(&name),
            quote_server_lines(&serde_json::to_string_pretty(&reviewed).unwrap_or_default())
        );
        tools.insert(name, json!({ "pin": digest.to_string() }));
    }
    if survey.truncated {
        eprintln!("wolfgang-mcp: stopped after the page limit; later tools were not surveyed");
    }
    if let Some(instructions) = &survey.instructions {
        eprintln!("--- instructions\n{}", quote_server_lines(instructions));
    }
    if let Some(policy_bytes) = existing_policy_bytes {
        let merged =
            merge_pins(&policy_bytes, &survey).map_err(|e| Failure::Fatal(e.to_string()))?;
        print_pin_report(&merged.report);
        println!(
            "{}",
            serde_json::to_string_pretty(&merged.merged).unwrap_or_default()
        );
        return Ok(ExitCode::SUCCESS);
    }
    let mut out = json!({ "tools": tools });
    if let Some(instructions) = &survey.instructions {
        out["server"] = json!({
            "instructions_pin": Digest::of_value(&json!(instructions)).to_string()
        });
    }
    println!("{}", serde_json::to_string_pretty(&out).unwrap_or_default());
    Ok(ExitCode::SUCCESS)
}

fn check(args: Vec<OsString>) -> Result<ExitCode, Failure> {
    let flags = parse(args, &["--policy"])?;
    let policy = load(flags.policy.as_ref())?;
    let registry = policy.sources();
    let server = policy.server_profile();
    let summary = json!({
        "server": policy.server().as_str(),
        "sources": (0..registry.len())
            .filter_map(|i| wolves::SourceId::new(u8::try_from(i).ok()?))
            .filter_map(|id| registry.name(id))
            .map(|name| name.as_str())
            .collect::<Vec<_>>(),
        "floor": label_json(policy.floor(), registry),
        "emits": label_json(server.emits, registry),
        "accepts_ceiling": label_json(server.accepts.ceiling(), registry),
        "pinning": format!("{:?}", policy.pinning()).to_lowercase(),
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&summary).unwrap_or_default()
    );
    Ok(ExitCode::SUCCESS)
}

#[cfg(test)]
mod tests {
    use super::inert;

    #[test]
    fn server_text_cannot_drive_the_terminal() {
        let hostile = "ok\n\u{1b}[2J\r\u{9b}31m\u{7f}\u{202e}evil\tend";
        let shown = inert(hostile);
        assert_eq!(
            shown,
            "ok\n\\u{1b}[2J\\u{d}\\u{9b}31m\\u{7f}\\u{202e}evil\\u{9}end"
        );
        assert!(!shown.chars().any(|c| c.is_control() && c != '\n'));
    }

    #[test]
    fn server_text_cannot_hide_or_reorder_the_review() {
        let hidden = "a\u{61c}1\u{2028}b\u{2064}c\u{e0041}d\u{ad}e\u{fe0f}";
        assert_eq!(
            inert(hidden),
            "a\\u{61c}1\\u{2028}b\\u{2064}c\\u{e0041}d\\u{ad}e\\u{fe0f}"
        );
        assert_eq!(
            inert("é → ✓ 中文"),
            "é → ✓ 中文",
            "visible text is untouched"
        );
    }
}
