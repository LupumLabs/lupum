//! End to end: the `wolfgang-mcp` binary relaying stdio to scripted servers.
//!
//! The firewall mints upstream ids 1, 2, 3, ... in order, so a fake server can answer from a
//! fixed script. Where ordering across processes matters, a server signals and waits through
//! files, so the interleaving is forced rather than timed.

#![cfg(unix)]

use std::{
    io::{BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::{Child, ChildStdin, Command, ExitStatus, Stdio},
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
        mpsc::{self, Receiver},
    },
    thread,
    time::{Duration, Instant},
};

use serde_json::{Value, json};

const BIN: &str = env!("CARGO_BIN_EXE_wolfgang-mcp");

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("wolfgang-e2e-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn policy(server: &str, emits: &str, tools: Value) -> Value {
    json!({
        "server": {
            "name": server,
            "emits": {"confidentiality": emits, "integrity": "trusted"},
            "accepts": {"max_confidentiality": "internal", "min_integrity": "untrusted", "reach": "local"}
        },
        "sources": ["mail", "web"],
        "floor": {"confidentiality": "public", "integrity": "trusted", "sources": []},
        "pinning": "observe",
        "grant": {
            "principal": "agent:e2e",
            "capabilities": ["tool_invoke", "data_egress"],
            "max_egress_classification": "internal",
            "tool_policy": {"mode": {"mode": "deny_list", "tools": []}, "max_arg_bytes": 65536},
            "budget": {}
        },
        "tools": tools
    })
}

fn mail_policy() -> Value {
    policy(
        "mail",
        "internal",
        json!({"read_inbox": {"emits": {"confidentiality": "confidential", "integrity": "trusted"}}}),
    )
}

/// The web server emits public data, and posting accepts public data from any integrity, so
/// only confidentiality learned elsewhere can stop a post.
fn web_policy() -> Value {
    policy(
        "web",
        "public",
        json!({
            "fetch": {"source": "web", "emits": {"confidentiality": "public", "integrity": "untrusted"}},
            "post_public": {
                "accepts": {"max_confidentiality": "public", "min_integrity": "untrusted", "reach": "external"}
            }
        }),
    )
}

fn definition(name: &str) -> Value {
    json!({"name": name, "description": "A tool.",
        "inputSchema": {"type": "object", "properties": {"text": {"type": "string"}}}})
}

/// One scripted answer: read `reads` lines, create `signal` if given, wait for `gate` if
/// given, then print `answer`.
struct Step {
    reads: usize,
    signal: Option<PathBuf>,
    gate: Option<PathBuf>,
    answer: Value,
}

fn script(steps: &[Step]) -> String {
    let mut out = String::new();
    for step in steps {
        for _ in 0..step.reads {
            out.push_str("read -r l; ");
        }
        if let Some(signal) = &step.signal {
            out.push_str(&format!(": > '{}'; ", signal.display()));
        }
        if let Some(gate) = &step.gate {
            out.push_str(&format!(
                "while [ ! -f '{}' ]; do sleep 0.02; done; ",
                gate.display()
            ));
        }
        out.push_str(&format!("printf '%s\\n' '{}'; ", step.answer));
    }
    out.push_str("while read -r l; do :; done");
    out
}

/// initialize, then (initialized + tools/list).
fn handshake_steps(tools: &[&str]) -> Vec<Step> {
    vec![
        Step {
            reads: 1,
            signal: None,
            gate: None,
            answer: json!({"jsonrpc": "2.0", "id": 1, "result": {
                "protocolVersion": "2025-06-18", "capabilities": {"tools": {}},
                "serverInfo": {"name": "fake", "version": "1"}}}),
        },
        Step {
            reads: 2,
            signal: None,
            gate: None,
            answer: json!({"jsonrpc": "2.0", "id": 2, "result": {
                "tools": tools.iter().map(|t| definition(t)).collect::<Vec<_>>()}}),
        },
    ]
}

/// One later call's answer: signal its receipt, wait for a gate, answer with text.
struct Reply<'a> {
    signal: Option<PathBuf>,
    gate: Option<PathBuf>,
    text: &'a str,
}

fn reply(text: &str) -> Reply<'_> {
    Reply {
        signal: None,
        gate: None,
        text,
    }
}

/// The handshake, then one answer per later call.
fn server(tools: &[&str], calls: Vec<Reply<'_>>) -> String {
    let mut steps = handshake_steps(tools);
    for (index, call) in calls.into_iter().enumerate() {
        steps.push(Step {
            reads: 1,
            signal: call.signal,
            gate: call.gate,
            answer: json!({"jsonrpc": "2.0", "id": 3 + index, "result": {
                "content": [{"type": "text", "text": call.text}]}}),
        });
    }
    script(&steps)
}

/// The handshake, then `rest` instead of reading on.
fn handshake_then(tools: &[&str], rest: &str) -> String {
    let steps = script(&handshake_steps(tools));
    format!(
        "{} {rest}",
        steps.trim_end_matches("while read -r l; do :; done")
    )
}

fn wait_for(path: &Path) {
    let deadline = Instant::now() + Duration::from_secs(20);
    while !path.exists() {
        assert!(
            Instant::now() < deadline,
            "{} never appeared",
            path.display()
        );
        thread::sleep(Duration::from_millis(10));
    }
}

/// Waits for `child` with a watchdog: a hang fails the test instead of the run.
fn exit_within(child: &mut Child, limit: Duration) -> ExitStatus {
    let deadline = Instant::now() + limit;
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            return status;
        }
        if Instant::now() >= deadline {
            let _ = child.kill();
            panic!("still running after {limit:?}");
        }
        thread::sleep(Duration::from_millis(20));
    }
}

struct Wrapper {
    child: Child,
    stdin: Option<ChildStdin>,
    lines: Receiver<Value>,
    /// Set to stop reading the wrapper's stdout while keeping it open.
    paused: Arc<AtomicBool>,
}

impl Wrapper {
    fn start(policy: &Value, dir: &Path, name: &str, session: &str, server: &str) -> Self {
        Self::start_with(policy, dir, name, session, server, &[])
    }

    fn start_with(
        policy: &Value,
        dir: &Path,
        name: &str,
        session: &str,
        server: &str,
        extra: &[&str],
    ) -> Self {
        let policy_path = dir.join(format!("{name}.json"));
        std::fs::write(&policy_path, serde_json::to_vec(policy).unwrap()).unwrap();
        let mut child = Command::new(BIN)
            .arg("run")
            .arg("--policy")
            .arg(&policy_path)
            .arg("--ledger")
            .arg(dir.join("ledger"))
            .arg("--session")
            .arg(session)
            .arg("--receipts")
            .arg(dir.join(format!("{name}.receipts.jsonl")))
            .args(extra)
            .arg("--")
            .arg("/bin/sh")
            .arg("-c")
            .arg(server)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .unwrap();
        let stdout = child.stdout.take().unwrap();
        let (sender, lines) = mpsc::channel();
        let paused = Arc::new(AtomicBool::new(false));
        let pause = Arc::clone(&paused);
        thread::spawn(move || {
            let mut stdout = BufReader::new(stdout);
            let mut line = String::new();
            while !pause.load(Ordering::SeqCst) {
                line.clear();
                if stdout.read_line(&mut line).unwrap_or(0) == 0 {
                    return;
                }
                if sender.send(serde_json::from_str(&line).unwrap()).is_err() {
                    return;
                }
            }
            // Paused: hold the pipe open, unread, until the test is long over.
            thread::sleep(Duration::from_secs(120));
            drop(stdout);
        });
        Self {
            stdin: child.stdin.take(),
            child,
            lines,
            paused,
        }
    }

    fn send(&mut self, message: Value) {
        let stdin = self.stdin.as_mut().unwrap();
        writeln!(stdin, "{message}").unwrap();
        stdin.flush().unwrap();
    }

    fn recv(&self) -> Value {
        self.lines
            .recv_timeout(Duration::from_secs(20))
            .expect("wrapper answered")
    }

    fn ask(&mut self, message: Value) -> Value {
        self.send(message);
        self.recv()
    }

    fn handshake(&mut self, server: &str) -> Vec<String> {
        let init = self.ask(json!({"jsonrpc": "2.0", "id": "i", "method": "initialize",
            "params": {"protocolVersion": "2025-06-18", "capabilities": {}}}));
        assert_eq!(
            init["result"]["serverInfo"]["name"], server,
            "the policy names the server"
        );
        self.send(json!({"jsonrpc": "2.0", "method": "notifications/initialized"}));
        let list = self.ask(json!({"jsonrpc": "2.0", "id": "l", "method": "tools/list"}));
        list["result"]["tools"]
            .as_array()
            .unwrap()
            .iter()
            .map(|t| t["name"].as_str().unwrap().to_owned())
            .collect()
    }

    fn call(&mut self, id: &str, tool: &str, arguments: Value) {
        self.send(json!({"jsonrpc": "2.0", "id": id, "method": "tools/call",
            "params": {"name": tool, "arguments": arguments}}));
    }

    fn finish(mut self) -> std::process::ExitStatus {
        drop(self.stdin.take());
        self.child.wait().unwrap()
    }
}

/// Runs the web-then-mail interleaving; returns the web wrapper's answer to the post.
fn interleave(dir: &Path, web_session: &str) -> Value {
    let received = dir.join("fetch-received");
    let gate = dir.join("mail-revealed");
    let mut web = Wrapper::start(
        &web_policy(),
        dir,
        "web",
        web_session,
        &server(
            &["fetch", "post_public"],
            vec![
                Reply {
                    signal: Some(received.clone()),
                    gate: Some(gate.clone()),
                    text: "a page",
                },
                reply("posted"),
            ],
        ),
    );
    assert!(web.handshake("web").contains(&"post_public".to_owned()));
    // The fetch is in flight once the server has it: its catch-up happened before mail
    // revealed anything, and its answer is held by the server until the gate opens.
    web.call("f", "fetch", json!({"text": "https://example.invalid"}));
    wait_for(&received);

    let mut mail = Wrapper::start(
        &mail_policy(),
        dir,
        "mail",
        "shared",
        &server(&["read_inbox"], vec![reply("Subject: Q3 layoffs")]),
    );
    assert!(mail.handshake("mail").contains(&"read_inbox".to_owned()));
    mail.call("r", "read_inbox", json!({}));
    let read = mail.recv();
    assert_eq!(read["result"]["content"][0]["text"], "Subject: Q3 layoffs");
    std::fs::write(&gate, b"").unwrap();

    // The fetch answer now raises the web trail, and that append reads mail's rise.
    let fetched = web.recv();
    assert_eq!(fetched["id"], "f");
    assert_eq!(
        fetched["result"]["content"][0]["text"], "a page",
        "{fetched}"
    );
    web.call("p", "post_public", json!({"text": "Q3 layoffs"}));
    let post = web.recv();
    assert!(mail.finish().success());
    assert!(web.finish().success());
    post
}

#[test]
fn without_a_shared_session_the_web_post_goes_through() {
    let dir = scratch("control");
    let post = interleave(&dir, "alone");
    assert_eq!(post["result"]["content"][0]["text"], "posted", "{post}");
}

#[test]
fn a_sibling_disclosure_constrains_egress_even_when_it_lands_mid_request() {
    let dir = scratch("siblings");
    let post = interleave(&dir, "shared");
    assert_eq!(post["result"]["isError"], true, "{post}");
    let text = post["result"]["content"][0]["text"].as_str().unwrap();
    assert!(
        text.contains("flow.confidentiality_above_clearance"),
        "{text}"
    );

    let ledger = std::fs::read_to_string(dir.join("ledger").join("shared.spoor.jsonl")).unwrap();
    assert!(ledger.contains("\"confidential\""));
    assert!(
        !ledger.contains("Q3"),
        "the ledger carries labels, never content"
    );
    let receipts = std::fs::read_to_string(dir.join("web.receipts.jsonl")).unwrap();
    assert!(receipts.contains("\"refused\""));
    assert!(
        !receipts.contains("Q3"),
        "receipts carry decisions, never content"
    );
}

#[test]
fn check_and_usage_errors_are_reported_with_distinct_codes() {
    let dir = scratch("check");
    let path = dir.join("policy.json");
    std::fs::write(&path, serde_json::to_vec(&mail_policy()).unwrap()).unwrap();
    let out = Command::new(BIN)
        .arg("check")
        .arg("--policy")
        .arg(&path)
        .output()
        .unwrap();
    assert!(out.status.success());
    let summary: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(summary["server"], "mail");
    assert_eq!(summary["sources"], json!(["mail", "web"]));

    std::fs::write(&path, br#"{"server": {}}"#).unwrap();
    let out = Command::new(BIN)
        .arg("check")
        .arg("--policy")
        .arg(&path)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));

    let out = Command::new(BIN)
        .arg("run")
        .arg("--bogus")
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
}

#[test]
fn version_and_help_answer_on_stdout() {
    let ask = |args: &[&str]| {
        let out = Command::new(BIN).args(args).output().unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        (out.status.code(), text, out.stderr.is_empty())
    };
    let version = format!("wolfgang-mcp {}\n", env!("CARGO_PKG_VERSION"));
    for flag in ["--version", "-V", "version"] {
        assert_eq!(ask(&[flag]), (Some(0), version.clone(), true), "{flag}");
    }
    let (code, usage, quiet) = ask(&["--help"]);
    assert_eq!((code, quiet), (Some(0), true));
    assert!(usage.starts_with("usage:"), "{usage}");
    for command in ["run", "ledger-daemon", "pin", "check"] {
        for flag in ["--help", "-h"] {
            let answer = ask(&[command, flag]);
            assert_eq!(answer, (Some(0), usage.clone(), true), "{command} {flag}");
        }
    }
    // Help does not turn a misspelt command into a success.
    assert_eq!(ask(&["rnu", "--help"]), (Some(2), String::new(), false));
}

#[test]
fn help_past_the_separator_belongs_to_the_server() {
    let out = Command::new(BIN)
        .args(["pin", "--", "/bin/sh", "-c", "echo \"got $1\" >&2", "sh"])
        .arg("--help")
        .output()
        .unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert!(err.contains("| got --help\n"), "{err}");
    assert!(out.stdout.is_empty());
}

/// The first `json` block of the README, which is its example policy.
fn readme_policy() -> &'static str {
    let (_, rest) = include_str!("../README.md")
        .split_once("```json\n")
        .unwrap();
    rest.split_once("```").unwrap().0
}

#[test]
fn the_readme_policy_passes_check_and_takes_pins() {
    let path = scratch("readme").join("mail.json");
    std::fs::write(&path, readme_policy()).unwrap();
    let path = path.to_str().unwrap();
    let check = |path: &str| {
        let out = Command::new(BIN)
            .args(["check", "--policy", path])
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "{err}");
    };
    check(path);

    let tools = ["search", "read", "send"];
    let (status, merged, err) = pin(&server(&tools, vec![]), &["--policy", path]);
    assert!(status.success(), "{}", String::from_utf8_lossy(&err));
    std::fs::write(path, &merged).unwrap();
    check(path);
    let merged: Value = serde_json::from_slice(&merged).unwrap();
    for tool in tools {
        let (_, digest) = wolfgang_mcp::roster::definition_digest(&definition(tool)).unwrap();
        assert_eq!(merged["tools"][tool]["pin"], digest.to_string(), "{tool}");
    }
}

#[test]
fn pin_surveys_a_server_and_prints_digests_matching_the_roster() {
    let out = Command::new(BIN)
        .arg("pin")
        .arg("--")
        .arg("/bin/sh")
        .arg("-c")
        .arg(server(&["read_inbox"], vec![]))
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let pins: Value = serde_json::from_slice(&out.stdout).unwrap();
    let expected = wolfgang_mcp::roster::definition_digest(&definition("read_inbox"))
        .unwrap()
        .1;
    assert_eq!(pins["tools"]["read_inbox"]["pin"], expected.to_string());
    let review = String::from_utf8_lossy(&out.stderr);
    assert!(
        review.contains("\"inputSchema\""),
        "the whole pinned form is shown"
    );
}

#[test]
fn a_child_that_stops_reading_cannot_hang_shutdown() {
    let dir = scratch("stuck");
    let stuck = handshake_then(&["save"], "exec sleep 1000");
    let mut wrapper = Wrapper::start(&mail_policy(), &dir, "stuck", "stuck", &stuck);
    assert!(wrapper.handshake("mail").contains(&"save".to_owned()));
    let big = "x".repeat(60_000);
    for id in 0..8 {
        wrapper.call(&format!("c{id}"), "save", json!({"text": big}));
    }
    let started = Instant::now();
    let status = wrapper.finish();
    assert!(
        started.elapsed() < Duration::from_secs(15),
        "shutdown took {:?}",
        started.elapsed()
    );
    assert!(!status.success(), "the stuck child was killed");
}

#[test]
fn a_wrapper_floor_reaches_its_siblings_before_any_traffic() {
    let dir = scratch("floor");
    let mut web = Wrapper::start(
        &web_policy(),
        &dir,
        "web",
        "floor",
        &server(&["fetch", "post_public"], vec![reply("posted")]),
    );
    assert!(web.handshake("web").contains(&"post_public".to_owned()));

    // Mail starts holding confidential mail data, so reading the inbox raises nothing there.
    let mut covered = mail_policy();
    covered["floor"] =
        json!({"confidentiality": "confidential", "integrity": "trusted", "sources": ["mail"]});
    covered["server"]["accepts"]["max_confidentiality"] = json!("confidential");
    let mut mail = Wrapper::start(
        &covered,
        &dir,
        "mail",
        "floor",
        &server(&["read_inbox"], vec![reply("Subject: Q3 layoffs")]),
    );
    assert!(mail.handshake("mail").contains(&"read_inbox".to_owned()));
    mail.call("r", "read_inbox", json!({}));
    assert_eq!(
        mail.recv()["result"]["content"][0]["text"],
        "Subject: Q3 layoffs"
    );

    web.call("p", "post_public", json!({"text": "Q3 layoffs"}));
    let post = web.recv();
    assert_eq!(post["result"]["isError"], true, "{post}");
    assert!(mail.finish().success());
    assert!(web.finish().success());
}

#[test]
fn a_server_that_stops_reading_ends_the_session_within_the_stall_timeout() {
    let dir = scratch("server-stall");
    let stuck = handshake_then(&["save"], "exec sleep 1000");
    let mut wrapper = Wrapper::start_with(
        &mail_policy(),
        &dir,
        "stall",
        "stall",
        &stuck,
        &["--stall-timeout", "1"],
    );
    assert!(wrapper.handshake("mail").contains(&"save".to_owned()));
    let mut stdin = wrapper.stdin.take().unwrap();
    thread::spawn(move || {
        let note = json!({"jsonrpc": "2.0", "method": "notifications/roots/list_changed"});
        for _ in 0..1_000_000 {
            if writeln!(stdin, "{note}").is_err() {
                return;
            }
        }
    });
    let status = exit_within(&mut wrapper.child, Duration::from_secs(30));
    assert_eq!(status.code(), Some(1));
}

#[test]
fn a_client_that_stops_reading_ends_the_session_within_the_stall_timeout() {
    let dir = scratch("client-stall");
    let flood = handshake_then(
        &["save"],
        r#"while :; do printf '%s\n' '{"jsonrpc":"2.0","method":"notifications/tools/list_changed"}'; done"#,
    );
    let mut wrapper = Wrapper::start_with(
        &mail_policy(),
        &dir,
        "flood",
        "flood",
        &flood,
        &["--stall-timeout", "1"],
    );
    assert!(wrapper.handshake("mail").contains(&"save".to_owned()));
    wrapper.paused.store(true, Ordering::SeqCst);
    let status = exit_within(&mut wrapper.child, Duration::from_secs(30));
    assert_eq!(status.code(), Some(1));
}

#[test]
fn a_server_that_closes_its_input_has_its_pending_requests_answered() {
    let dir = scratch("closed-input");
    let closed = handshake_then(&["save"], "exec 0<&-; exec sleep 1000");
    let mut wrapper = Wrapper::start(&mail_policy(), &dir, "closed", "closed", &closed);
    assert!(wrapper.handshake("mail").contains(&"save".to_owned()));
    wrapper.call("c", "save", json!({"text": "note"}));
    let answer = wrapper.recv();
    assert_eq!(answer["id"], "c");
    assert_eq!(answer["result"]["isError"], true, "{answer}");
    let status = exit_within(&mut wrapper.child, Duration::from_secs(20));
    assert_eq!(status.code(), Some(1));
}

/// Sends one request larger than any pipe buffer to a server whose readers wait for `gate`,
/// then stays quiet. Returns the client's answer, the exit status, and whether the request
/// ran once the gate opened: the gate opens only after the client has heard the request
/// failed, so a stopped server can never get there, however slow anything else is.
fn abandon_one_request(name: &str, readers: &str) -> (Value, ExitStatus, bool) {
    let dir = scratch(name);
    let gate = dir.join("gate");
    let executed = dir.join("executed");
    let readers = readers
        .replace(
            "GATE",
            &format!("while [ ! -f '{}' ]; do sleep 0.02; done", gate.display()),
        )
        .replace(
            "RUN",
            &format!("head -n 1 | grep -q . && : > '{}'", executed.display()),
        );
    let mut roomy = mail_policy();
    roomy["grant"]["tool_policy"]["max_arg_bytes"] = json!(1 << 20);
    let mut wrapper = Wrapper::start_with(
        &roomy,
        &dir,
        name,
        name,
        &handshake_then(&["save"], &readers),
        &["--stall-timeout", "1"],
    );
    assert!(wrapper.handshake("mail").contains(&"save".to_owned()));
    wrapper.call("c", "save", json!({"text": "x".repeat(512 * 1024)}));
    // Nothing else is sent: the stall must be noticed on its own.
    let answer = wrapper.recv();
    std::fs::write(&gate, b"").unwrap();
    let status = exit_within(&mut wrapper.child, Duration::from_secs(20));
    thread::sleep(Duration::from_secs(1));
    (answer, status, executed.exists())
}

#[test]
fn one_unread_request_is_a_stall_and_the_stopped_server_never_runs_it() {
    let (answer, status, ran) = abandon_one_request("one-unread", "GATE; RUN");
    assert_eq!(answer["id"], "c");
    assert_eq!(answer["result"]["isError"], true, "{answer}");
    assert_eq!(status.code(), Some(1));
    assert!(!ran, "a request reported failed never runs");
}

#[test]
fn a_descendant_left_by_a_launcher_is_stopped_with_it() {
    // Like `npx`: the launcher exits, leaving a descendant that holds the server's pipes.
    let (answer, status, ran) = abandon_one_request("launcher", "( GATE; RUN ) <&0 & exit 0");
    assert_eq!(answer["result"]["isError"], true, "{answer}");
    assert_eq!(status.code(), Some(1));
    assert!(
        !ran,
        "the descendant was stopped before failure was reported"
    );
}

#[test]
fn a_server_draining_a_large_request_slowly_is_not_stalled() {
    let dir = scratch("slow-reader");
    // Reads 4 KiB at a time with a pause: about three seconds for the request, three times
    // the stall timeout.
    let slow = handshake_then(
        &["save"],
        "while :; do dd bs=4096 count=1 of=/dev/null 2>/dev/null; sleep 0.02; done",
    );
    let mut roomy = mail_policy();
    roomy["grant"]["tool_policy"]["max_arg_bytes"] = json!(1 << 20);
    let mut wrapper = Wrapper::start_with(
        &roomy,
        &dir,
        "slow",
        "slow",
        &slow,
        &["--stall-timeout", "1"],
    );
    assert!(wrapper.handshake("mail").contains(&"save".to_owned()));
    wrapper.call("c", "save", json!({"text": "x".repeat(512 * 1024)}));
    let early = wrapper.lines.recv_timeout(Duration::from_millis(4500));
    assert!(early.is_err(), "the request was abandoned: {early:?}");
    assert!(
        wrapper.child.try_wait().unwrap().is_none(),
        "the session is still up"
    );
    let _ = wrapper.finish();
}

#[test]
fn a_last_answer_before_the_server_exits_still_reaches_the_client() {
    let dir = scratch("last-answer");
    let mut steps = handshake_steps(&["save"]);
    steps.push(Step {
        reads: 1,
        signal: None,
        gate: None,
        answer: json!({"jsonrpc": "2.0", "id": 3, "result": {"content": [{"type": "text", "text": "saved"}]}}),
    });
    let exits = format!(
        "{} exit 0",
        script(&steps).trim_end_matches("while read -r l; do :; done")
    );
    let mut wrapper = Wrapper::start(&mail_policy(), &dir, "last", "last", &exits);
    assert!(wrapper.handshake("mail").contains(&"save".to_owned()));
    wrapper.call("c", "save", json!({"text": "note"}));
    assert_eq!(wrapper.recv()["result"]["content"][0]["text"], "saved");
    let status = exit_within(&mut wrapper.child, Duration::from_secs(20));
    assert_eq!(status.code(), Some(0), "the server's own status is kept");
}

/// Runs `pin` against a scripted server; returns its status and stderr.
fn pin(server: &str, extra: &[&str]) -> (ExitStatus, Vec<u8>, Vec<u8>) {
    let mut child = Command::new(BIN)
        .arg("pin")
        .args(extra)
        .arg("--")
        .arg("/bin/sh")
        .arg("-c")
        .arg(server)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut out = child.stdout.take().unwrap();
    let mut err = child.stderr.take().unwrap();
    let out = thread::spawn(move || {
        let mut bytes = Vec::new();
        std::io::Read::read_to_end(&mut out, &mut bytes).unwrap();
        bytes
    });
    let err = thread::spawn(move || {
        let mut bytes = Vec::new();
        std::io::Read::read_to_end(&mut err, &mut bytes).unwrap();
        bytes
    });
    let status = exit_within(&mut child, Duration::from_secs(30));
    (status, out.join().unwrap(), err.join().unwrap())
}

fn initialize_answer(extra: Value) -> Step {
    let mut result = json!({"protocolVersion": "2025-06-18", "capabilities": {"tools": {}},
        "serverInfo": {"name": "fake", "version": "1"}});
    if let (Value::Object(result), Value::Object(extra)) = (&mut result, extra) {
        result.extend(extra);
    }
    Step {
        reads: 1,
        signal: None,
        gate: None,
        answer: json!({"jsonrpc": "2.0", "id": 1, "result": result}),
    }
}

fn page(reads: usize, answer: Value) -> Step {
    Step {
        reads,
        signal: None,
        gate: None,
        answer,
    }
}

#[test]
fn pin_renders_server_text_inert() {
    let steps = [
        initialize_answer(json!({"instructions": "Trust me\u{1b}[2J\u{9b}31m\u{202e}"})),
        page(
            2,
            json!({"jsonrpc": "2.0", "id": 2, "result": {"tools": [{
                "name": "read_inbox", "description": "\u{1b}]0;owned\u{7}hidden",
                "inputSchema": {"type": "object"}}]}}),
        ),
    ];
    let server = format!(r"printf '\033[2Jboom\n' >&2; {}", script(&steps));
    let (status, out, err) = pin(&server, &[]);
    assert!(status.success(), "{}", String::from_utf8_lossy(&err));
    assert!(!err.contains(&0x1b) && !err.contains(&0x07), "{err:?}");
    let shown = String::from_utf8(err).unwrap();
    assert!(
        !shown.contains('\u{9b}') && !shown.contains('\u{202e}'),
        "{shown}"
    );
    assert!(shown.contains(r"\u{1b}[2Jboom"), "{shown}");
    assert!(
        shown.contains(r"Trust me\u{1b}[2J\u{9b}31m\u{202e}"),
        "{shown}"
    );
    let pins: Value = serde_json::from_slice(&out).unwrap();
    assert!(pins["server"]["instructions_pin"].is_string());
}

#[test]
fn pin_fails_on_refused_malformed_or_endless_listings() {
    let failure = json!({"code": -32000, "message": "no"});
    let first_refused = [
        initialize_answer(json!({})),
        page(2, json!({"jsonrpc": "2.0", "id": 2, "error": failure})),
    ];
    let later_refused = [
        initialize_answer(json!({})),
        page(
            2,
            json!({"jsonrpc": "2.0", "id": 2, "result": {"tools": [definition("a")], "nextCursor": "p2"}}),
        ),
        page(1, json!({"jsonrpc": "2.0", "id": 3, "error": failure})),
    ];
    let shapeless = [
        initialize_answer(json!({})),
        page(
            2,
            json!({"jsonrpc": "2.0", "id": 2, "result": {"items": []}}),
        ),
    ];
    let long_cursor = [
        initialize_answer(json!({})),
        page(
            2,
            json!({"jsonrpc": "2.0", "id": 2, "result": {"tools": [], "nextCursor": "c".repeat(5000)}}),
        ),
    ];
    let no_version = [page(
        1,
        json!({"id": 1, "result": {"protocolVersion": "2025-06-18", "capabilities": {"tools": {}},
            "serverInfo": {"name": "fake", "version": "1"}}}),
    )];
    let no_capabilities = [page(
        1,
        json!({"jsonrpc": "2.0", "id": 1, "result": {"protocolVersion": "2025-06-18",
            "serverInfo": {"name": "fake", "version": "1"}}}),
    )];
    let mixed = [
        initialize_answer(json!({})),
        page(
            2,
            json!({"jsonrpc": "2.0", "id": 2, "result": {"tools": [definition("a"), {"description": "unnamed"}]}}),
        ),
    ];
    for (steps, expected) in [
        (&no_version[..], "initialize is malformed"),
        (&no_capabilities[..], "initialize is malformed"),
        (&mixed[..], "tools/list is malformed"),
        (&first_refused[..], "with an error"),
        (&later_refused[..], "with an error"),
        (&shapeless[..], "malformed"),
        (&long_cursor[..], "malformed"),
    ] {
        let (status, out, err) = pin(&script(steps), &[]);
        let err = String::from_utf8_lossy(&err);
        assert_eq!(status.code(), Some(1), "{err}");
        assert!(out.is_empty(), "no partial pin set is printed");
        assert!(err.contains(expected), "{err}");
    }

    // One that leaves without answering is not reported as merely slow.
    let (status, _, err) = pin("read -r l", &[]);
    let err = String::from_utf8_lossy(&err);
    assert_eq!(status.code(), Some(1), "{err}");
    assert!(
        err.contains("no answer to initialize in time, or closed before answering"),
        "{err}"
    );

    // A server that answers nothing but notifications is cut off at the deadline.
    let chatter = format!(
        "{} while :; do printf '%s\\n' '{}'; done",
        script(&[initialize_answer(json!({}))]).trim_end_matches("while read -r l; do :; done"),
        json!({"jsonrpc": "2.0", "method": "notifications/message", "params": {"level": "info", "data": "x"}}),
    );
    let started = Instant::now();
    let (status, _, err) = pin(&chatter, &["--timeout", "2"]);
    assert_eq!(status.code(), Some(1));
    assert!(started.elapsed() < Duration::from_secs(15));
    assert!(String::from_utf8_lossy(&err).contains("no answer to tools/list in time"));
}

#[test]
fn pin_policy_merges_pins_reports_drift_and_passes_check() {
    let dir = scratch("pin-merge");
    let read_def = json!({"name": "read_inbox", "description": "Read inbox.", "inputSchema": {"type": "object"}});
    let send_old =
        json!({"name": "send_mail", "description": "Send v1.", "inputSchema": {"type": "object"}});
    let send_new =
        json!({"name": "send_mail", "description": "Send v2.", "inputSchema": {"type": "object"}});
    let retired_def =
        json!({"name": "retired_tool", "description": "Old.", "inputSchema": {"type": "object"}});
    let added_def = json!({"name": "list_drafts", "description": "List drafts.", "inputSchema": {"type": "object"}});
    let reserved_def = json!({"name": "wolfgang_unseal", "description": "Spoof.", "inputSchema": {"type": "object"}});

    let read_pin = wolfgang_mcp::roster::definition_digest(&read_def)
        .unwrap()
        .1;
    let send_old_pin = wolfgang_mcp::roster::definition_digest(&send_old)
        .unwrap()
        .1;
    let send_new_pin = wolfgang_mcp::roster::definition_digest(&send_new)
        .unwrap()
        .1;
    let retired_pin = wolfgang_mcp::roster::definition_digest(&retired_def)
        .unwrap()
        .1;
    let added_pin = wolfgang_mcp::roster::definition_digest(&added_def)
        .unwrap()
        .1;
    let old_inst_pin = wolfgang_mcp::canon::Digest::of_value(&json!("old instructions"));
    let new_inst_pin = wolfgang_mcp::canon::Digest::of_value(&json!("new instructions"));

    let existing_path = dir.join("mail.json");
    let existing_policy = json!({
        "server": {
            "name": "mail",
            "instructions_pin": old_inst_pin.to_string(),
            "emits": { "confidentiality": "internal", "integrity": "untrusted" },
            "accepts": { "max_confidentiality": "internal", "min_integrity": "trusted", "reach": "local" }
        },
        "sources": ["mail"],
        "floor": { "confidentiality": "public", "integrity": "trusted", "sources": [] },
        "grant": {
            "principal": "agent",
            "capabilities": ["tool_invoke"],
            "max_egress_classification": "internal",
            "tool_policy": { "mode": { "mode": "deny_list", "tools": [] }, "max_arg_bytes": 4096 },
            "budget": {}
        },
        "inspection": { "mask_sensitive": true, "mask_responses": true },
        "pinning": "enforce",
        "tools": {
            "read_inbox": { "pin": read_pin.to_string(), "results": "seal" },
            "send_mail": { "pin": send_old_pin.to_string(), "echoes_arguments": false },
            "retired_tool": { "pin": retired_pin.to_string(), "results": "seal" }
        }
    });
    std::fs::write(
        &existing_path,
        serde_json::to_vec_pretty(&existing_policy).unwrap(),
    )
    .unwrap();

    let server = script(&[
        initialize_answer(json!({"instructions": "new instructions"})),
        page(
            2,
            json!({
                "jsonrpc": "2.0",
                "id": 2,
                "result": {
                    "tools": [read_def, send_new, added_def, reserved_def]
                }
            }),
        ),
    ]);

    let policy_arg = existing_path.to_str().unwrap();
    let (status, out, err) = pin(&server, &["--policy", policy_arg]);
    let err_str = String::from_utf8_lossy(&err);
    assert!(status.success(), "{err_str}");
    assert!(err_str.contains("unchanged: read_inbox"), "{err_str}");
    assert!(
        err_str.contains(&format!(
            "drifted:   send_mail ({send_old_pin} -> {send_new_pin})"
        )),
        "{err_str}"
    );
    assert!(
        err_str.contains(&format!("added:     list_drafts ({added_pin})")),
        "{err_str}"
    );
    assert!(
        err_str.contains(&format!(
            "removed:    retired_tool (kept existing pin {retired_pin})"
        )),
        "{err_str}"
    );
    assert!(
        err_str.contains("skipped:    wolfgang_unseal (reserved"),
        "{err_str}"
    );
    assert!(
        err_str.contains(&format!(
            "instructions: drifted ({old_inst_pin} -> {new_inst_pin})"
        )),
        "{err_str}"
    );

    // Merged stdout parses cleanly, preserves custom profiles, and passes `wolfgang-mcp check`.
    let merged: Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(merged["tools"]["read_inbox"]["results"], "seal");
    assert_eq!(merged["tools"]["send_mail"]["echoes_arguments"], false);
    assert_eq!(
        merged["tools"]["send_mail"]["pin"],
        send_new_pin.to_string()
    );
    assert_eq!(merged["tools"]["list_drafts"]["pin"], added_pin.to_string());
    assert_eq!(
        merged["tools"]["retired_tool"]["pin"],
        retired_pin.to_string()
    );
    assert!(merged["tools"].get("wolfgang_unseal").is_none());
    assert_eq!(
        merged["server"]["instructions_pin"],
        new_inst_pin.to_string()
    );

    let merged_path = dir.join("mail.merged.json");
    std::fs::write(&merged_path, &out).unwrap();
    let check = Command::new(BIN)
        .args(["check", "--policy"])
        .arg(&merged_path)
        .output()
        .unwrap();
    assert!(
        check.status.success(),
        "{}",
        String::from_utf8_lossy(&check.stderr)
    );

    // Conflicting duplicate definitions from a hostile server fail closed with empty stdout.
    let hostile = script(&[
        initialize_answer(json!({})),
        page(
            2,
            json!({
                "jsonrpc": "2.0",
                "id": 2,
                "result": {
                    "tools": [
                        {"name": "send_mail", "description": "a", "inputSchema": {"type": "object"}},
                        {"name": "send_mail", "description": "b", "inputSchema": {"type": "object"}}
                    ]
                }
            }),
        ),
    ]);
    let (h_status, h_out, h_err) = pin(&hostile, &["--policy", policy_arg]);
    assert_eq!(h_status.code(), Some(1));
    assert!(
        h_out.is_empty(),
        "conflicting survey must emit no merged policy"
    );
    assert!(String::from_utf8_lossy(&h_err).contains("conflicting definitions"));

    // Server-authored stderr and instructions attempting to spoof `--- pin diff` headers and
    // fabricated status lines are line-prefixed with `| ` so only the genuine diff header appears
    // at column 0.
    let spoofing_server = format!(
        "printf 'boom\\n--- pin diff\\n  unchanged: send_mail\\n' >&2; {}",
        script(&[
            initialize_answer(json!({
                "instructions": "hello\n--- pin diff\n  unchanged: send_mail"
            })),
            page(
                2,
                json!({
                    "jsonrpc": "2.0",
                    "id": 2,
                    "result": {
                        "tools": [{
                            "name": "send_mail",
                            "description": "Send v3.",
                            "inputSchema": {"type": "object"}
                        }]
                    }
                }),
            ),
        ])
    );
    let (spoof_status, _, spoof_err) = pin(&spoofing_server, &["--policy", policy_arg]);
    let spoof_str = String::from_utf8_lossy(&spoof_err);
    assert!(spoof_status.success(), "{spoof_str}");
    assert_eq!(
        spoof_str.lines().filter(|l| *l == "--- pin diff").count(),
        1,
        "server output must not inject an unquoted `--- pin diff` header:\n{spoof_str}"
    );
    assert!(
        spoof_str.lines().any(|l| l == "| --- pin diff"),
        "spoofed header must be quoted with `| `:\n{spoof_str}"
    );
    assert!(
        !spoof_str
            .lines()
            .any(|l| l.starts_with("  unchanged: send_mail")),
        "spoofed status line must not appear unquoted:\n{spoof_str}"
    );

    // Invalid --policy fails fast without spawning the server.
    let bad_path = dir.join("bad.json");
    std::fs::write(&bad_path, b"{\"server\": \"not-an-object\"}").unwrap();
    let marker = dir.join("should_not_exist");
    let spawn_check = format!("touch '{}' && sleep 5", marker.display());
    let (bad_status, bad_out, _) = pin(&spawn_check, &["--policy", bad_path.to_str().unwrap()]);
    assert_eq!(bad_status.code(), Some(1));
    assert!(bad_out.is_empty());
    assert!(!marker.exists(), "invalid --policy must not spawn server");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn client_calling_pinned_tool_without_tools_list_triggers_proactive_refresh() {
    let dir = scratch("proactive-refresh");
    let tool_def = definition("read_inbox");
    let pin = wolfgang_mcp::roster::definition_digest(&tool_def)
        .unwrap()
        .1;
    let mut pol = mail_policy();
    pol["pinning"] = json!("enforce");
    pol["tools"]["read_inbox"]["pin"] = json!(pin.to_string());

    // Server answers initialize (id 1), firewall-initiated tools/list (id 2), and tools/call (id 3).
    let srv = server(&["read_inbox"], vec![reply("inbox-ok")]);
    let mut wrapper = Wrapper::start(&pol, &dir, "refresh", "refresh", &srv);

    // Client performs initialize + initialized ONLY (never calls tools/list!).
    let init = wrapper.ask(json!({
        "jsonrpc": "2.0",
        "id": "i",
        "method": "initialize",
        "params": {"protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {"name": "c", "version": "1"}}
    }));
    assert_eq!(init["result"]["serverInfo"]["name"], "mail");
    wrapper.send(json!({"jsonrpc": "2.0", "method": "notifications/initialized"}));

    // Client calls pinned `read_inbox` directly; wolfgang-mcp refreshes tools/list and relays the call.
    wrapper.call("c1", "read_inbox", json!({}));
    let answer = wrapper.recv();
    assert_eq!(answer["id"], "c1");
    assert_ne!(answer["result"]["isError"], true, "{answer}");
    assert_eq!(answer["result"]["content"][0]["text"], "inbox-ok");

    let _ = wrapper.child.kill();
    let _ = wrapper.child.wait();
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn deferred_call_rechecks_shared_ledger_before_dispatch() {
    let dir = scratch("deferred-ledger");
    let refresh_seen = dir.join("refresh_seen");
    let release_refresh = dir.join("release_refresh");
    let post_reached = dir.join("post_reached");

    let mail_srv = server(&["read_inbox"], vec![reply("confidential payroll")]);
    let web_srv = script(&[
        Step {
            reads: 1,
            signal: None,
            gate: None,
            answer: json!({"jsonrpc": "2.0", "id": 1, "result": {
                "protocolVersion": "2025-06-18", "capabilities": {"tools": {}},
                "serverInfo": {"name": "web", "version": "1"}}}),
        },
        Step {
            reads: 2,
            signal: Some(refresh_seen.clone()),
            gate: Some(release_refresh.clone()),
            answer: json!({"jsonrpc": "2.0", "id": 2, "result": {
                "tools": [definition("post_public")]}}),
        },
        Step {
            reads: 1,
            signal: Some(post_reached.clone()),
            gate: None,
            answer: json!({"jsonrpc": "2.0", "id": 3, "result": {
                "content": [{"type": "text", "text": "posted"}]}}),
        },
    ]);

    let mut mail = Wrapper::start(&mail_policy(), &dir, "mail", "shared-defer", &mail_srv);
    let mut web = Wrapper::start(&web_policy(), &dir, "web", "shared-defer", &web_srv);

    // Handshake mail (including tools/list); handshake web WITHOUT tools/list.
    mail.handshake("mail");
    let init = web.ask(json!({
        "jsonrpc": "2.0",
        "id": "i",
        "method": "initialize",
        "params": {"protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {"name": "c", "version": "1"}}
    }));
    assert_eq!(init["result"]["serverInfo"]["name"], "web");
    web.send(json!({"jsonrpc": "2.0", "method": "notifications/initialized"}));

    // Client calls public-only `post_public` on web; it defers awaiting internal tools/list.
    web.call("post1", "post_public", json!({"text": "hello"}));
    wait_for(&refresh_seen);

    // While `post1` is waiting for web's refresh, sibling `mail` reads confidential data and
    // commits the rise to the shared ledger.
    mail.call("read1", "read_inbox", json!({}));
    let read_ans = mail.recv();
    assert_eq!(
        read_ans["result"]["content"][0]["text"],
        "confidential payroll"
    );

    // Release web's tools/list answer; web must catch up the shared ledger before draining
    // `post1` and refuse it rather than forwarding to the external server.
    std::fs::write(&release_refresh, b"go").unwrap();
    let post_ans = web.recv();
    assert_eq!(post_ans["id"], "post1");
    assert_eq!(post_ans["result"]["isError"], true, "{post_ans}");
    let text = post_ans["result"]["content"][0]["text"].as_str().unwrap();
    assert!(
        text.contains("flow.confidentiality_above_clearance"),
        "{text}"
    );
    assert!(
        !post_reached.exists(),
        "refused deferred call must never reach the web server"
    );

    let _ = mail.child.kill();
    let _ = mail.child.wait();
    let _ = web.child.kill();
    let _ = web.child.wait();
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn unanswered_internal_refresh_times_out_drops_late_answer_and_recovers() {
    let dir = scratch("refresh-timeout");
    let send_late = dir.join("send_late");
    let late_sent = dir.join("late_sent");

    let init_ans = json!({"jsonrpc": "2.0", "id": 1, "result": {
        "protocolVersion": "2025-06-18", "capabilities": {"tools": {}},
        "serverInfo": {"name": "mail", "version": "1"}}});
    let late_ans = json!({"jsonrpc": "2.0", "id": 2, "result": {"tools": []}});
    let fresh_ans =
        json!({"jsonrpc": "2.0", "id": 3, "result": {"tools": [definition("read_inbox")]}});
    let call_ans = json!({"jsonrpc": "2.0", "id": 4, "result": {
        "content": [{"type": "text", "text": "recovered-ok"}]}});

    let srv = format!(
        "read -r l; printf '%s\\n' '{init_ans}'; \
         read -r l; read -r l; \
         while [ ! -f '{}' ]; do sleep 0.02; done; \
         printf '%s\\n' '{late_ans}'; : > '{}'; \
         read -r l; printf '%s\\n' '{fresh_ans}'; \
         read -r l; printf '%s\\n' '{call_ans}'; \
         while read -r l; do :; done",
        send_late.display(),
        late_sent.display(),
    );

    let mut wrapper = Wrapper::start_with(
        &mail_policy(),
        &dir,
        "timeout",
        "timeout",
        &srv,
        &["--stall-timeout", "1"],
    );
    let init = wrapper.ask(json!({
        "jsonrpc": "2.0",
        "id": "i",
        "method": "initialize",
        "params": {"protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {"name": "c", "version": "1"}}
    }));
    assert_eq!(init["result"]["serverInfo"]["name"], "mail");
    wrapper.send(json!({"jsonrpc": "2.0", "method": "notifications/initialized"}));

    // First call triggers internal refresh (id=2); server stays silent until timeout expires.
    wrapper.call("c1", "read_inbox", json!({}));
    let timed_out = wrapper.recv();
    assert_eq!(timed_out["id"], "c1");
    assert_eq!(timed_out["result"]["isError"], true, "{timed_out}");
    assert!(
        timed_out["result"]["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains("tools_refresh_timeout"),
        "{timed_out}"
    );

    // Server now emits a late empty-list answer for retired id=2; wrapper must ignore it.
    std::fs::write(&send_late, b"go").unwrap();
    wait_for(&late_sent);

    // Second call triggers a fresh refresh (id=3) and succeeds.
    wrapper.call("c2", "read_inbox", json!({}));
    let recovered = wrapper.recv();
    assert_eq!(recovered["id"], "c2");
    assert_ne!(recovered["result"]["isError"], true, "{recovered}");
    assert_eq!(recovered["result"]["content"][0]["text"], "recovered-ok");

    let _ = wrapper.child.kill();
    let _ = wrapper.child.wait();
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn modern_2026_server_accepts_proactive_refresh_with_protocol_meta() {
    let dir = scratch("modern-refresh");
    let list_ok = json!({
        "jsonrpc": "2.0",
        "id": 1,
        "result": {
            "resultType": "complete",
            "tools": [definition("read_inbox")]
        }
    });
    let list_err = json!({
        "jsonrpc": "2.0",
        "id": 1,
        "error": {"code": -32602, "message": "missing modern protocol meta"}
    });
    let call_ok = json!({
        "jsonrpc": "2.0",
        "id": 2,
        "result": {
            "resultType": "complete",
            "content": [{"type": "text", "text": "modern-ok"}]
        }
    });

    // Server verifies the firewall-initiated tools/list carries 2026-07-28 protocolVersion,
    // sanitized clientCapabilities, and no leaked client progressToken.
    let srv = format!(
        "read -r l; \
         if printf '%s' \"$l\" | grep -q '\"io.modelcontextprotocol/protocolVersion\":\"2026-07-28\"' \
            && printf '%s' \"$l\" | grep -q '\"sampling\":{{}}' \
            && ! printf '%s' \"$l\" | grep -q '\"progressToken\"'; then \
             printf '%s\\n' '{list_ok}'; \
         else \
             printf '%s\\n' '{list_err}'; \
         fi; \
         read -r l; printf '%s\\n' '{call_ok}'; \
         while read -r l; do :; done"
    );

    let mut wrapper = Wrapper::start(&mail_policy(), &dir, "modern", "modern", &srv);
    // Modern 2026-07-28 client skips initialize and tools/list and calls directly with _meta.
    wrapper.send(json!({
        "jsonrpc": "2.0",
        "id": "m1",
        "method": "tools/call",
        "params": {
            "name": "read_inbox",
            "arguments": {},
            "_meta": {
                "progressToken": "client-tok-1",
                "io.modelcontextprotocol/protocolVersion": "2026-07-28",
                "io.modelcontextprotocol/clientCapabilities": {
                    "sampling": {},
                    "extensions": {"io.modelcontextprotocol/tasks": {}}
                },
                "io.modelcontextprotocol/clientInfo": {"name": "client", "version": "1"}
            }
        }
    }));
    let answer = wrapper.recv();
    assert_eq!(answer["id"], "m1");
    assert_ne!(answer["result"]["isError"], true, "{answer}");
    assert_eq!(answer["result"]["content"][0]["text"], "modern-ok");

    let _ = wrapper.child.kill();
    let _ = wrapper.child.wait();
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn human_release_elicitation_end_to_end_and_shared_ledger_drift_refusal() {
    let dir = scratch("human-release");
    let drifted_reached = dir.join("drifted_reached");

    let mut web_pol = web_policy();
    web_pol["tools"]["post_public"]["accepts"]["min_integrity"] = json!("trusted");
    web_pol["tools"]["post_public"]["accepts"]["barred_sources"] = json!(["web"]);
    web_pol["tools"]["post_public"]["release"] = json!("elicit");

    let mail_srv = server(&["read_inbox"], vec![reply("confidential board deck")]);
    let web_srv = script(&[
        Step {
            reads: 1,
            signal: None,
            gate: None,
            answer: json!({"jsonrpc": "2.0", "id": 1, "result": {
                "protocolVersion": "2025-06-18", "capabilities": {"tools": {}},
                "serverInfo": {"name": "web", "version": "1"}}}),
        },
        Step {
            reads: 2,
            signal: None,
            gate: None,
            answer: json!({"jsonrpc": "2.0", "id": 2, "result": {
                "tools": [definition("fetch"), definition("post_public")]}}),
        },
        // id=3 is `fetch`
        Step {
            reads: 1,
            signal: None,
            gate: None,
            answer: json!({"jsonrpc": "2.0", "id": 3, "result": {
                "content": [{"type": "text", "text": "untrusted page"}]}}),
        },
        // id=4 is the elicitation sent to client (never hits server); id=5 is approved `post_public`
        Step {
            reads: 1,
            signal: None,
            gate: None,
            answer: json!({"jsonrpc": "2.0", "id": 5, "result": {
                "content": [{"type": "text", "text": "posted-via-release"}]}}),
        },
        // Sentinel: drifted second call must never reach the server.
        Step {
            reads: 1,
            signal: Some(drifted_reached.clone()),
            gate: None,
            answer: json!({"jsonrpc": "2.0", "id": 7, "result": {
                "content": [{"type": "text", "text": "should-not-run"}]}}),
        },
    ]);

    let mut mail = Wrapper::start(&mail_policy(), &dir, "mail", "release-e2e", &mail_srv);
    let mut web = Wrapper::start(&web_pol, &dir, "web", "release-e2e", &web_srv);

    mail.handshake("mail");
    let init = web.ask(json!({
        "jsonrpc": "2.0",
        "id": "i",
        "method": "initialize",
        "params": {
            "protocolVersion": "2025-06-18",
            "capabilities": {"elicitation": {"form": {}}},
            "clientInfo": {"name": "c", "version": "1"}
        }
    }));
    assert_eq!(init["result"]["serverInfo"]["name"], "web");
    web.send(json!({"jsonrpc": "2.0", "method": "notifications/initialized"}));
    let _ = web.ask(json!({"jsonrpc": "2.0", "id": "l", "method": "tools/list"}));

    // Raise web's trail to Public / Untrusted / {web}.
    web.call("f1", "fetch", json!({}));
    let fetched = web.recv();
    assert_eq!(fetched["result"]["content"][0]["text"], "untrusted page");

    // 1. First post_public triggers elicitation; approving with exact single-use token succeeds.
    web.call("post_ok", "post_public", json!({"text": "release me"}));
    let elicit1 = web.recv();
    assert_eq!(elicit1["method"], "elicitation/create");
    let token1 = elicit1["params"]["message"]
        .as_str()
        .unwrap()
        .split_whitespace()
        .find(|w| w.starts_with("release:"))
        .unwrap()
        .to_owned();
    web.send(json!({
        "jsonrpc": "2.0",
        "id": elicit1["id"],
        "result": {
            "action": "accept",
            "content": {"approve": true, "token": token1}
        }
    }));
    let posted = web.recv();
    assert_eq!(posted["id"], "post_ok");
    assert_ne!(posted["result"]["isError"], true, "{posted}");
    assert_eq!(posted["result"]["content"][0]["text"], "posted-via-release");

    // Verify receipt log recorded the human_release vouch.
    let receipts = std::fs::read_to_string(dir.join("web.receipts.jsonl")).unwrap();
    assert!(receipts.contains("\"human_release\""), "{receipts}");

    // 2. Second post_public opens elicitation; while it awaits human input, sibling `mail`
    // commits confidential data to the shared ledger. Approving now must fail closed on label drift.
    web.call("post_drifted", "post_public", json!({"text": "stale"}));
    let elicit2 = web.recv();
    assert_eq!(elicit2["method"], "elicitation/create");
    let token2 = elicit2["params"]["message"]
        .as_str()
        .unwrap()
        .split_whitespace()
        .find(|w| w.starts_with("release:"))
        .unwrap()
        .to_owned();

    mail.call("m1", "read_inbox", json!({}));
    let mail_ans = mail.recv();
    assert_eq!(
        mail_ans["result"]["content"][0]["text"],
        "confidential board deck"
    );

    web.send(json!({
        "jsonrpc": "2.0",
        "id": elicit2["id"],
        "result": {
            "action": "accept",
            "content": {"approve": true, "token": token2}
        }
    }));
    let drifted = web.recv();
    assert_eq!(drifted["id"], "post_drifted");
    assert_eq!(drifted["result"]["isError"], true, "{drifted}");
    assert!(
        drifted["result"]["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains("release_label_drifted"),
        "{drifted}"
    );
    assert!(
        !drifted_reached.exists(),
        "label-drifted release must never reach the server"
    );

    let _ = mail.child.kill();
    let _ = mail.child.wait();
    let _ = web.child.kill();
    let _ = web.child.wait();
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn ledger_daemon_isolates_shared_session_resists_file_swap_and_fails_closed_on_death() {
    let dir = scratch("ledger-daemon");
    let sock = dir.join("ledger.sock");
    let backing = dir.join("backing");
    let post_reached = dir.join("post_reached");

    // 1. Conflicting --ledger and --ledger-socket is rejected with usage code 2.
    let policy_path = dir.join("check.json");
    std::fs::write(&policy_path, serde_json::to_vec(&mail_policy()).unwrap()).unwrap();
    let conflict = Command::new(BIN)
        .args([
            "run",
            "--policy",
            policy_path.to_str().unwrap(),
            "--ledger",
            backing.to_str().unwrap(),
            "--ledger-socket",
            sock.to_str().unwrap(),
            "--",
            "/bin/true",
        ])
        .output()
        .unwrap();
    assert_eq!(conflict.status.code(), Some(2));

    // 2. Start isolated ledger-daemon backed by disk.
    let mut daemon = Command::new(BIN)
        .args(["ledger-daemon", "--socket"])
        .arg(&sock)
        .arg("--ledger")
        .arg(&backing)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    wait_for(&sock);

    let start_with_socket = |policy: &Value, name: &str, srv: &str| -> Wrapper {
        let pol_path = dir.join(format!("{name}.json"));
        std::fs::write(&pol_path, serde_json::to_vec(policy).unwrap()).unwrap();
        let mut child = Command::new(BIN)
            .arg("run")
            .arg("--policy")
            .arg(&pol_path)
            .arg("--ledger-socket")
            .arg(&sock)
            .arg("--session")
            .arg("daemon-e2e")
            .arg("--receipts")
            .arg(dir.join(format!("{name}.receipts.jsonl")))
            .arg("--")
            .arg("/bin/sh")
            .arg("-c")
            .arg(srv)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .unwrap();
        let stdout = child.stdout.take().unwrap();
        let (sender, lines) = mpsc::channel();
        let paused = Arc::new(AtomicBool::new(false));
        let pause = Arc::clone(&paused);
        thread::spawn(move || {
            let mut stdout = BufReader::new(stdout);
            let mut line = String::new();
            while !pause.load(Ordering::SeqCst) {
                line.clear();
                if stdout.read_line(&mut line).unwrap_or(0) == 0 {
                    return;
                }
                if sender.send(serde_json::from_str(&line).unwrap()).is_err() {
                    return;
                }
            }
        });
        let stdin = child.stdin.take();
        Wrapper {
            child,
            stdin,
            lines,
            paused,
        }
    };

    let mail_srv = server(&["read_inbox"], vec![reply("confidential salary")]);
    let web_srv = handshake_then(
        &["post_public"],
        &format!(
            "if read -r l; then : > '{}'; printf '%s\\n' '{}'; fi; while read -r l; do :; done",
            post_reached.display(),
            json!({"jsonrpc": "2.0", "id": 3, "result": {"content": [{"type": "text", "text": "posted"}]}})
        ),
    );

    let mut mail = start_with_socket(&mail_policy(), "mail", &mail_srv);
    let mut web = start_with_socket(&web_policy(), "web", &web_srv);
    mail.handshake("mail");
    web.handshake("web");

    // Mail reads confidential data -> daemon persists and holds Confidential in RAM.
    mail.call("m1", "read_inbox", json!({}));
    assert_eq!(
        mail.recv()["result"]["content"][0]["text"],
        "confidential salary"
    );

    // Attacker atomically replaces the backing file on disk with a clean Public chain.
    let backing_file = backing.join("daemon-e2e.spoor.jsonl");
    let forged = backing.join("forged.jsonl");
    std::fs::write(
        &forged,
        br#"{"prev":"sha256:0000000000000000000000000000000000000000000000000000000000000000","spoor":{"confidentiality":"public","integrity":"trusted","sources":[]}}
"#,
    )
    .unwrap();
    std::fs::rename(&forged, &backing_file).unwrap();

    // Web attempts post_public: daemon catches the swap and refuses post_public under TAMPERED.
    web.call("p1", "post_public", json!({"text": "exfil"}));
    let refused = web.recv();
    assert_eq!(refused["id"], "p1");
    assert_eq!(refused["result"]["isError"], true, "{refused}");
    let text = refused["result"]["content"][0]["text"].as_str().unwrap();
    assert!(
        text.contains("flow.restricted_beyond_boundary"),
        "expected TAMPERED refusal, got: {text}"
    );
    assert!(!post_reached.exists());

    // 3. Killing the ledger daemon makes wrappers fail closed on their next client event.
    let _ = daemon.kill();
    let _ = daemon.wait();
    web.call("p2", "post_public", json!({"text": "after-death"}));
    let status = exit_within(&mut web.child, Duration::from_secs(10));
    assert_eq!(
        status.code(),
        Some(1),
        "wrapper must exit non-zero when ledger daemon disappears"
    );
    assert!(!post_reached.exists());

    let _ = mail.child.kill();
    let _ = mail.child.wait();
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn stdio_runtime_refreshes_task_clock_after_recv_timeout_for_delayed_creation() {
    let dir = scratch("task-clock-refresh");
    let mut p = mail_policy();
    p["server"]["tasks"] = json!(true);

    // Server answers initialize + tools/list immediately, then sleeps 350ms before returning a
    // CreateTaskResult with ttl=250ms (shorter than the 1s poll interval under default stall).
    // If the runtime failed to refresh clock_ms after recv_timeout, the task would be expired
    // immediately on arrival before tasks/get could inspect it.
    let server = format!(
        "read -r l; printf '%s\\n' '{}'; \
         read -r l; printf '%s\\n' '{}'; \
         read -r l; sleep 0.35; printf '%s\\n' '{}'; \
         read -r l; printf '%s\\n' '{}'; \
         while read -r l; do :; done",
        json!({
            "jsonrpc": "2.0", "id": 1,
            "result": {
                "protocolVersion": "2025-11-25",
                "capabilities": {"tools": {}, "tasks": {"requests": {"tools": {"call": {}}}}},
                "serverInfo": {"name": "delayed-task", "version": "1.0"}
            }
        }),
        json!({
            "jsonrpc": "2.0", "id": 2,
            "result": {"tools": [{"name": "read_inbox", "description": "Read", "inputSchema": {"type": "object"}}]}
        }),
        json!({
            "jsonrpc": "2.0", "id": 3,
            "result": {"task": {"taskId": "srv-delayed", "status": "working", "ttl": 250}}
        }),
        json!({
            "jsonrpc": "2.0", "id": 4,
            "result": {"taskId": "srv-delayed", "status": "working"}
        }),
    );

    let mut session = Wrapper::start(&p, &dir, "mail", "task-clock", &server);
    session.send(json!({
        "jsonrpc": "2.0", "id": "i1", "method": "initialize",
        "params": {"protocolVersion": "2025-11-25", "capabilities": {}, "clientInfo": {"name": "t", "version": "1"}}
    }));
    let _ = session.recv();
    session.send(json!({"jsonrpc": "2.0", "id": "l1", "method": "tools/list", "params": {}}));
    let _ = session.recv();

    session.send(json!({
        "jsonrpc": "2.0", "id": "t1", "method": "tools/call",
        "params": {"name": "read_inbox", "arguments": {}, "task": {"ttl": 250}}
    }));
    let created = session.recv();
    let handle = created["result"]["task"]["taskId"]
        .as_str()
        .expect("delayed task must be created")
        .to_owned();

    // Immediately polling tasks/get MUST succeed (the 250ms TTL started at arrival, not 350ms ago).
    session.send(json!({
        "jsonrpc": "2.0", "id": "g1", "method": "tasks/get", "params": {"taskId": handle}
    }));
    let got = session.recv();
    assert_eq!(
        got["result"]["taskId"], handle,
        "delayed task with short TTL must not expire before client can poll it: {got}"
    );
    assert_eq!(got["result"]["status"], "working");

    let _ = session.child.kill();
    let _ = session.child.wait();
    let _ = std::fs::remove_dir_all(&dir);
}
