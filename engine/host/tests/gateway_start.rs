//! The real `lupum` program, started twice on one port and one data folder.

use std::io::{BufRead, BufReader, Read};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::time::{Duration, Instant};

use serde_json::json;

/// Bounds a wait that would otherwise never end. No test waits this long when it passes.
const DEADLINE: Duration = Duration::from_secs(60);
const LOOPBACK: &str = "127.0.0.1:";

/// A running program and the lines it prints. Killed and reaped on drop.
struct Program {
    child: Child,
    lines: Receiver<String>,
}

impl Program {
    /// Starts `lupum` with none of the caller's environment.
    fn start(args: &[&str], envs: &[(&str, &str)]) -> Self {
        let mut child = Command::new(env!("CARGO_BIN_EXE_lupum"))
            .args(args)
            .env_clear()
            .envs(envs.iter().copied())
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let (sender, lines) = channel();
        forward(child.stdout.take().unwrap(), sender.clone());
        forward(child.stderr.take().unwrap(), sender);
        Self { child, lines }
    }

    /// Waits until the gateway says where it listens, and returns that port.
    fn port(&self) -> u16 {
        let deadline = Instant::now() + DEADLINE;
        let mut seen = String::new();
        loop {
            let left = deadline.saturating_duration_since(Instant::now());
            let Ok(line) = self.lines.recv_timeout(left) else {
                panic!("gateway did not start:\n{seen}");
            };
            if line.contains("listening")
                && let Some((_, rest)) = line.split_once(LOOPBACK)
            {
                let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
                return digits.parse().unwrap();
            }
            seen.push_str(&line);
            seen.push('\n');
        }
    }

    /// Waits for the program to end by itself, and returns its status and what it printed.
    fn finish(mut self) -> (ExitStatus, String) {
        let deadline = Instant::now() + DEADLINE;
        let mut seen = String::new();
        // Both pipes close when the program ends, which ends this loop.
        loop {
            let left = deadline.saturating_duration_since(Instant::now());
            match self.lines.recv_timeout(left) {
                Ok(line) => {
                    seen.push_str(&line);
                    seen.push('\n');
                }
                Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => break,
                Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
                    panic!("program still runs:\n{seen}")
                }
            }
        }
        (self.child.wait().unwrap(), seen)
    }
}

impl Drop for Program {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Sends each line of `pipe` on, and keeps reading when nobody listens so that the program never
/// blocks on a full pipe.
fn forward(pipe: impl Read + Send + 'static, sender: Sender<String>) {
    std::thread::spawn(move || {
        for line in BufReader::new(pipe).lines().map_while(Result::ok) {
            let _ = sender.send(line);
        }
    });
}

/// A scratch folder, removed on drop. Declare it before the programs that use it.
struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("lupum-start-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn path(&self, name: &str) -> String {
        Path::join(&self.0, name).to_str().unwrap().to_owned()
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Sends one chat to the gateway on `port` and returns the status and body.
async fn chat(port: u16) -> (u16, String) {
    let client = reqwest::Client::builder()
        .no_proxy()
        .timeout(DEADLINE)
        .build()
        .unwrap();
    let body = json!({ "model": "auto", "messages": [{ "role": "user", "content": "hello" }] });
    let resp = client
        .post(format!("http://{LOOPBACK}{port}/v1/chat/completions"))
        .header("content-type", "application/json")
        .body(body.to_string())
        .send()
        .await
        .unwrap();
    (resp.status().as_u16(), resp.text().await.unwrap())
}

/// Starts a gateway with `start`, then a second on the same port and data folder. The second must
/// fail on the port, and the first must still answer.
async fn second_start_leaves_the_first_running(start: impl Fn(&str) -> Program) {
    let first = start(&format!("{LOOPBACK}0"));
    let port = first.port();
    let (status, body) = chat(port).await;
    assert_eq!(status, 200, "{body}");

    let (exit, output) = start(&format!("{LOOPBACK}{port}")).finish();
    assert!(!exit.success(), "{output}");
    assert!(output.contains("in use"), "{output}");

    let (status, body) = chat(port).await;
    assert_eq!(status, 200, "{body}");
}

#[tokio::test]
async fn failed_second_serve_keeps_the_running_gateway() {
    let scratch = Scratch::new("serve");
    let config = scratch.path("gateway.json");
    let spec = json!({
        "storage": { "kind": "file_wal", "dir": scratch.path("wal") },
        "providers": [{ "kind": "local", "name": "local" }],
        "routes": [{ "route_id": "local-fast", "provider": "local", "model": "local-v1" }],
    });
    std::fs::write(&config, spec.to_string()).unwrap();

    second_start_leaves_the_first_running(|bind| {
        Program::start(&[], &[("LUPUM_BIND", bind), ("LUPUM_CONFIG", &config)])
    })
    .await;
}

#[tokio::test]
async fn failed_second_proxy_keeps_the_running_gateway() {
    let scratch = Scratch::new("proxy");
    let wal = scratch.path("wal");

    second_start_leaves_the_first_running(|bind| {
        Program::start(
            &["proxy", "--local", "--bind", bind, "--wal-dir", &wal],
            &[],
        )
    })
    .await;
}
