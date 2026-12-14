//! Running external tools with a deadline and bounded capture.
//!
//! Each tool runs in its own process group. At the deadline the whole group
//! is killed, so no descendant keeps running after a timeout is reported.
//! Output collection is held to the same deadline: a descendant that keeps
//! a pipe open after the tool exits fails the run, and its group is killed.
//! The checkers in use do not daemonize; a descendant that closes its pipes
//! and outlives a successful tool is not tracked.

use std::io::{Read, Write};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock, mpsc};
use std::thread;
use std::time::{Duration, Instant};

/// Largest captured stream, in bytes. Further output is drained and dropped.
const CAPTURE: usize = 64 << 20;

/// What a finished process printed.
pub struct Captured {
    /// How it exited.
    pub status: ExitStatus,
    /// Its standard output, up to the capture bound.
    pub stdout: Vec<u8>,
    /// Its standard error, up to the capture bound.
    pub stderr: Vec<u8>,
}

impl Captured {
    /// Both streams as text, stdout first.
    pub fn text(&self) -> String {
        let mut text = String::from_utf8_lossy(&self.stdout).into_owned();
        text.push_str(&String::from_utf8_lossy(&self.stderr));
        text
    }
}

fn drain(mut stream: impl Read + Send + 'static) -> mpsc::Receiver<std::io::Result<Vec<u8>>> {
    let (send, receive) = mpsc::channel();
    thread::spawn(move || {
        let mut kept = Vec::new();
        let mut buffer = [0; 1 << 16];
        let result = loop {
            match stream.read(&mut buffer) {
                Ok(0) => break Ok(kept),
                Ok(read) => {
                    let room = CAPTURE.saturating_sub(kept.len());
                    kept.extend_from_slice(&buffer[..read.min(room)]);
                }
                Err(error) => break Err(error),
            }
        };
        let _ = send.send(result);
    });
    receive
}

/// Kills the child's process group, or the child alone where groups are
/// unavailable. Idempotent: a group that is already gone is not an error.
fn kill_group(child: &mut Child) {
    #[cfg(unix)]
    {
        let group = format!("-{}", child.id());
        let _ = Command::new("kill")
            .args(["-KILL", "--", &group])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
    let _ = child.kill();
}

/// Runs `command` to completion or until `timeout`, feeding `input` on stdin.
/// A run past its deadline, including one whose output stays open past it,
/// is killed with its process group and reported as an error.
/// Set by SIGINT, SIGTERM, or SIGHUP once [`install_cancellation`] has run.
static CANCELLED: OnceLock<Arc<AtomicUsize>> = OnceLock::new();

/// Turns termination signals into a flag the runner polls, so a cancelled
/// `merci` stops its checker's whole process group before exiting.
pub fn install_cancellation() -> Result<(), String> {
    let flag = CANCELLED.get_or_init(|| Arc::new(AtomicUsize::new(0)));
    for signal in [
        signal_hook::consts::SIGINT,
        signal_hook::consts::SIGTERM,
        #[cfg(unix)]
        signal_hook::consts::SIGHUP,
    ] {
        let value = usize::try_from(signal).map_err(|_| "signal number".to_owned())?;
        signal_hook::flag::register_usize(signal, Arc::clone(flag), value)
            .map_err(|error| format!("cannot handle signal {signal}: {error}"))?;
    }
    Ok(())
}

fn global_cancel() -> &'static AtomicUsize {
    static NEVER: AtomicUsize = AtomicUsize::new(0);
    CANCELLED.get().map_or(&NEVER, |flag| flag.as_ref())
}

/// Runs `command` to completion within `timeout`, feeding it `input`, and
/// captures both streams. A cancellation signal stops it like a timeout.
///
/// # Errors
///
/// When the tool cannot start, outlives the deadline, or is cancelled.
pub fn run(
    command: &mut Command,
    input: Option<Vec<u8>>,
    timeout: Duration,
) -> Result<Captured, String> {
    run_cancellable(command, input, timeout, global_cancel())
}

/// [`run`], stopping early with the process group killed once `cancel` is
/// non-zero.
fn run_cancellable(
    command: &mut Command,
    input: Option<Vec<u8>>,
    timeout: Duration,
    cancel: &AtomicUsize,
) -> Result<Captured, String> {
    let cancelled = || cancel.load(Ordering::SeqCst);
    if cancelled() != 0 {
        return Err("cancelled".into());
    }
    let program = format!("{:?}", command.get_program());
    #[cfg(unix)]
    std::os::unix::process::CommandExt::process_group(command, 0);
    let mut child = command
        .stdin(if input.is_some() {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|error| format!("cannot start {program}: {error}"))?;
    if let Some(bytes) = input {
        // Detached: a tool may exit without reading its input, and the write
        // then fails with a broken pipe. The tool's status decides.
        let mut stdin = child.stdin.take().expect("piped stdin");
        thread::spawn(move || {
            let _ = stdin.write_all(&bytes);
        });
    }
    let stdout = drain(child.stdout.take().expect("piped stdout"));
    let stderr = drain(child.stderr.take().expect("piped stderr"));
    let deadline = Instant::now() + timeout;
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status,
            Ok(None) if cancelled() != 0 => {
                kill_group(&mut child);
                let _ = child.wait();
                return Err(format!("{program} was cancelled by signal {}", cancelled()));
            }
            Ok(None) if Instant::now() >= deadline => {
                kill_group(&mut child);
                let _ = child.wait();
                return Err(format!(
                    "{program} exceeded {} s and was stopped",
                    timeout.as_secs()
                ));
            }
            Ok(None) => thread::sleep(Duration::from_millis(25)),
            Err(error) => {
                kill_group(&mut child);
                return Err(format!("waiting for {program}: {error}"));
            }
        }
    };
    // The tool is reaped, so its group may be gone and its number reusable.
    // Kill the group only if output stays open: then a member still holds a
    // pipe, the group exists, and its number cannot have been reused.
    let mut collect = |receive: mpsc::Receiver<std::io::Result<Vec<u8>>>| {
        let result = loop {
            let wait = deadline
                .saturating_duration_since(Instant::now())
                .min(Duration::from_millis(100));
            match receive.recv_timeout(wait) {
                Ok(result) => break result,
                Err(mpsc::RecvTimeoutError::Timeout)
                    if Instant::now() < deadline && cancelled() == 0 => {}
                Err(_) => {
                    kill_group(&mut child);
                    return Err(format!(
                        "{program}: a descendant kept output open past the deadline or a cancellation"
                    ));
                }
            }
        };
        result.map_err(|error| format!("{program}: {error}"))
    };
    let stdout = collect(stdout)?;
    let stderr = collect(stderr)?;
    Ok(Captured {
        status,
        stdout,
        stderr,
    })
}

/// Runs `command` and returns its stdout, failing on a non-zero exit.
pub fn output(command: &mut Command, timeout: Duration) -> Result<String, String> {
    let captured = run(command, None, timeout)?;
    if !captured.status.success() {
        return Err(format!(
            "{:?} exited with {}: {}",
            command.get_program(),
            captured.status,
            String::from_utf8_lossy(&captured.stderr).trim()
        ));
    }
    String::from_utf8(captured.stdout).map_err(|_| "tool output is not UTF-8".into())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_descendant_holding_the_output_fails_the_run_at_the_deadline() {
        let started = Instant::now();
        let error = run(
            Command::new("sh").args(["-c", "sleep 30 & echo done"]),
            None,
            Duration::from_millis(500),
        )
        .err()
        .unwrap();
        assert!(error.contains("kept output open"), "{error}");
        assert!(
            started.elapsed() < Duration::from_secs(10),
            "{:?}",
            started.elapsed()
        );
    }

    #[test]
    fn a_descendant_that_releases_its_output_does_not_fail_the_run() {
        let captured = run(
            Command::new("sh").args(["-c", "sleep 1 >/dev/null 2>&1 & echo done"]),
            None,
            Duration::from_secs(20),
        )
        .unwrap();
        assert_eq!(String::from_utf8_lossy(&captured.stdout).trim(), "done");
    }

    #[test]
    fn a_run_past_its_deadline_is_stopped_with_its_descendants() {
        let started = Instant::now();
        let error = run(
            Command::new("sh").args(["-c", "sleep 30 & sleep 30"]),
            None,
            Duration::from_millis(300),
        )
        .err()
        .unwrap();
        assert!(error.contains("exceeded"), "{error}");
        assert!(
            started.elapsed() < Duration::from_secs(10),
            "{:?}",
            started.elapsed()
        );
    }

    #[test]
    fn a_cancelled_run_stops_promptly_with_its_group() {
        let cancel = Arc::new(AtomicUsize::new(0));
        let trigger = Arc::clone(&cancel);
        let setter = thread::spawn(move || {
            thread::sleep(Duration::from_millis(300));
            trigger.store(2, Ordering::SeqCst);
        });
        let started = Instant::now();
        let error = run_cancellable(
            Command::new("sh").args(["-c", "sleep 30 & sleep 30"]),
            None,
            Duration::from_secs(60),
            &cancel,
        )
        .err()
        .unwrap();
        setter.join().unwrap();
        assert!(error.contains("cancelled by signal 2"), "{error}");
        assert!(
            started.elapsed() < Duration::from_secs(10),
            "{:?}",
            started.elapsed()
        );
        assert!(
            run_cancellable(
                &mut Command::new("true"),
                None,
                Duration::from_secs(5),
                &cancel
            )
            .is_err()
        );
    }

    #[test]
    fn input_reaches_the_tool_and_status_is_kept() {
        let captured = run(
            Command::new("sh").args(["-c", "cat; exit 3"]),
            Some(b"abc".to_vec()),
            Duration::from_secs(20),
        )
        .unwrap();
        assert_eq!(captured.stdout, b"abc");
        assert_eq!(captured.status.code(), Some(3));
    }
}
