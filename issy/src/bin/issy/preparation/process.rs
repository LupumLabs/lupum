use std::{
    fmt,
    io::{self, Read},
    os::{fd::AsFd, unix::process::CommandExt},
    process::{Child, Command, ExitStatus, Stdio},
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
    time::{Duration, Instant},
};

use rustix::{
    fs::{OFlags, fcntl_getfl, fcntl_setfl},
    process::{Pid, Signal, WaitId, WaitIdOptions, kill_process_group, waitid},
};
use signal_hook::{
    SigId,
    consts::{SIGHUP, TERM_SIGNALS},
};

const OUTPUT_BYTES: usize = 64 * 1024;

#[derive(Debug)]
pub(crate) enum RunError {
    Io(io::Error),
    Cleanup(io::Error),
    Timeout,
    Cancelled,
    OutputLimit,
    Exit {
        status: ExitStatus,
        diagnostic: String,
    },
}

impl fmt::Display for RunError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(error) => write!(f, "process I/O: {error}"),
            Self::Cleanup(error) => write!(f, "process cleanup: {error}"),
            Self::Timeout => f.write_str("process deadline exceeded"),
            Self::Cancelled => f.write_str("preparation cancelled"),
            Self::OutputLimit => f.write_str("process diagnostic byte limit exceeded"),
            Self::Exit { status, diagnostic } => write!(f, "process {status}: {diagnostic}"),
        }
    }
}

impl std::error::Error for RunError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Io(error) | Self::Cleanup(error) => Some(error),
            _ => None,
        }
    }
}

pub(super) struct Cancellation {
    flag: Arc<AtomicBool>,
    default_signals: Arc<AtomicBool>,
    registrations: Vec<SigId>,
}

impl Cancellation {
    pub(super) fn register() -> io::Result<Self> {
        let mut cancellation = Self {
            flag: Arc::new(AtomicBool::new(false)),
            default_signals: Arc::new(AtomicBool::new(false)),
            registrations: Vec::new(),
        };
        for signal in TERM_SIGNALS.iter().chain([SIGHUP].iter()) {
            signal_hook::flag::register_conditional_default(
                *signal,
                cancellation.default_signals.clone(),
            )?;
            cancellation.registrations.push(signal_hook::flag::register(
                *signal,
                cancellation.flag.clone(),
            )?);
        }
        Ok(cancellation)
    }

    pub(super) fn flag(&self) -> &AtomicBool {
        &self.flag
    }

    pub(super) fn begin_publication(&self) {
        // Storage is gone. Interrupts during potentially blocking output use
        // the default disposition, leaving callers to reject partial output.
        self.default_signals.store(true, Ordering::SeqCst);
    }
}

impl Drop for Cancellation {
    fn drop(&mut self) {
        // signal-hook unregister does not restore dispositions. The CLI keeps
        // four default fallbacks until process exit, including error reporting.
        self.default_signals.store(true, Ordering::SeqCst);
        for registration in self.registrations.drain(..) {
            signal_hook::low_level::unregister(registration);
        }
    }
}

struct Running {
    child: Option<Child>,
    group: Pid,
}

impl Running {
    fn finish(&mut self) -> Result<ExitStatus, RunError> {
        // The leader remains waitable until after killpg, preventing PID reuse.
        if let Err(error) = kill_process_group(self.group, Signal::KILL) {
            let gone = error == rustix::io::Errno::SRCH;
            // Darwin returns EPERM for a group containing only zombies. These
            // operator-selected processes must retain our credentials and group.
            #[cfg(target_os = "macos")]
            let gone = gone
                || (error == rustix::io::Errno::PERM
                    && waitid(
                        WaitId::Pid(self.group),
                        WaitIdOptions::EXITED | WaitIdOptions::NOHANG | WaitIdOptions::NOWAIT,
                    )
                    .map_err(|error| RunError::Cleanup(error.into()))?
                    .is_some());
            if !gone {
                return Err(RunError::Cleanup(error.into()));
            }
        }
        let child = self.child.as_mut().expect("running child");
        let status = child.wait().map_err(RunError::Cleanup)?;
        self.child = None;
        Ok(status)
    }
}

impl Drop for Running {
    fn drop(&mut self) {
        if self.child.is_some() {
            let _ = self.finish();
        }
    }
}

fn nonblocking(pipe: &impl AsFd) -> io::Result<()> {
    let flags = fcntl_getfl(pipe)?;
    fcntl_setfl(pipe, flags | OFlags::NONBLOCK)?;
    Ok(())
}

fn drain(pipe: &mut impl Read, output: &mut Vec<u8>) -> Result<bool, RunError> {
    let mut buffer = [0; 8192];
    match pipe.read(&mut buffer) {
        Ok(0) => Ok(true),
        Ok(count) => {
            if output.len() + count > OUTPUT_BYTES {
                return Err(RunError::OutputLimit);
            }
            output.extend_from_slice(&buffer[..count]);
            Ok(false)
        }
        Err(error)
            if matches!(
                error.kind(),
                io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
            ) =>
        {
            Ok(false)
        }
        Err(error) => Err(RunError::Io(error)),
    }
}

pub(super) fn run(
    command: &mut Command,
    cancelled: &AtomicBool,
    timeout: Duration,
) -> Result<Vec<u8>, RunError> {
    if cancelled.load(Ordering::Relaxed) {
        return Err(RunError::Cancelled);
    }
    let start = Instant::now();
    let child = command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .process_group(0)
        .spawn()
        .map_err(RunError::Io)?;
    let group = Pid::from_raw(child.id().try_into().expect("child PID fits i32"))
        .expect("child PID is positive");
    let mut running = Running {
        child: Some(child),
        group,
    };
    let child = running.child.as_mut().expect("running child");
    let mut stdout = child.stdout.take().expect("piped stdout");
    let mut stderr = child.stderr.take().expect("piped stderr");
    let result = (|| {
        nonblocking(&stdout).map_err(RunError::Io)?;
        nonblocking(&stderr).map_err(RunError::Io)?;
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let (mut out_done, mut err_done) = (false, false);
        let mut status = None;
        loop {
            if cancelled.load(Ordering::Relaxed) {
                return Err(RunError::Cancelled);
            }
            if start.elapsed() >= timeout {
                return Err(RunError::Timeout);
            }
            if !out_done {
                out_done = drain(&mut stdout, &mut out)?;
            }
            if !err_done {
                err_done = drain(&mut stderr, &mut err)?;
            }
            if status.is_none() {
                match waitid(
                    WaitId::Pid(group),
                    WaitIdOptions::EXITED | WaitIdOptions::NOHANG | WaitIdOptions::NOWAIT,
                ) {
                    Ok(Some(_)) => status = Some(running.finish()?),
                    Ok(None) => (),
                    Err(error) if error == rustix::io::Errno::INTR => (),
                    Err(error) => return Err(RunError::Io(error.into())),
                }
            }
            if let Some(status) = status.filter(|_| out_done && err_done) {
                if status.success() {
                    return Ok(out);
                }
                let diagnostic = String::from_utf8_lossy(if err.is_empty() { &out } else { &err });
                let diagnostic = diagnostic
                    .chars()
                    .take(2048)
                    .flat_map(char::escape_debug)
                    .collect();
                return Err(RunError::Exit { status, diagnostic });
            }
            std::thread::sleep(Duration::from_millis(5));
        }
    })();
    if running.child.is_some() {
        running.finish()?;
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    fn shell(script: &str) -> Command {
        let mut command = Command::new("/bin/sh");
        command.args(["-c", script]);
        command
    }

    #[test]
    fn statuses_and_output_are_distinct() {
        let flag = AtomicBool::new(false);
        let timeout = Duration::from_secs(3);
        assert_eq!(
            run(&mut shell("printf ready"), &flag, timeout).unwrap(),
            b"ready"
        );
        assert!(matches!(
            run(&mut shell("echo failed >&2; exit 42"), &flag, timeout),
            Err(RunError::Exit { .. })
        ));
        assert!(matches!(
            run(&mut shell("kill -KILL $$"), &flag, timeout),
            Err(RunError::Exit { .. })
        ));
    }

    #[test]
    fn resource_limits_and_cancellation() {
        let flag = AtomicBool::new(false);
        assert!(matches!(
            run(
                &mut shell("while :; do printf 'abcdefghij'; done"),
                &flag,
                Duration::from_secs(3)
            ),
            Err(RunError::OutputLimit)
        ));
        let result = run(
            &mut shell("while :; do printf 'abcdefghij' >&2; done"),
            &flag,
            Duration::from_secs(3),
        );
        assert!(matches!(result, Err(RunError::OutputLimit)), "{result:?}");
        assert!(matches!(
            run(&mut shell("sleep 20"), &flag, Duration::from_millis(50)),
            Err(RunError::Timeout)
        ));
        flag.store(true, Ordering::Relaxed);
        assert!(matches!(
            run(&mut shell("exit 0"), &flag, Duration::from_secs(3)),
            Err(RunError::Cancelled)
        ));
        flag.store(false, Ordering::Relaxed);
        std::thread::scope(|scope| {
            scope.spawn(|| {
                std::thread::sleep(Duration::from_millis(50));
                flag.store(true, Ordering::Relaxed);
            });
            assert!(matches!(
                run(&mut shell("sleep 20"), &flag, Duration::from_secs(3)),
                Err(RunError::Cancelled)
            ));
        });
    }

    #[test]
    fn exited_leader_cannot_leave_pipe_holders_running() {
        let start = Instant::now();
        assert!(
            run(
                &mut shell("sleep 20 & exit 0"),
                &AtomicBool::new(false),
                Duration::from_secs(3)
            )
            .is_ok()
        );
        assert!(start.elapsed() < Duration::from_secs(3));
    }
}
