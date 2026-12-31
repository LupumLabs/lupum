//! Runtime: the process shell around the sans-I/O [`Firewall`].
//!
//! Thread layout:
//! - `client-in` and `server-in` read bounded lines into one bounded event queue, so a peer
//!   that writes faster than the firewall decides is pushed back through its pipe;
//! - the event loop (the calling thread) owns the firewall, the ledger, and the receipt log,
//!   so decisions are serialized without a lock;
//! - `client-out` (owns stdout) and `server-out` (owns the child's stdin) each write whole
//!   lines from a bounded outbox, so frames never interleave. A peer that accepts no byte for
//!   the stall timeout while output waits fails the session, noticed even when nothing else
//!   happens; a sink that breaks reports it at once.
//!
//! Startup: the trail the firewall starts from (the policy floor) is appended to the ledger
//! before any traffic. Content below the floor raises nothing locally, so siblings would
//! otherwise never learn what this wrapper's sources may hold.
//!
//! Ordering per event: catch up the ledger (before client lines and before draining deferred
//! calls), decide, append any rise to the ledger and absorb what the append read from sibling
//! wrappers, write receipts, then queue frames. A frame that reveals content is therefore never
//! written before its label is durable; if the ledger cannot be written the runtime stops.
//!
//! Shutdown: client EOF closes the child's stdin and drains its output for a grace period.
//! Server EOF, or a server that stops reading, first stops the server (unsent frames are
//! discarded and the child's whole process group killed once any grace passes), then answers
//! every pending client request, so nothing reported failed can run afterwards. Each writer then gets a bounded time
//! to drain; an undelivered final answer fails the run. No peer can hold the process open.

use std::{
    collections::VecDeque,
    ffi::OsString,
    fs::File,
    io::{self, BufRead, BufReader, BufWriter, Read, Seek, SeekFrom, Write},
    path::{Path, PathBuf},
    process::{Child, Command, ExitStatus, Stdio},
    sync::{
        Arc, Condvar, Mutex, MutexGuard, PoisonError,
        atomic::{AtomicU64, Ordering},
        mpsc::{self, Receiver, RecvTimeoutError, SyncSender},
    },
    thread::{self, JoinHandle},
    time::{Duration, Instant},
};

use core::fmt;

use serde_json::{Value, json};
use wolves::Spoor;

#[cfg(unix)]
use crate::daemon::DaemonLedger;
use crate::{
    canon::{Digest, canonical_bytes},
    daemon::{is_valid_session_name, open_regular_nofollow},
    firewall::{Effects, Firewall, MAX_CURSOR_BYTES},
    frame::{FrameKind, FrameLimits, Inbound, RequestId, read_line, recover_id},
    ledger::{CatchUp, Ledger, LedgerError},
    policy::{Policy, SourceRegistry},
    release::fill_os_random,
    roster::definition_digest,
};

/// Environment variable naming the agent session whose ledger wrappers share.
pub const SESSION_ENV: &str = "WOLFGANG_SESSION";
/// Default for [`Options::stall_timeout`].
pub const DEFAULT_STALL_TIMEOUT: Duration = Duration::from_secs(30);
/// Events queued from both readers before they stop reading their pipes.
const EVENT_QUEUE: usize = 32;
/// Frames an outbox holds before its sender waits.
const OUTBOX_FRAMES: usize = 256;
/// Bytes an outbox holds before its sender waits; a frame is always admitted when it is empty.
const OUTBOX_BYTES: usize = 4 << 20;
/// Time a child gets to exit after its stdin closes.
const CHILD_GRACE: Duration = Duration::from_secs(2);
/// Bytes kept from an oversized line, from its first non-whitespace byte, to settle what it
/// answered.
const OVERSIZED_HEAD: usize = 4096;

/// How to run one wrapped server.
#[derive(Debug)]
pub struct Options {
    /// Compiled policy.
    pub policy: Policy,
    /// Directory holding session ledgers; `None` keeps the trail in this process only (unless
    /// [`Options::ledger_socket`] is set).
    pub ledger_dir: Option<PathBuf>,
    /// Unix socket path of an isolated `wolfgang-mcp ledger-daemon`; mutually exclusive with
    /// [`Options::ledger_dir`].
    pub ledger_socket: Option<PathBuf>,
    /// Session identity; defaults to [`SESSION_ENV`], then (on Unix) to the parent process id.
    pub session: Option<String>,
    /// Append-only receipt log.
    pub receipts: Option<PathBuf>,
    /// How long a peer may accept no bytes while output waits, or an internal `tools/list`
    /// refresh chain may go unanswered, before expiring.
    pub stall_timeout: Duration,
    /// Server command and arguments.
    pub command: Vec<OsString>,
}

/// One side of the relay.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Peer {
    /// The MCP client on this process's stdio.
    Client,
    /// The wrapped server.
    Server,
}

impl fmt::Display for Peer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Client => "client",
            Self::Server => "server",
        })
    }
}

/// Why the runtime stopped abnormally.
#[derive(Debug)]
pub enum RuntimeError {
    /// No server command was given.
    NoCommand,
    /// The server could not be started.
    Spawn(io::Error),
    /// A relay thread could not be started.
    Threads(io::Error),
    /// The firewall rejected its policy's grant or inspection settings.
    Firewall(beowulf::EnforcerConfigError),
    /// The ledger could not be opened, read, or written; the session cannot stay sound.
    Ledger(LedgerError),
    /// The receipt log could not be written, or its end could not be verified.
    Receipts(io::Error),
    /// Operating system CSPRNG bytes could not be read for session secrets.
    Randomness(io::Error),
    /// Both `ledger_dir` and `ledger_socket` were supplied.
    ConflictingLedger,
    /// `ledger_socket` was requested on a platform without Unix domain sockets.
    UnsupportedLedgerSocket,
    /// The session name is not `[A-Za-z0-9_.-]{1,64}`.
    InvalidSession,
    /// No session was given and this platform has no parent-process fallback.
    NoSession,
    /// A peer left its output unread past the stall timeout.
    Stalled(Peer),
    /// A peer closed its input while the session still had output for it.
    Disconnected(Peer),
    /// The server's process group could not be stopped, so what it started may still run.
    /// This outranks any other failure, which is kept as `after`.
    Containment {
        /// Why the group could not be stopped.
        error: io::Error,
        /// The failure that was ending the session when the stop was attempted.
        after: Option<Box<RuntimeError>>,
    },
}

impl fmt::Display for RuntimeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoCommand => f.write_str("no server command given after --"),
            Self::Spawn(e) => write!(f, "could not start the server: {e}"),
            Self::Threads(e) => write!(f, "could not start a relay thread: {e}"),
            Self::Firewall(e) => write!(f, "policy rejected: {e}"),
            Self::Ledger(e) => write!(f, "{e}"),
            Self::Receipts(e) => write!(f, "receipt log failed: {e}"),
            Self::Randomness(e) => write!(f, "could not read OS randomness: {e}"),
            Self::ConflictingLedger => {
                f.write_str("pass either --ledger or --ledger-socket, not both")
            }
            Self::UnsupportedLedgerSocket => {
                f.write_str("--ledger-socket requires Unix domain sockets")
            }
            Self::InvalidSession => {
                f.write_str("session must be 1..=64 bytes of [A-Za-z0-9_.-] (not . or ..)")
            }
            Self::NoSession => write!(f, "no session given: pass --session or set {SESSION_ENV}"),
            Self::Stalled(peer) => write!(f, "the {peer} stopped reading its input"),
            Self::Disconnected(peer) => write!(f, "the {peer} closed its input"),
            Self::Containment { error, after } => {
                write!(f, "could not stop what the server started: {error}")?;
                match after {
                    Some(after) => write!(f, " (while ending the session: {after})"),
                    None => Ok(()),
                }
            }
        }
    }
}

impl core::error::Error for RuntimeError {}

enum Event {
    Client(Line),
    Server(Line),
    /// A writer's sink failed; nothing more reaches that peer.
    Broken(Peer),
}

enum Line {
    Bytes(Vec<u8>),
    /// The line exceeded the limit; its head is kept to settle what it answered.
    TooLong(Vec<u8>),
    Eof,
}

/// Runs the firewall around the server until either side closes; returns the child's status.
pub fn run(options: Options) -> Result<ExitStatus, RuntimeError> {
    let (program, arguments) = options
        .command
        .split_first()
        .ok_or(RuntimeError::NoCommand)?;
    let max_line = options.policy.limits().frame.max_bytes;
    let mut ledger = match (&options.ledger_dir, &options.ledger_socket) {
        (Some(_), Some(_)) => return Err(RuntimeError::ConflictingLedger),
        (Some(dir), None) => {
            let session = session_name(options.session.as_deref())?;
            std::fs::create_dir_all(dir).map_err(|e| RuntimeError::Ledger(e.into()))?;
            let path = dir.join(format!("{session}.spoor.jsonl"));
            Some(LedgerBackend::File(
                Ledger::open(&path).map_err(RuntimeError::Ledger)?,
            ))
        }
        (None, Some(socket)) => {
            let session = session_name(options.session.as_deref())?;
            #[cfg(unix)]
            {
                Some(LedgerBackend::Daemon(
                    DaemonLedger::connect(socket, session).map_err(RuntimeError::Ledger)?,
                ))
            }
            #[cfg(not(unix))]
            {
                let _ = (socket, session);
                return Err(RuntimeError::UnsupportedLedgerSocket);
            }
        }
        (None, None) => None,
    };
    let receipts = match &options.receipts {
        Some(path) => Some(ReceiptLog::open(path).map_err(RuntimeError::Receipts)?),
        None => None,
    };
    let (session_nonce, seed) = session_secrets().map_err(RuntimeError::Randomness)?;
    let mut firewall = Firewall::new(options.policy, session_nonce)
        .map_err(RuntimeError::Firewall)?
        .with_release_seed(seed);
    if let Some(ledger) = ledger.as_mut() {
        let start = firewall.spoor();
        let caught = if start == Spoor::PRISTINE {
            ledger.catch_up(firewall.policy().sources())
        } else {
            ledger.append(start, firewall.policy().sources())
        };
        absorb(&mut firewall, caught.map_err(RuntimeError::Ledger)?);
    }

    let mut command = Command::new(program);
    command
        .args(arguments)
        .env_remove(SESSION_ENV)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit());
    let mut server = Server::spawn(command).map_err(RuntimeError::Spawn)?;
    let pipes = (server.child.stdin.take(), server.child.stdout.take());
    let (Some(child_stdin), Some(child_stdout)) = pipes else {
        let _ = server.stop(Duration::ZERO);
        return Err(RuntimeError::Spawn(io::Error::other("child pipes missing")));
    };
    let (events, inbox) = mpsc::sync_channel(EVENT_QUEUE);
    // A writer made before a later step fails is closed when dropped, so its thread ends.
    let started = (|| {
        spawn_reader(
            "client-in",
            io::stdin(),
            max_line,
            events.clone(),
            Event::Client,
        )?;
        spawn_reader(
            "server-in",
            child_stdout,
            max_line,
            events.clone(),
            Event::Server,
        )?;
        let to_server = Writer::spawn(
            "server-out",
            child_stdin,
            Some((events.clone(), Peer::Server)),
        )?;
        let to_client = Writer::spawn("client-out", io::stdout(), Some((events, Peer::Client)))?;
        Ok((to_client, to_server))
    })();
    let (to_client, to_server) = match started {
        Ok(writers) => writers,
        Err(e) => {
            let contained = server.stop(Duration::ZERO);
            return conclude(Err(RuntimeError::Threads(e)), contained);
        }
    };

    let mut relay = Relay {
        firewall,
        ledger,
        receipts,
        to_client,
        to_server: Some(to_server),
        closing: Vec::new(),
        server,
        stall: options.stall_timeout,
    };
    let outcome = relay.serve(&inbox);
    // A writer reporting a broken sink must not wait on a queue nobody reads; drain outcomes
    // are read from the writers themselves.
    drop(inbox);
    let Relay {
        to_client,
        to_server,
        mut closing,
        mut server,
        stall,
        ..
    } = relay;
    if let Some(writer) = to_server {
        writer.close();
        closing.push(writer);
    }
    // Stop the server first: one that stopped reading its stdin is killed here, which frees
    // any writer blocked on that pipe.
    let contained = server.stop(CHILD_GRACE);
    for writer in closing {
        let _ = writer.finish(CHILD_GRACE);
    }
    // Frames decided on reach a client that still reads; one that does not gets no more time.
    let client_grace = match outcome {
        Err(RuntimeError::Stalled(Peer::Client) | RuntimeError::Disconnected(Peer::Client)) => {
            Duration::ZERO
        }
        _ => stall,
    };
    let drained = to_client.finish(client_grace);
    conclude(outcome, contained)?;
    match drained {
        Drained::Delivered => server.status().map_err(RuntimeError::Spawn),
        Drained::Broken => Err(RuntimeError::Disconnected(Peer::Client)),
        Drained::TimedOut => Err(RuntimeError::Stalled(Peer::Client)),
    }
}

/// The session's result once the server was stopped: a failure to stop it outranks any other,
/// which it keeps, since the operator must learn that the server's processes may still run.
fn conclude<T>(
    outcome: Result<T, RuntimeError>,
    contained: io::Result<()>,
) -> Result<T, RuntimeError> {
    match (outcome, contained) {
        (outcome, Ok(())) => outcome,
        (Err(RuntimeError::Containment { error, after }), Err(_)) => {
            Err(RuntimeError::Containment { error, after })
        }
        (outcome, Err(error)) => Err(RuntimeError::Containment {
            error,
            after: outcome.err().map(Box::new),
        }),
    }
}

enum LedgerBackend {
    File(Ledger),
    #[cfg(unix)]
    Daemon(DaemonLedger),
}

impl LedgerBackend {
    fn catch_up(&mut self, registry: &SourceRegistry) -> Result<CatchUp, LedgerError> {
        match self {
            Self::File(ledger) => ledger.catch_up(registry),
            #[cfg(unix)]
            Self::Daemon(ledger) => ledger.catch_up(registry),
        }
    }

    fn append(&mut self, spoor: Spoor, registry: &SourceRegistry) -> Result<CatchUp, LedgerError> {
        match self {
            Self::File(ledger) => ledger.append(spoor, registry),
            #[cfg(unix)]
            Self::Daemon(ledger) => ledger.append(spoor, registry),
        }
    }
}

/// The event loop's state: the firewall, the child, and everything decisions are written to.
struct Relay {
    firewall: Firewall,
    ledger: Option<LedgerBackend>,
    receipts: Option<ReceiptLog>,
    to_client: Writer,
    /// `None` once the child's stdin is closed or abandoned.
    to_server: Option<Writer>,
    /// Writers closed during the session, finished (with a bound) at shutdown.
    closing: Vec<Writer>,
    server: Server,
    stall: Duration,
}

impl Relay {
    fn catch_up_ledger(&mut self) -> Result<(), RuntimeError> {
        if let Some(ledger) = self.ledger.as_mut() {
            let caught = ledger
                .catch_up(self.firewall.policy().sources())
                .map_err(RuntimeError::Ledger)?;
            absorb(&mut self.firewall, caught);
        }
        Ok(())
    }

    fn drain_ready_deferred(&mut self) -> Result<(), RuntimeError> {
        while self.to_server.is_some() && self.firewall.has_ready_deferred_calls() {
            self.catch_up_ledger()?;
            let step = self.firewall.drain_deferred();
            self.deliver(step)?;
        }
        Ok(())
    }

    fn serve(&mut self, inbox: &Receiver<Event>) -> Result<(), RuntimeError> {
        let session_start = Instant::now();
        let tick = check_interval(self.stall);
        let mut client_closed: Option<Instant> = None;
        let mut refresh_deadline: Option<(u64, Instant)> = None;
        loop {
            let now_ms = u64::try_from(session_start.elapsed().as_millis()).unwrap_or(u64::MAX);
            let expired_tasks = self.firewall.expire_tasks_at(now_ms);
            if !expired_tasks.receipts.is_empty() {
                self.deliver(expired_tasks)?;
            }
            let mut wait = match client_closed {
                None => tick,
                Some(at) => match CHILD_GRACE.checked_sub(at.elapsed()) {
                    Some(left) => left.min(tick),
                    None => return Ok(()),
                },
            };
            if let Some((_, deadline)) = refresh_deadline {
                wait = wait.min(deadline.saturating_duration_since(Instant::now()));
            }
            if let Some(remaining_ms) = self.firewall.next_task_expiry_ms() {
                wait = wait.min(Duration::from_millis(remaining_ms));
            }
            let event = match inbox.recv_timeout(wait) {
                Ok(event) => Some(event),
                Err(RecvTimeoutError::Timeout) => None,
                Err(RecvTimeoutError::Disconnected) => return Ok(()),
            };
            // Refresh the monotonic task clock AFTER the blocking receive and BEFORE dispatching
            // the event so a newly arriving task's TTL deadline is measured from arrival time.
            let after_recv_ms =
                u64::try_from(session_start.elapsed().as_millis()).unwrap_or(u64::MAX);
            let expired_after_recv = self.firewall.expire_tasks_at(after_recv_ms);
            if !expired_after_recv.receipts.is_empty() {
                self.deliver(expired_after_recv)?;
            }
            // A peer that stopped reading is noticed even when nothing else happens.
            if self
                .to_server
                .as_ref()
                .is_some_and(|w| w.stalled(self.stall))
            {
                return self.abandon_server(RuntimeError::Stalled(Peer::Server));
            }
            if self.to_client.stalled(self.stall) {
                return Err(RuntimeError::Stalled(Peer::Client));
            }
            if let Some(event) = event {
                let effects = match event {
                    Event::Client(Line::Bytes(line)) => {
                        self.catch_up_ledger()?;
                        self.firewall.on_client_line(&line)
                    }
                    Event::Client(Line::TooLong(head)) => self.firewall.on_client_oversized(&head),
                    Event::Client(Line::Eof) => {
                        // Closing the child's stdin asks it to finish; its output is drained for
                        // the grace period, after which the caller kills it.
                        if let Some(writer) = self.to_server.take() {
                            writer.close();
                            self.closing.push(writer);
                        }
                        client_closed = Some(Instant::now());
                        continue;
                    }
                    Event::Server(Line::Bytes(line)) => self.firewall.on_server_line(&line),
                    Event::Server(Line::TooLong(head)) => {
                        eprintln!("wolfgang-mcp: refused an oversized line from the server");
                        self.firewall.on_server_oversized(&head)
                    }
                    Event::Server(Line::Eof) => {
                        self.stop_server(CHILD_GRACE)?;
                        let effects = self.firewall.on_server_exit();
                        return self.deliver(effects);
                    }
                    // The child's stdin was closed on purpose; it may then fail.
                    Event::Broken(Peer::Server) if client_closed.is_some() => continue,
                    Event::Broken(Peer::Server) => {
                        return self.abandon_server(RuntimeError::Disconnected(Peer::Server));
                    }
                    Event::Broken(Peer::Client) => {
                        return Err(RuntimeError::Disconnected(Peer::Client));
                    }
                };
                self.deliver(effects)?;
                self.drain_ready_deferred()?;
            }
            // Enforce the active refresh chain deadline even under continuous peer traffic.
            if let Some((chain, deadline)) = refresh_deadline
                && self.firewall.active_refresh_chain() == Some(chain)
                && Instant::now() >= deadline
            {
                refresh_deadline = None;
                let expired = self.firewall.on_refresh_timeout();
                self.deliver(expired)?;
            }
            refresh_deadline = match (self.firewall.active_refresh_chain(), refresh_deadline) {
                (Some(chain), Some((old_chain, deadline))) if chain == old_chain => {
                    Some((chain, deadline))
                }
                (Some(chain), _) => Instant::now().checked_add(self.stall).map(|d| (chain, d)),
                (None, _) => None,
            };
        }
    }

    /// Commits, records, then releases one step's effects, in that order.
    fn deliver(&mut self, effects: Effects) -> Result<(), RuntimeError> {
        let sources = self.firewall.policy().sources();
        if let (Some(spoor), Some(ledger)) = (effects.commit(), self.ledger.as_mut()) {
            let caught = ledger
                .append(spoor, sources)
                .map_err(RuntimeError::Ledger)?;
            // The append read every sibling rise since the last catch-up; keep them.
            absorb(&mut self.firewall, caught);
        }
        let sources = self.firewall.policy().sources();
        if let Some(log) = self.receipts.as_mut() {
            for receipt in &effects.receipts {
                log.append(&receipt.to_json(sources))
                    .map_err(RuntimeError::Receipts)?;
            }
        }
        let mut server_failed = None;
        if let Some(writer) = &self.to_server {
            for frame in &effects.to_server {
                if let Err(undelivered) = writer.send(frame.to_line(), self.stall) {
                    server_failed = Some(undelivered.at(Peer::Server));
                    break;
                }
            }
        }
        for frame in &effects.to_client {
            self.to_client
                .send(frame.to_line(), self.stall)
                .map_err(|undelivered| undelivered.at(Peer::Client))?;
        }
        match server_failed {
            Some(error) => self.abandon_server(error),
            None => Ok(()),
        }
    }

    /// Nothing more reaches the server: unsent frames are discarded, and the server and
    /// everything it started are stopped once `grace` passes. Whatever has not run by then
    /// never runs. If that cannot be made sure, the session fails without claiming it.
    fn stop_server(&mut self, grace: Duration) -> Result<(), RuntimeError> {
        if let Some(writer) = self.to_server.take() {
            writer.abort();
            self.closing.push(writer);
        }
        self.server
            .stop(grace)
            .map_err(|error| RuntimeError::Containment { error, after: None })
    }

    /// The server can no longer be written to. It is stopped first, so no request it was sent
    /// can run after its client is told it failed; then every pending request is answered.
    fn abandon_server(&mut self, error: RuntimeError) -> Result<(), RuntimeError> {
        self.stop_server(Duration::ZERO)?;
        let effects = self.firewall.on_server_exit();
        self.deliver(effects)?;
        Err(error)
    }
}

/// How often the event loop looks for a stalled writer.
fn check_interval(stall: Duration) -> Duration {
    (stall / 4).clamp(Duration::from_millis(10), Duration::from_secs(1))
}

fn absorb(firewall: &mut Firewall, caught: CatchUp) {
    if caught.tampered {
        eprintln!("wolfgang-mcp: ledger failed its chain check; spoor raised to top");
    }
    if let Some(evidence) = caught.evidence {
        let _ = firewall.absorb(evidence);
    }
}

fn spawn_reader<R, T>(
    name: &str,
    source: R,
    max_line: usize,
    events: SyncSender<T>,
    wrap: fn(Line) -> T,
) -> io::Result<()>
where
    R: Read + Send + 'static,
    T: Send + 'static,
{
    thread::Builder::new()
        .name(name.into())
        .spawn(move || {
            let mut reader = BufReader::new(source);
            loop {
                let line = read_bounded_line(&mut reader, max_line);
                let eof = matches!(line, Line::Eof);
                if events.send(wrap(line)).is_err() || eof {
                    return;
                }
            }
        })
        .map(drop)
}

/// Reads up to and excluding the next `\n`, refusing (and skipping) lines over `max` bytes.
///
/// Every byte counts toward `max`. The head kept from a refused line starts at its first
/// non-whitespace byte, so leading padding cannot hide what the line answered.
fn read_bounded_line<R: BufRead>(reader: &mut R, max: usize) -> Line {
    let mut line = Vec::new();
    let mut overflowed = false;
    loop {
        let available = match reader.fill_buf() {
            Ok([]) => {
                return if overflowed {
                    Line::TooLong(line)
                } else if line.is_empty() {
                    Line::Eof
                } else {
                    Line::Bytes(line)
                };
            }
            Ok(bytes) => bytes,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(_) => return Line::Eof,
        };
        let (chunk, done) = match available.iter().position(|&b| b == b'\n') {
            Some(end) => (&available[..end], Some(end + 1)),
            None => (available, None),
        };
        if overflowed {
            keep_head(&mut line, chunk);
        } else if line.len() + chunk.len() > max {
            overflowed = true;
            let padding = line.len() - line.trim_ascii_start().len();
            line.drain(..padding);
            line.truncate(OVERSIZED_HEAD);
            keep_head(&mut line, chunk);
        } else {
            line.extend_from_slice(chunk);
        }
        let consumed = done.unwrap_or(available.len());
        reader.consume(consumed);
        if done.is_some() {
            if overflowed {
                return Line::TooLong(line);
            }
            if line.last() == Some(&b'\r') {
                line.pop();
            }
            if line.iter().all(u8::is_ascii_whitespace) {
                line.clear();
                continue;
            }
            return Line::Bytes(line);
        }
    }
}

/// Appends `chunk` to an oversized line's head, skipping leading whitespace, up to the cap.
fn keep_head(head: &mut Vec<u8>, chunk: &[u8]) {
    let chunk = if head.is_empty() {
        chunk.trim_ascii_start()
    } else {
        chunk
    };
    let room = OVERSIZED_HEAD.saturating_sub(head.len());
    head.extend_from_slice(&chunk[..chunk.len().min(room)]);
}

/// A thread that owns one sink and writes whole lines to it, in order, from a bounded outbox.
///
/// Dropping a writer closes its outbox, so its thread always ends once the queue is drained.
struct Writer {
    outbox: Arc<Outbox>,
    handle: Option<JoinHandle<()>>,
}

struct Outbox {
    queue: Mutex<Queue>,
    changed: Condvar,
    /// When the outbox was made; `progress` counts milliseconds from it.
    epoch: Instant,
    /// When the sink last accepted bytes, or the outbox last went from idle to busy.
    progress: AtomicU64,
}

#[derive(Default)]
struct Queue {
    lines: VecDeque<Vec<u8>>,
    bytes: usize,
    /// A line has been taken and is being written.
    in_flight: bool,
    /// No more lines will be queued; the thread drains what is left and ends.
    closed: bool,
    /// Queued lines were discarded; the thread ends without writing more.
    aborted: bool,
    /// The sink failed; queued lines were dropped.
    broken: bool,
    /// The thread has stopped writing.
    done: bool,
}

impl Queue {
    fn busy(&self) -> bool {
        !self.done && (self.in_flight || !self.lines.is_empty())
    }
}

/// Why a line was not queued.
#[derive(Clone, Copy, Debug)]
enum Undelivered {
    /// The peer has accepted nothing for the stall timeout while output waited.
    Stalled,
    /// The sink failed or the writer has ended.
    Broken,
}

impl Undelivered {
    fn at(self, peer: Peer) -> RuntimeError {
        match self {
            Self::Stalled => RuntimeError::Stalled(peer),
            Self::Broken => RuntimeError::Disconnected(peer),
        }
    }
}

/// What became of a writer's outbox when it was finished.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Drained {
    /// Every queued line was written.
    Delivered,
    /// The sink failed; some lines were not written.
    Broken,
    /// The thread was still writing when the grace period ended.
    TimedOut,
}

impl Outbox {
    fn new() -> Self {
        Self {
            queue: Mutex::new(Queue::default()),
            changed: Condvar::new(),
            epoch: Instant::now(),
            progress: AtomicU64::new(0),
        }
    }

    fn lock(&self) -> MutexGuard<'_, Queue> {
        self.queue.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn now(&self) -> u64 {
        u64::try_from(self.epoch.elapsed().as_millis()).unwrap_or(u64::MAX)
    }

    fn touch(&self) {
        self.progress.store(self.now(), Ordering::Release);
    }

    /// Output has waited `stall` without the sink accepting a byte.
    fn stalled(&self, queue: &Queue, stall: Duration) -> bool {
        let quiet = self
            .now()
            .saturating_sub(self.progress.load(Ordering::Acquire));
        queue.busy() && u128::from(quiet) >= stall.as_millis()
    }

    fn wait<'a>(&self, queue: MutexGuard<'a, Queue>, at_most: Duration) -> MutexGuard<'a, Queue> {
        self.changed
            .wait_timeout(queue, at_most)
            .unwrap_or_else(PoisonError::into_inner)
            .0
    }
}

/// Most bytes handed to a sink in one call. A blocking pipe write returns only once all of it
/// is taken, so a reader draining a large frame shows progress at least this often.
const WRITE_CHUNK: usize = 8 * 1024;

/// A sink that counts every accepted write as progress.
struct Tracked<W> {
    sink: W,
    outbox: Arc<Outbox>,
}

impl<W: Write> Write for Tracked<W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let chunk = &bytes[..bytes.len().min(WRITE_CHUNK)];
        let written = self.sink.write(chunk)?;
        if written > 0 {
            self.outbox.touch();
        }
        Ok(written)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.sink.flush()
    }
}

/// Writes queued lines until the outbox is closed and empty, aborted, or the sink fails;
/// returns whether the sink stayed healthy.
fn drain<W: Write>(outbox: &Arc<Outbox>, sink: W) -> bool {
    let mut sink = BufWriter::new(Tracked {
        sink,
        outbox: Arc::clone(outbox),
    });
    let healthy = loop {
        let mut queue = outbox.lock();
        let line = loop {
            if queue.aborted {
                break None;
            }
            if let Some(line) = queue.lines.pop_front() {
                queue.bytes -= line.len();
                queue.in_flight = true;
                break Some(line);
            }
            if queue.closed {
                break None;
            }
            queue = outbox
                .changed
                .wait(queue)
                .unwrap_or_else(PoisonError::into_inner);
        };
        let idle = queue.lines.is_empty();
        drop(queue);
        outbox.changed.notify_all();
        let Some(line) = line else {
            break sink.flush().is_ok();
        };
        let written = sink
            .write_all(&line)
            .and_then(|()| if idle { sink.flush() } else { Ok(()) });
        outbox.lock().in_flight = false;
        outbox.touch();
        if written.is_err() {
            break false;
        }
    };
    let mut queue = outbox.lock();
    queue.broken |= !healthy;
    queue.lines.clear();
    queue.bytes = 0;
    queue.in_flight = false;
    queue.done = true;
    drop(queue);
    outbox.changed.notify_all();
    healthy
}

impl Writer {
    /// Starts the thread; if `report` is given, a failed sink is announced on it.
    fn spawn<W: Write + Send + 'static>(
        name: &str,
        sink: W,
        report: Option<(SyncSender<Event>, Peer)>,
    ) -> io::Result<Self> {
        let outbox = Arc::new(Outbox::new());
        let shared = Arc::clone(&outbox);
        let handle = thread::Builder::new().name(name.into()).spawn(move || {
            if !drain(&shared, sink)
                && let Some((events, peer)) = report
            {
                let _ = events.send(Event::Broken(peer));
            }
        })?;
        Ok(Self {
            outbox,
            handle: Some(handle),
        })
    }

    /// Queues one line, waiting while the outbox is full and the peer is still accepting
    /// bytes; fails once the peer has accepted nothing for `stall`.
    fn send(&self, line: Vec<u8>, stall: Duration) -> Result<(), Undelivered> {
        let tick = check_interval(stall);
        let mut queue = self.outbox.lock();
        loop {
            if queue.broken || queue.done || queue.closed {
                return Err(Undelivered::Broken);
            }
            let idle = !queue.busy();
            let fits = queue.lines.is_empty()
                || (queue.lines.len() < OUTBOX_FRAMES
                    && queue.bytes.saturating_add(line.len()) <= OUTBOX_BYTES);
            if fits {
                if idle {
                    self.outbox.touch();
                }
                queue.bytes += line.len();
                queue.lines.push_back(line);
                drop(queue);
                self.outbox.changed.notify_all();
                return Ok(());
            }
            if self.outbox.stalled(&queue, stall) {
                return Err(Undelivered::Stalled);
            }
            queue = self.outbox.wait(queue, tick);
        }
    }

    /// Output has waited `stall` without the peer accepting a byte.
    fn stalled(&self, stall: Duration) -> bool {
        self.outbox.stalled(&self.outbox.lock(), stall)
    }

    /// Stops accepting lines; the thread drains what is queued, then ends.
    fn close(&self) {
        self.outbox.lock().closed = true;
        self.outbox.changed.notify_all();
    }

    /// Stops accepting lines and discards those not yet taken; the thread ends after the line
    /// it is writing, if any.
    fn abort(&self) {
        let mut queue = self.outbox.lock();
        queue.closed = true;
        queue.aborted = true;
        queue.lines.clear();
        queue.bytes = 0;
        drop(queue);
        self.outbox.changed.notify_all();
    }

    /// Closes the outbox and waits at most `grace` for the thread to drain it. A thread still
    /// blocked on its sink after that is left behind; it ends with the process.
    fn finish(mut self, grace: Duration) -> Drained {
        self.close();
        let deadline = Instant::now().checked_add(grace);
        let mut queue = self.outbox.lock();
        while !queue.done {
            let left = deadline.map_or(Duration::MAX, |d| {
                d.saturating_duration_since(Instant::now())
            });
            if left.is_zero() {
                return Drained::TimedOut;
            }
            queue = self.outbox.wait(queue, left);
        }
        let broken = queue.broken;
        drop(queue);
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
        }
        if broken {
            Drained::Broken
        } else {
            Drained::Delivered
        }
    }
}

impl Drop for Writer {
    fn drop(&mut self) {
        self.close();
    }
}

/// The wrapped server: its process and the process group it, and everything it starts, run in.
struct Server {
    child: Child,
    group: Group,
    /// Its status, once stopped.
    status: Option<io::Result<ExitStatus>>,
}

impl Server {
    fn spawn(mut command: Command) -> io::Result<Self> {
        let mut group = Group::start()?;
        group.admit(&mut command);
        match command.spawn() {
            Ok(child) => Ok(Self {
                child,
                group,
                status: None,
            }),
            Err(e) => {
                let _ = group.stop();
                Err(e)
            }
        }
    }

    /// Waits up to `grace` for the server to exit, then stops its group (the server and
    /// everything it started) and reaps it. Fails if the group could not be signalled: then
    /// processes the server started may still be running. Only the first call does anything.
    fn stop(&mut self, grace: Duration) -> io::Result<()> {
        if self.status.is_some() {
            return Ok(());
        }
        let deadline = Instant::now() + grace;
        let exited = loop {
            match self.child.try_wait() {
                Ok(None) if Instant::now() < deadline => thread::sleep(Duration::from_millis(20)),
                Ok(None) => break None,
                Ok(Some(status)) => break Some(Ok(status)),
                Err(e) => break Some(Err(e)),
            }
        };
        let contained = self.group.stop();
        self.status = Some(exited.unwrap_or_else(|| {
            let _ = self.child.kill();
            self.child.wait()
        }));
        contained
    }

    /// The status [`Server::stop`] found.
    fn status(&mut self) -> io::Result<ExitStatus> {
        self.status
            .take()
            .unwrap_or_else(|| Err(io::Error::other("the server was not stopped")))
    }
}

/// The process group the wrapped server runs in (Unix).
///
/// The group's id is an anchor's: a child of ours that only waits on a pipe we hold. The anchor
/// is reaped only after the group is signalled, so the id cannot be reused by another group in
/// between; and if this process dies, the pipe closes and the anchor ends too.
#[cfg(unix)]
struct Group {
    anchor: Option<Child>,
}

#[cfg(unix)]
impl Group {
    fn start() -> io::Result<Self> {
        use std::os::unix::process::CommandExt;
        let mut failure = io::Error::other("no cat utility found");
        for cat in ["/bin/cat", "/usr/bin/cat"] {
            match Command::new(cat)
                .process_group(0)
                .stdin(Stdio::piped())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .spawn()
            {
                Ok(anchor) => {
                    return Ok(Self {
                        anchor: Some(anchor),
                    });
                }
                Err(e) => failure = e,
            }
        }
        Err(failure)
    }

    fn admit(&self, command: &mut Command) {
        use std::os::unix::process::CommandExt;
        if let Some(id) = self
            .anchor
            .as_ref()
            .and_then(|a| i32::try_from(a.id()).ok())
        {
            command.process_group(id);
        }
    }

    /// Kills every process in the group, then reaps the anchor. Only the first call signals.
    fn stop(&mut self) -> io::Result<()> {
        let Some(mut anchor) = self.anchor.take() else {
            return Ok(());
        };
        let signalled = signal_group(anchor.id());
        if signalled.is_err() {
            let _ = anchor.kill();
        }
        let _ = anchor.wait();
        signalled
    }
}

#[cfg(unix)]
impl Drop for Group {
    fn drop(&mut self) {
        let _ = self.stop();
    }
}

/// Sends `SIGKILL` to process group `id`, succeeding only if the signal was delivered. `std`
/// has no safe call for it and this crate forbids `unsafe`, so the POSIX `kill` utility does it.
#[cfg(unix)]
fn signal_group(id: u32) -> io::Result<()> {
    let group = format!("-{id}");
    let mut failure = io::Error::other("no kill utility found");
    for kill in ["/bin/kill", "/usr/bin/kill"] {
        match Command::new(kill)
            .args(["-s", "KILL", "--", &group])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
        {
            Ok(status) if status.success() => return Ok(()),
            Ok(status) => {
                return Err(io::Error::other(format!(
                    "{kill} could not signal the group: {status}"
                )));
            }
            Err(e) => failure = e,
        }
    }
    Err(failure)
}

/// Without process groups, only the server itself is stopped.
#[cfg(not(unix))]
struct Group;

#[cfg(not(unix))]
impl Group {
    fn start() -> io::Result<Self> {
        Ok(Self)
    }

    fn admit(&self, _: &mut Command) {}

    fn stop(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn session_name(explicit: Option<&str>) -> Result<String, RuntimeError> {
    let name = match explicit {
        Some(name) => name.to_owned(),
        None => match std::env::var(SESSION_ENV) {
            Ok(name) => name,
            Err(_) => default_session()?,
        },
    };
    is_valid_session_name(&name)
        .then_some(name)
        .ok_or(RuntimeError::InvalidSession)
}

/// The agent's process: wrappers it starts share their parent.
#[cfg(unix)]
fn default_session() -> Result<String, RuntimeError> {
    Ok(format!("ppid-{}", std::os::unix::process::parent_id()))
}

#[cfg(not(unix))]
fn default_session() -> Result<String, RuntimeError> {
    Err(RuntimeError::NoSession)
}

/// Generates a fresh per-process sealed-reference nonce and 256-bit human-release seed directly
/// from the operating system CSPRNG, failing closed when OS entropy is unavailable.
fn session_secrets() -> io::Result<(u64, [u8; 32])> {
    let mut raw = [0u8; 40];
    fill_os_random(&mut raw)?;
    let mut nonce_bytes = [0u8; 8];
    nonce_bytes.copy_from_slice(&raw[..8]);
    let mut seed = [0u8; 32];
    seed.copy_from_slice(&raw[8..40]);
    Ok((u64::from_le_bytes(nonce_bytes), seed))
}

/// Append-only, hash-chained JSONL of receipts.
///
/// Each line commits to the previous line's chain value, across runs and across processes
/// sharing the file: an append takes an exclusive lock on a sidecar, verifies the last record's
/// link, and continues from it. Removing any line or prefix breaks every later link. A torn
/// tail left by a writer that died mid-append is cut once a verified record precedes it; an end
/// that cannot be verified, a torn first record included, is refused, never restarted from zero.
struct ReceiptLog {
    path: PathBuf,
    lock_path: PathBuf,
}

impl ReceiptLog {
    fn open(path: &Path) -> io::Result<Self> {
        let lock_path = path.with_extension("lock");
        let _ = open_regular_nofollow(path, false, false, true, true)?;
        let _ = open_regular_nofollow(&lock_path, false, false, true, true)?;
        Ok(Self {
            path: path.to_owned(),
            lock_path,
        })
    }

    fn append(&mut self, receipt: &Value) -> io::Result<()> {
        let lock = open_regular_nofollow(&self.lock_path, false, false, true, false)?;
        lock.lock()?;
        let result = (|| {
            let mut file = open_regular_nofollow(&self.path, true, true, false, false)?;
            let head = settle_tail(&mut file)?;
            let chain = head.chain(&canonical_bytes(receipt));
            let line = json!({ "chain": chain.to_string(), "receipt": receipt });
            let mut bytes = serde_json::to_vec(&line).map_err(io::Error::other)?;
            bytes.push(b'\n');
            file.seek(SeekFrom::End(0))?;
            file.write_all(&bytes)
        })();
        lock.unlock()?;
        result
    }
}

/// The chain value to continue from: zero for an empty log, else the last record's, once its
/// link to the record before it (or to zero, for the first) is verified.
///
/// Nothing is changed unless the file is proven a receipt log by a verified record. Only then is
/// a torn tail cut, and only if all of it could be the start of a record a writer died writing.
fn settle_tail(file: &mut File) -> io::Result<Digest> {
    const WINDOW: u64 = 64 * 1024;
    let refuse = |what: &str| io::Error::new(io::ErrorKind::InvalidData, what.to_owned());
    let len = file.metadata()?.len();
    if len == 0 {
        return Ok(Digest::ZERO);
    }
    let start = len.saturating_sub(WINDOW);
    file.seek(SeekFrom::Start(start))?;
    let mut tail = Vec::new();
    file.read_to_end(&mut tail)?;
    let Some(end) = tail.iter().rposition(|&b| b == b'\n') else {
        return Err(refuse(if start == 0 && could_start_record(&tail) {
            "the file holds no newline-terminated receipt record, only what may be a first record \
             cut off mid-write; it is left as is: inspect it, or log to another path"
        } else {
            "the end of the file holds no complete receipt record"
        }));
    };
    let body = &tail[..end];
    let torn = &tail[end + 1..];
    let chain = last_link(body, start > 0).map_err(refuse)?;
    if !torn.is_empty() {
        if !could_start_record(torn) {
            return Err(refuse(
                "the log ends with bytes that are not a receipt record",
            ));
        }
        file.set_len(start + end as u64 + 1)?;
    }
    Ok(chain)
}

/// Whether `torn` could be all a writer got out of a record before dying:
/// `{"chain":"sha256:<64 hex>","receipt":<compact JSON object>}`, cut anywhere.
fn could_start_record(torn: &[u8]) -> bool {
    const OPEN: &[u8] = br#"{"chain":"sha256:"#;
    const BETWEEN: &[u8] = br#"","receipt":"#;
    const HEX: usize = 64;
    let Some(rest) = torn.strip_prefix(OPEN) else {
        return OPEN.starts_with(torn);
    };
    let hex = rest
        .iter()
        .take(HEX)
        .take_while(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
        .count();
    if hex < HEX {
        return hex == rest.len();
    }
    let rest = &rest[HEX..];
    match rest.strip_prefix(BETWEEN) {
        Some(receipt) => could_start_receipt(receipt),
        None => BETWEEN.starts_with(rest),
    }
}

/// Whether `bytes` could begin a compact JSON object (as `serde_json` writes one) followed by
/// the record's closing `}`, cut anywhere. Strings take only the escapes the writer emits.
fn could_start_receipt(bytes: &[u8]) -> bool {
    const MAX_DEPTH: usize = 128;
    #[derive(Clone, Copy)]
    enum Want {
        Value,
        /// A value, or the closer of the container just opened.
        ValueOrClose,
        Key,
        KeyOrClose,
        Colon,
        /// `,` or the closer owed, after a value.
        Next,
    }
    if bytes.first().is_some_and(|&b| b != b'{') {
        return false;
    }
    // Closers still owed, innermost last; the record's own `}` is owed first.
    let mut owed = vec![b'}'];
    let mut want = Want::Value;
    let mut rest = bytes;
    while let Some(&b) = rest.first() {
        match want {
            Want::Colon => {
                if b != b':' {
                    return false;
                }
                rest = &rest[1..];
                want = Want::Value;
            }
            Want::Next => {
                let Some(&closer) = owed.last() else {
                    return false;
                };
                if b == closer {
                    owed.pop();
                    rest = &rest[1..];
                } else if b == b',' && owed.len() > 1 {
                    rest = &rest[1..];
                    want = if closer == b'}' {
                        Want::Key
                    } else {
                        Want::Value
                    };
                } else {
                    return false;
                }
            }
            Want::Value | Want::ValueOrClose | Want::Key | Want::KeyOrClose => {
                let may_close = matches!(want, Want::ValueOrClose | Want::KeyOrClose);
                let key = matches!(want, Want::Key | Want::KeyOrClose);
                if may_close && owed.last() == Some(&b) {
                    owed.pop();
                    rest = &rest[1..];
                    want = Want::Next;
                    continue;
                }
                if b == b'"' {
                    match string_length(rest) {
                        Some(Ok(length)) => {
                            rest = &rest[length..];
                            want = if key { Want::Colon } else { Want::Next };
                            continue;
                        }
                        Some(Err(())) => return false,
                        None => return true,
                    }
                }
                if key {
                    return false;
                }
                match b {
                    b'{' | b'[' if owed.len() <= MAX_DEPTH => {
                        let (closer, next) = if b == b'{' {
                            (b'}', Want::KeyOrClose)
                        } else {
                            (b']', Want::ValueOrClose)
                        };
                        owed.push(closer);
                        rest = &rest[1..];
                        want = next;
                    }
                    b't' | b'f' | b'n' => {
                        let word: &[u8] = match b {
                            b't' => b"true",
                            b'f' => b"false",
                            _ => b"null",
                        };
                        let seen = rest.len().min(word.len());
                        if rest[..seen] != word[..seen] {
                            return false;
                        }
                        rest = &rest[seen..];
                        want = Want::Next;
                    }
                    b'-' | b'0'..=b'9' => match number_length(rest) {
                        Some(Ok(length)) => {
                            rest = &rest[length..];
                            want = Want::Next;
                        }
                        Some(Err(())) => return false,
                        None => return true,
                    },
                    _ => return false,
                }
            }
        }
    }
    true
}

/// The length of the JSON number starting at `bytes[0]`: `None` if the bytes end inside it
/// (as a valid prefix), `Some(Err(()))` if it cannot be valid.
fn number_length(bytes: &[u8]) -> Option<Result<usize, ()>> {
    #[derive(Clone, Copy, PartialEq)]
    enum At {
        Start,
        Minus,
        Zero,
        Int,
        Dot,
        Frac,
        E,
        ESign,
        Exp,
    }
    let mut at = At::Start;
    for (i, &b) in bytes.iter().enumerate() {
        at = match (at, b) {
            (At::Start, b'-') => At::Minus,
            (At::Start | At::Minus, b'0') => At::Zero,
            (At::Start | At::Minus, b'1'..=b'9') | (At::Int, b'0'..=b'9') => At::Int,
            (At::Zero | At::Int, b'.') => At::Dot,
            (At::Dot | At::Frac, b'0'..=b'9') => At::Frac,
            (At::Zero | At::Int | At::Frac, b'e' | b'E') => At::E,
            (At::E, b'+' | b'-') => At::ESign,
            (At::E | At::ESign | At::Exp, b'0'..=b'9') => At::Exp,
            (At::Zero | At::Int | At::Frac | At::Exp, _) => return Some(Ok(i)),
            _ => return Some(Err(())),
        };
    }
    None
}

/// The length of the JSON string starting at `bytes[0] == b'"'`, quotes included: `None` if
/// the bytes end inside it (as a valid prefix), `Some(Err(()))` if it cannot be valid or holds
/// an escape `serde_json` never writes (a surrogate above all, which its reader refuses alone).
fn string_length(bytes: &[u8]) -> Option<Result<usize, ()>> {
    let mut i = 1;
    while let Some(&b) = bytes.get(i) {
        match b {
            0x80.. => {
                let run = bytes[i..]
                    .iter()
                    .position(|&c| c < 0x80)
                    .map_or(bytes.len(), |n| i + n);
                match core::str::from_utf8(&bytes[i..run]) {
                    Ok(_) => i = run,
                    // Cut inside a character: valid so far.
                    Err(e) if e.error_len().is_none() && run == bytes.len() => return None,
                    Err(_) => return Some(Err(())),
                }
            }
            b'"' => return Some(Ok(i + 1)),
            b'\\' => match bytes.get(i + 1)? {
                b'"' | b'\\' | b'b' | b'f' | b'n' | b'r' | b't' => i += 2,
                b'u' => {
                    // The writer spells only control bytes this way: `\u00` and two lowercase
                    // hex digits below `20`, except the five it writes as `\b \t \n \f \r`.
                    let digits = bytes.get(i + 2..).unwrap_or_default();
                    let digits = &digits[..digits.len().min(4)];
                    let written =
                        digits.iter().enumerate().all(|(at, &d)| match at {
                            0 | 1 => d == b'0',
                            2 => matches!(d, b'0' | b'1'),
                            _ => matches!(d, b'0'..=b'9' | b'a'..=b'f'),
                        }) && !matches!(digits, [_, _, b'0', b'8' | b'9' | b'a' | b'c' | b'd']);
                    if !written {
                        return Some(Err(()));
                    }
                    if digits.len() < 4 {
                        return None;
                    }
                    i += 6;
                }
                _ => return Some(Err(())),
            },
            0x00..=0x1f => return Some(Err(())),
            _ => i += 1,
        }
    }
    None
}

/// The chain value of the last record in `body` (complete lines, newline-separated), checked
/// against the record before it. `cut` says the first line may be partial.
fn last_link(body: &[u8], cut: bool) -> Result<Digest, &'static str> {
    let record = |line: &[u8]| -> Option<(Digest, Value)> {
        let value: Value = serde_json::from_slice(line).ok()?;
        let chain = value.get("chain")?.as_str()?.parse().ok()?;
        Some((chain, value.get("receipt")?.clone()))
    };
    let lines: Vec<&[u8]> = body.split(|&b| b == b'\n').collect();
    let last = lines.len() - 1;
    let (chain, receipt) = record(lines[last]).ok_or("the last receipt record is malformed")?;
    let before = if last > usize::from(cut) {
        record(lines[last - 1])
            .ok_or("a receipt record is malformed")?
            .0
    } else if !cut {
        Digest::ZERO
    } else {
        return Err("a receipt record exceeds the read window");
    };
    if before.chain(&canonical_bytes(&receipt)) != chain {
        return Err("the receipt chain is broken at the end of the log");
    }
    Ok(chain)
}

/// Default for the `timeout` given to [`survey`]: the whole survey, start to finish.
pub const DEFAULT_SURVEY_TIMEOUT: Duration = Duration::from_secs(60);
/// Most `tools/list` pages `survey` follows.
const SURVEY_MAX_PAGES: usize = 64;
/// Line ceiling while surveying (the server is not yet behind a policy).
const MAX_SURVEY_LINE: usize = crate::frame::DEFAULT_MAX_FRAME_BYTES;
/// Server stderr kept while surveying.
pub const MAX_SURVEY_STDERR: usize = 64 * 1024;

/// Why a survey failed.
#[derive(Debug)]
pub enum SurveyError {
    /// No server command was given.
    NoCommand,
    /// The server or a survey thread could not be started.
    Io(io::Error),
    /// The server closed, stopped reading, or did not answer before the deadline.
    NoAnswer(&'static str),
    /// The server answered with an error.
    Refused(&'static str),
    /// The answer was not the expected shape, or its cursor exceeded [`MAX_CURSOR_BYTES`].
    Malformed(&'static str),
}

impl fmt::Display for SurveyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoCommand => f.write_str("no server command given after --"),
            Self::Io(e) => write!(f, "server I/O failed: {e}"),
            Self::NoAnswer(step) => write!(
                f,
                "the server gave no answer to {step} in time, or closed before answering"
            ),
            Self::Refused(step) => write!(f, "the server answered {step} with an error"),
            Self::Malformed(step) => write!(f, "the server's answer to {step} is malformed"),
        }
    }
}

impl core::error::Error for SurveyError {}

/// What a server declares, for an operator to review and pin.
#[derive(Debug)]
pub struct Survey {
    /// Raw tool definitions, in listing order; each has a valid name and a pinnable form.
    pub tools: Vec<Value>,
    /// The server's `instructions`, if any.
    pub instructions: Option<String>,
    /// The listing stopped at the page cap; later tools were not surveyed.
    pub truncated: bool,
}

/// A survey's outcome and what the server wrote to stderr meanwhile.
#[derive(Debug)]
pub struct SurveyReport {
    /// The survey, or why it failed.
    pub outcome: Result<Survey, SurveyError>,
    /// The server's stderr, at most [`MAX_SURVEY_STDERR`] bytes. Server text: render it inert.
    pub stderr: Vec<u8>,
}

/// Starts the server directly (no firewall), initializes, and lists every tool page, all
/// within `timeout`; the server is then killed.
pub fn survey(command: &[OsString], timeout: Duration) -> SurveyReport {
    let failed = |error| SurveyReport {
        outcome: Err(error),
        stderr: Vec::new(),
    };
    let Some((program, arguments)) = command.split_first() else {
        return failed(SurveyError::NoCommand);
    };
    let deadline = Instant::now().checked_add(timeout);
    let mut command = Command::new(program);
    command
        .args(arguments)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut server = match Server::spawn(command) {
        Ok(server) => server,
        Err(e) => return failed(SurveyError::Io(e)),
    };
    let stderr = server.child.stderr.take().map(Capture::start);
    let outcome = survey_child(&mut server.child, deadline);
    // A survey that leaves the server's processes running is not reported as one that worked.
    let outcome = server
        .stop(Duration::ZERO)
        .map_err(SurveyError::Io)
        .and(outcome);
    let stderr = match stderr {
        Some(Ok(capture)) => capture.collect(CHILD_GRACE),
        _ => Vec::new(),
    };
    SurveyReport { outcome, stderr }
}

fn survey_child(child: &mut Child, deadline: Option<Instant>) -> Result<Survey, SurveyError> {
    let stdin = child.stdin.take().ok_or(SurveyError::NoAnswer("spawn"))?;
    let stdout = child.stdout.take().ok_or(SurveyError::NoAnswer("spawn"))?;
    let (lines, inbox) = mpsc::sync_channel(EVENT_QUEUE);
    spawn_reader("survey-in", stdout, MAX_SURVEY_LINE, lines, |line| line)
        .map_err(SurveyError::Io)?;
    let writer = Writer::spawn("survey-out", stdin, None).map_err(SurveyError::Io)?;
    let left = || {
        deadline.map_or(Duration::MAX, |d| {
            d.saturating_duration_since(Instant::now())
        })
    };
    let send = |message: Value, step: &'static str| -> Result<(), SurveyError> {
        let mut line =
            serde_json::to_vec(&message).map_err(|e| SurveyError::Io(io::Error::other(e)))?;
        line.push(b'\n');
        writer
            .send(line, left())
            .map_err(|_| SurveyError::NoAnswer(step))
    };
    // The result of request `id`. Server requests and notifications that arrive meanwhile are
    // skipped, but never past the deadline.
    let answer = |id: i64, step: &'static str| -> Result<Value, SurveyError> {
        loop {
            let remaining = left();
            if remaining.is_zero() {
                return Err(SurveyError::NoAnswer(step));
            }
            let line = match inbox.recv_timeout(remaining) {
                Ok(Line::Bytes(line)) => line,
                Ok(Line::TooLong(_)) => return Err(SurveyError::Malformed(step)),
                Ok(Line::Eof) | Err(_) => return Err(SurveyError::NoAnswer(step)),
            };
            // The answer is read as the firewall reads frames; a line that is not a frame
            // matters only if it evidently answers this request.
            let frame = match read_line(&line, FrameLimits::DEFAULT) {
                Ok(Inbound::Frame(frame)) => frame,
                Ok(Inbound::Batch(_)) => continue,
                Err(_) if recover_id(&line) == Some(RequestId::Integer(id)) => {
                    return Err(SurveyError::Malformed(step));
                }
                Err(_) => continue,
            };
            match frame.kind() {
                FrameKind::Response {
                    id: RequestId::Integer(answered),
                } if *answered == id => {
                    return frame
                        .result()
                        .filter(|result| result.is_object())
                        .cloned()
                        .ok_or(SurveyError::Malformed(step));
                }
                FrameKind::Failure {
                    id: Some(RequestId::Integer(answered)),
                } if *answered == id => return Err(SurveyError::Refused(step)),
                _ => continue,
            }
        }
    };
    let result = (|| {
        send(
            json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {
                "protocolVersion": "2025-06-18",
                "capabilities": {},
                "clientInfo": {"name": "wolfgang-mcp-survey", "version": env!("CARGO_PKG_VERSION")}
            }}),
            "initialize",
        )?;
        let initialized = answer(1, "initialize")?;
        let declared = initialized
            .get("protocolVersion")
            .is_some_and(Value::is_string)
            && initialized
                .get("capabilities")
                .is_some_and(Value::is_object)
            && initialized
                .pointer("/serverInfo/name")
                .is_some_and(Value::is_string)
            && initialized.get("instructions").is_none_or(Value::is_string);
        if !declared {
            return Err(SurveyError::Malformed("initialize"));
        }
        send(
            json!({"jsonrpc": "2.0", "method": "notifications/initialized"}),
            "initialize",
        )?;
        let instructions = initialized
            .get("instructions")
            .and_then(Value::as_str)
            .map(str::to_owned);
        let mut tools = Vec::new();
        let mut truncated = false;
        if initialized.pointer("/capabilities/tools").is_some() {
            let mut cursor: Option<String> = None;
            for page in 0..=SURVEY_MAX_PAGES {
                if page == SURVEY_MAX_PAGES {
                    truncated = true;
                    break;
                }
                let id = 2 + i64::try_from(page).unwrap_or(i64::MAX - 2);
                let params = cursor
                    .take()
                    .map_or_else(|| json!({}), |c| json!({ "cursor": c }));
                send(
                    json!({"jsonrpc": "2.0", "id": id, "method": "tools/list", "params": params}),
                    "tools/list",
                )?;
                let listed = answer(id, "tools/list")?;
                let page = listed
                    .get("tools")
                    .and_then(Value::as_array)
                    .filter(|page| page.iter().all(|t| definition_digest(t).is_some()))
                    .ok_or(SurveyError::Malformed("tools/list"))?;
                tools.extend(page.iter().cloned());
                match listed.get("nextCursor") {
                    None | Some(Value::Null) => break,
                    Some(Value::String(next)) if next.len() <= MAX_CURSOR_BYTES => {
                        cursor = Some(next.clone());
                    }
                    Some(_) => return Err(SurveyError::Malformed("tools/list")),
                }
            }
        }
        Ok(Survey {
            tools,
            instructions,
            truncated,
        })
    })();
    // The child is killed next, which frees a writer blocked on its stdin.
    writer.close();
    result
}

/// A thread keeping the first [`MAX_SURVEY_STDERR`] bytes a child writes to stderr, and
/// discarding the rest so the child never blocks on it.
struct Capture {
    kept: Arc<Mutex<Vec<u8>>>,
    ended: Receiver<()>,
}

impl Capture {
    fn start<R: Read + Send + 'static>(mut source: R) -> io::Result<Self> {
        let kept = Arc::new(Mutex::new(Vec::new()));
        let shared = Arc::clone(&kept);
        let (done, ended) = mpsc::sync_channel(1);
        thread::Builder::new()
            .name("survey-err".into())
            .spawn(move || {
                let mut chunk = [0u8; 4096];
                while let Ok(read @ 1..) = source.read(&mut chunk) {
                    let mut kept = shared.lock().unwrap_or_else(PoisonError::into_inner);
                    let room = MAX_SURVEY_STDERR.saturating_sub(kept.len());
                    kept.extend_from_slice(&chunk[..read.min(room)]);
                }
                let _ = done.send(());
            })?;
        Ok(Self { kept, ended })
    }

    /// What was kept, once the stream ends or `grace` passes (a grandchild may hold it open).
    fn collect(self, grace: Duration) -> Vec<u8> {
        let _ = self.ended.recv_timeout(grace);
        core::mem::take(&mut *self.kept.lock().unwrap_or_else(PoisonError::into_inner))
    }
}

/// Private steps opened to [`crate::fuzz_harness`]; built only for fuzzing and tests.
#[cfg(any(test, fuzzing))]
pub(crate) mod fuzz_door {
    use std::{
        fs::File,
        io::{self, BufRead},
        path::Path,
    };

    use serde_json::Value;

    use super::{Line, ReceiptLog};
    use crate::canon::Digest;

    /// Bytes kept from a refused line.
    pub const OVERSIZED_HEAD: usize = super::OVERSIZED_HEAD;

    /// What one [`read_bounded_line`] call returned.
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub enum BoundedLine {
        /// A line within the limit, without its `\n` (and, if terminated, one trailing `\r`).
        Bytes(Vec<u8>),
        /// The head kept from a line over the limit.
        TooLong(Vec<u8>),
        /// End of input, or a read error.
        Eof,
    }

    /// The next line of `reader`, refusing lines over `max` bytes.
    pub fn read_bounded_line<R: BufRead>(reader: &mut R, max: usize) -> BoundedLine {
        match super::read_bounded_line(reader, max) {
            Line::Bytes(bytes) => BoundedLine::Bytes(bytes),
            Line::TooLong(head) => BoundedLine::TooLong(head),
            Line::Eof => BoundedLine::Eof,
        }
    }

    /// Whether `torn` could be all a writer got out of a record.
    pub fn could_start_record(torn: &[u8]) -> bool {
        super::could_start_record(torn)
    }

    /// The length of the JSON number at `bytes[0]`: `None` if cut off, `Err` if malformed.
    pub fn number_length(bytes: &[u8]) -> Option<Result<usize, ()>> {
        super::number_length(bytes)
    }

    /// The length of the JSON string at `bytes[0] == b'"'`, quotes included.
    pub fn string_length(bytes: &[u8]) -> Option<Result<usize, ()>> {
        super::string_length(bytes)
    }

    /// Verifies the log's end, cuts a torn tail, and returns the chain value.
    pub fn settle_tail(file: &mut File) -> io::Result<Digest> {
        super::settle_tail(file)
    }

    /// One writer's whole append, lock included.
    pub fn append_receipt(path: &Path, receipt: &Value) -> io::Result<()> {
        ReceiptLog::open(path)?.append(receipt)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::policy::tests::mail_policy;
    use std::sync::atomic::AtomicBool;

    fn lines(input: &[u8], max: usize) -> Vec<String> {
        let mut reader = BufReader::with_capacity(4, input);
        let mut out = Vec::new();
        loop {
            match read_bounded_line(&mut reader, max) {
                Line::Bytes(bytes) => out.push(String::from_utf8(bytes).unwrap()),
                Line::TooLong(head) => {
                    out.push(format!("<too long: {}>", String::from_utf8(head).unwrap()));
                }
                Line::Eof => return out,
            }
        }
    }

    #[test]
    fn bounded_lines_skip_blank_lines_strip_cr_keep_a_head_and_resync() {
        assert_eq!(
            lines(b"ab\r\n\n  \ncdefghij\nk\nlast", 5),
            ["ab", "<too long: cdefghij>", "k", "last"]
        );
        assert!(lines(b"", 5).is_empty());
        let long = format!("{}\nnext\n", "x".repeat(OVERSIZED_HEAD * 2));
        let read = lines(long.as_bytes(), 16);
        assert_eq!(read[0].len(), "<too long: >".len() + OVERSIZED_HEAD);
        assert_eq!(read[1], "next");
    }

    #[test]
    fn padding_cannot_push_an_oversized_answer_out_of_its_head() {
        let mut policy = mail_policy();
        policy["limits"] = json!({"max_frame_bytes": 65536});
        let policy = Policy::from_json(&serde_json::to_vec(&policy).unwrap()).unwrap();
        let mut firewall = Firewall::new(policy, 7).unwrap();
        let sent = firewall.on_client_line(br#"{"jsonrpc":"2.0","id":"c","method":"ping"}"#);
        let upstream: Value = serde_json::from_slice(&sent.to_server[0].to_line()).unwrap();
        let answer = format!(
            "{}{{\"jsonrpc\":\"2.0\",\"id\":{},\"result\":{{\"x\":\"{}\"}}}}\n",
            // More padding than the frame limit: the line overflows before its JSON begins.
            " \t".repeat(40_000),
            upstream["id"],
            "y".repeat(70_000),
        );
        let mut reader = BufReader::with_capacity(512, answer.as_bytes());
        let Line::TooLong(head) = read_bounded_line(&mut reader, 65536) else {
            panic!("the answer exceeds the frame limit");
        };
        assert!(head.starts_with(b"{\"jsonrpc\""));
        let settled = firewall.on_server_oversized(&head);
        let answered: Value = serde_json::from_slice(&settled.to_client[0].to_line()).unwrap();
        assert_eq!(answered["id"], "c");
    }

    #[test]
    fn a_full_outbox_stalls_its_sender_and_a_broken_sink_is_reported() {
        struct Stuck;
        impl Write for Stuck {
            fn write(&mut self, _: &[u8]) -> io::Result<usize> {
                thread::sleep(Duration::from_secs(60));
                Ok(0)
            }
            fn flush(&mut self) -> io::Result<()> {
                Ok(())
            }
        }
        let stuck = Writer::spawn("stuck", Stuck, None).unwrap();
        let started = Instant::now();
        let outcome = (0..=OUTBOX_FRAMES + 1)
            // Larger than `BufWriter`'s buffer, so every line reaches the stuck sink.
            .map(|_| stuck.send(vec![b'x'; 9000], Duration::from_millis(100)))
            .find(Result::is_err);
        assert!(matches!(outcome, Some(Err(Undelivered::Stalled))));
        assert!(started.elapsed() < Duration::from_secs(5));
        assert_eq!(
            stuck.finish(Duration::from_millis(50)),
            Drained::TimedOut,
            "a stuck sink is left behind"
        );

        struct Closed;
        impl Write for Closed {
            fn write(&mut self, _: &[u8]) -> io::Result<usize> {
                Err(io::ErrorKind::BrokenPipe.into())
            }
            fn flush(&mut self) -> io::Result<()> {
                Ok(())
            }
        }
        let (events, inbox) = mpsc::sync_channel(1);
        let closed = Writer::spawn("closed", Closed, Some((events, Peer::Server))).unwrap();
        closed.send(b"x\n".to_vec(), Duration::ZERO).unwrap();
        let reported = inbox.recv_timeout(Duration::from_secs(5)).unwrap();
        assert!(matches!(reported, Event::Broken(Peer::Server)));
        assert!(matches!(
            closed.send(b"y\n".to_vec(), Duration::ZERO),
            Err(Undelivered::Broken)
        ));
        assert_eq!(closed.finish(Duration::from_secs(5)), Drained::Broken);
    }

    /// A sink that blocks until released, recording what it was given.
    struct Gate {
        open: Arc<AtomicBool>,
        seen: Arc<Mutex<Vec<u8>>>,
    }

    impl Write for Gate {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            while !self.open.load(Ordering::SeqCst) {
                thread::sleep(Duration::from_millis(5));
            }
            self.seen.lock().unwrap().extend_from_slice(bytes);
            Ok(bytes.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn one_unread_line_is_a_stall_with_nothing_else_sent_and_abort_discards_the_queue() {
        let open = Arc::new(AtomicBool::new(false));
        let seen = Arc::new(Mutex::new(Vec::new()));
        let sink = Gate {
            open: Arc::clone(&open),
            seen: Arc::clone(&seen),
        };
        let writer = Writer::spawn("gated", sink, None).unwrap();
        let stall = Duration::from_millis(100);
        writer.send(vec![b'a'; 9000], stall).unwrap();
        writer.send(vec![b'b'; 9000], stall).unwrap();
        assert!(!writer.stalled(stall), "fresh output is not a stall");
        thread::sleep(Duration::from_millis(200));
        assert!(
            writer.stalled(stall),
            "nothing was accepted for the stall timeout"
        );

        writer.abort();
        open.store(true, Ordering::SeqCst);
        assert_eq!(writer.finish(Duration::from_secs(5)), Drained::Delivered);
        let seen = seen.lock().unwrap();
        assert!(
            seen.iter().all(|&b| b == b'a'),
            "the queued line was discarded"
        );
        assert_eq!(seen.len(), 9000, "the line in flight was finished");
    }

    #[test]
    fn a_slow_reader_is_not_a_stalled_one() {
        let open = Arc::new(AtomicBool::new(true));
        let seen = Arc::new(Mutex::new(Vec::new()));
        let writer = Writer::spawn(
            "steady",
            Gate {
                open,
                seen: Arc::clone(&seen),
            },
            None,
        )
        .unwrap();
        for _ in 0..64 {
            writer
                .send(vec![b'x'; 1024], Duration::from_millis(100))
                .unwrap();
        }
        assert_eq!(writer.finish(Duration::from_secs(5)), Drained::Delivered);
        assert_eq!(seen.lock().unwrap().len(), 64 * 1024);
    }

    #[test]
    fn session_names_are_validated() {
        assert_eq!(session_name(Some("agent-7.a_b")).unwrap(), "agent-7.a_b");
        assert!(session_name(Some("../escape")).is_err());
        assert!(session_name(Some("")).is_err());
        assert!(session_name(Some(&"x".repeat(65))).is_err());
    }

    fn scratch_log(name: &str) -> PathBuf {
        let dir =
            std::env::temp_dir().join(format!("wolfgang-receipts-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir.join("r.jsonl")
    }

    fn verify(text: &str) {
        let mut head = Digest::ZERO;
        for line in text.lines() {
            let line: Value = serde_json::from_str(line).unwrap();
            head = head.chain(&canonical_bytes(&line["receipt"]));
            assert_eq!(line["chain"], json!(head.to_string()), "one unbroken chain");
        }
    }

    #[test]
    fn receipt_chains_continue_across_runs_and_detect_removed_prefixes() {
        let path = scratch_log("runs");
        for run in 0..2 {
            let mut log = ReceiptLog::open(&path).unwrap();
            log.append(&json!({ "run": run, "n": 0 })).unwrap();
            log.append(&json!({ "run": run, "n": 1 })).unwrap();
        }
        let text = std::fs::read_to_string(&path).unwrap();
        verify(&text);
        let without_first: Vec<&str> = text.lines().skip(1).collect();
        let first: Value = serde_json::from_str(without_first[0]).unwrap();
        let restarted = Digest::ZERO.chain(&canonical_bytes(&first["receipt"]));
        assert_ne!(first["chain"], json!(restarted.to_string()));
    }

    #[test]
    fn a_torn_receipt_is_cut_and_a_broken_end_is_refused() {
        let path = scratch_log("torn");
        let mut log = ReceiptLog::open(&path).unwrap();
        log.append(&json!({ "n": 0 })).unwrap();
        let mut file = std::fs::OpenOptions::new()
            .append(true)
            .open(&path)
            .unwrap();
        file.write_all(br#"{"chain":"sha256:ab"#).unwrap();
        drop(file);
        log.append(&json!({ "n": 1 })).unwrap();
        let text = std::fs::read_to_string(&path).unwrap();
        assert_eq!(text.lines().count(), 2);
        verify(&text);

        let forged = text.replace(
            &serde_json::from_str::<Value>(text.lines().last().unwrap()).unwrap()["chain"]
                .as_str()
                .unwrap()
                .to_owned(),
            "sha256:0000000000000000000000000000000000000000000000000000000000000001",
        );
        std::fs::write(&path, &forged).unwrap();
        let refused = log.append(&json!({ "n": 2 })).unwrap_err();
        assert_eq!(refused.kind(), io::ErrorKind::InvalidData);
        assert_eq!(
            std::fs::read_to_string(&path).unwrap(),
            forged,
            "nothing appended"
        );
    }

    #[test]
    fn a_file_that_is_not_a_receipt_log_is_never_changed() {
        // A whole first record whose newline was never written is kept too.
        let whole = {
            let path = scratch_log("unterminated");
            ReceiptLog::open(&path)
                .unwrap()
                .append(&json!({ "n": 0 }))
                .unwrap();
            let mut bytes = std::fs::read(&path).unwrap();
            bytes.pop();
            bytes
        };
        let unrelated: [&[u8]; 8] = [
            br#"{"server":{"name":"mail"},"tools":{}}"#,
            b"first line\nsecond line\n",
            b"{\"chain\":\"sha256:00\",\"receipt\":{}}\ntrailing words",
            b"{\"chain\":\"sha256:not-a-digest\",\"receipt\":{}}\n",
            // Even the start of a record proves nothing without a verified one before it.
            br#"{"chain":"sha256:0a"#,
            br#"{"chain":"sha256:not-a-digest"#,
            b"{",
            &whole,
        ];
        for (index, contents) in unrelated.into_iter().enumerate() {
            let path = scratch_log(&format!("unrelated-{index}"));
            std::fs::write(&path, contents).unwrap();
            let mut log = ReceiptLog::open(&path).unwrap();
            let refused = log.append(&json!({ "n": 0 })).unwrap_err();
            assert_eq!(refused.kind(), io::ErrorKind::InvalidData, "case {index}");
            assert_eq!(
                refused.to_string().contains("cut off mid-write"),
                matches!(index, 4 | 6 | 7),
                "case {index}: only what could start a record is called a possible one"
            );
            assert!(!refused.to_string().contains("remove"), "case {index}");
            assert_eq!(
                std::fs::read(&path).unwrap(),
                contents,
                "case {index} unchanged"
            );
        }

        // After a verified record, only a tail that could start a record is cut.
        for (index, torn) in [&br#"{"chain":"sha256:zz"#[..], b"{", b"{\"ch!"]
            .into_iter()
            .enumerate()
        {
            let path = scratch_log(&format!("torn-tail-{index}"));
            let mut log = ReceiptLog::open(&path).unwrap();
            log.append(&json!({ "n": 0 })).unwrap();
            let mut contents = std::fs::read(&path).unwrap();
            contents.extend_from_slice(torn);
            std::fs::write(&path, &contents).unwrap();
            let outcome = log.append(&json!({ "n": 1 }));
            let expected_cut = torn == b"{";
            assert_eq!(outcome.is_ok(), expected_cut, "tail {index}");
            if !expected_cut {
                assert_eq!(
                    std::fs::read(&path).unwrap(),
                    contents,
                    "tail {index} unchanged"
                );
            }
        }
    }

    #[test]
    fn record_starts_are_recognised_exactly() {
        let path = scratch_log("grammar");
        let mut log = ReceiptLog::open(&path).unwrap();
        let receipt = json!({"direction": "client_to_server", "reasons": ["a\"b\\c\u{1}"],
            "label": {"sources": [], "n": -1.5e3, "ok": true, "none": null}, "empty": {}, "list": []});
        log.append(&receipt).unwrap();
        let written = std::fs::read(&path).unwrap();
        let record = written.strip_suffix(b"\n").unwrap();
        for cut in 1..=record.len() {
            assert!(could_start_record(&record[..cut]), "cut at {cut}");
        }
        let digest = "0".repeat(64);
        let start = format!(r#"{{"chain":"sha256:{digest}","receipt":"#);
        for bad in [
            &br#"{"chain":"sha256:0g"#[..],
            br#"{"chain":"sha256:ABCD"#,
            br#"{"chain":"sha512:"#,
            br#"{"receipt":"#,
            b"x",
        ] {
            assert!(!could_start_record(bad), "{}", String::from_utf8_lossy(bad));
        }
        for bad in [
            "!",
            "[",
            r#"{"a"1"#,
            r#"{"a":1,}"#,
            r#"{"a":tru!"#,
            r#"{"a":"\x"#,
            "{\"a\":\"\u{1}\"",
            r#"{}}x"#,
            r#"{},"#,
            r#"{"a":[1}"#,
            r#"{"n":01"#,
            r#"{"n":1..2"#,
            r#"{"n":-}"#,
            r#"{"n":1e}"#,
            r#"{"n":1.}"#,
        ] {
            let torn = format!("{start}{bad}");
            assert!(!could_start_record(torn.as_bytes()), "{torn}");
        }
        let long = format!(r#"{{"chain":"sha256:{}0","#, "0".repeat(64));
        assert!(!could_start_record(long.as_bytes()), "65 hex digits");

        // Text is UTF-8; a cut may fall inside a character, a wrong byte may not.
        let text = |bytes: &[u8]| [start.as_bytes(), br#"{"s":""#, bytes].concat();
        assert!(could_start_record(&text("é".as_bytes())));
        assert!(could_start_record(&text(&"é".as_bytes()[..1])));
        assert!(!could_start_record(&text(&[0xff])));
        assert!(!could_start_record(&text(&[0xc3, b'x'])));
        assert!(
            !could_start_record(&text(&[0xed, 0xa0, 0x80])),
            "a surrogate"
        );
        // Only escapes the writer emits: a surrogate escape, which the reader refuses alone, or
        // one the writer never spells, proves the tail foreign.
        for foreign in [
            r"\ud800", r"\udc00", r"\u0020", r"\u001F", r"\u0009", r"\u000a", r"\/",
        ] {
            assert!(!could_start_record(&text(foreign.as_bytes())), "{foreign}");
        }
        for written in [r"\u001f", r"\u00", r"\u"] {
            assert!(could_start_record(&text(written.as_bytes())), "{written}");
        }
    }

    #[test]
    fn a_failed_stop_outranks_and_keeps_the_failure_it_came_with() {
        let failed = || Err::<(), _>(io::Error::other("kill failed"));
        let kept = conclude::<()>(Err(RuntimeError::Stalled(Peer::Client)), failed()).unwrap_err();
        let RuntimeError::Containment {
            after: Some(after), ..
        } = &kept
        else {
            panic!("{kept:?}");
        };
        assert!(matches!(**after, RuntimeError::Stalled(Peer::Client)));
        assert!(
            kept.to_string().contains("client stopped reading"),
            "{kept}"
        );
        assert!(matches!(
            conclude(Ok(()), failed()),
            Err(RuntimeError::Containment { after: None, .. })
        ));
        assert!(matches!(
            conclude::<()>(Err(RuntimeError::Stalled(Peer::Server)), Ok(())),
            Err(RuntimeError::Stalled(Peer::Server))
        ));
    }

    #[test]
    fn a_torn_record_with_an_impossible_receipt_is_left_alone() {
        let path = scratch_log("impossible");
        let mut log = ReceiptLog::open(&path).unwrap();
        log.append(&json!({ "n": 0 })).unwrap();
        let mut contents = std::fs::read(&path).unwrap();
        contents.extend_from_slice(
            format!(r#"{{"chain":"sha256:{}","receipt":!"#, "a".repeat(64)).as_bytes(),
        );
        std::fs::write(&path, &contents).unwrap();
        assert!(log.append(&json!({ "n": 1 })).is_err());
        assert_eq!(std::fs::read(&path).unwrap(), contents);

        let path = scratch_log("possible");
        let mut log = ReceiptLog::open(&path).unwrap();
        log.append(&json!({ "n": 0 })).unwrap();
        let mut contents = std::fs::read(&path).unwrap();
        contents.extend_from_slice(
            format!(r#"{{"chain":"sha256:{}","receipt":{{"n":"#, "a".repeat(64)).as_bytes(),
        );
        std::fs::write(&path, &contents).unwrap();
        log.append(&json!({ "n": 1 })).unwrap();
        verify(&std::fs::read_to_string(&path).unwrap());
    }

    #[cfg(unix)]
    #[test]
    fn stopping_a_server_reaches_its_group_and_a_failed_signal_is_an_error() {
        let mut command = Command::new("/bin/sh");
        command.args(["-c", "sleep 30 & sleep 30"]);
        let mut server = Server::spawn(command).unwrap();
        let started = Instant::now();
        server.stop(Duration::ZERO).unwrap();
        assert!(server.status().is_ok());
        assert!(started.elapsed() < Duration::from_secs(5));
        assert!(
            server.stop(Duration::ZERO).is_ok(),
            "stopping twice signals once"
        );
        // No process group has this id: the signal reaches nobody, and that is reported.
        assert!(signal_group(999_999_999).is_err());
    }

    #[test]
    fn a_reader_draining_a_large_frame_slowly_shows_progress() {
        /// Takes every byte it is given, two milliseconds per KiB, as a blocking pipe would.
        struct Slow(Arc<Mutex<usize>>);
        impl Write for Slow {
            fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
                let kib = u32::try_from(bytes.len().div_ceil(1024)).unwrap();
                thread::sleep(Duration::from_millis(2) * kib);
                *self.0.lock().unwrap() += bytes.len();
                Ok(bytes.len())
            }
            fn flush(&mut self) -> io::Result<()> {
                Ok(())
            }
        }
        let taken = Arc::new(Mutex::new(0));
        let writer = Writer::spawn("slow", Slow(Arc::clone(&taken)), None).unwrap();
        let stall = Duration::from_millis(100);
        let frame = 512 * 1024;
        writer.send(vec![b'x'; frame], stall).unwrap();
        while *taken.lock().unwrap() < frame {
            assert!(
                !writer.stalled(stall),
                "a draining reader was taken for a stalled one"
            );
            thread::sleep(Duration::from_millis(10));
        }
        assert_eq!(writer.finish(Duration::from_secs(5)), Drained::Delivered);
    }

    #[cfg(unix)]
    #[test]
    fn receipt_log_enforces_0600_and_refuses_symlinks() {
        use std::os::unix::fs::{PermissionsExt, symlink};

        let dir = std::env::temp_dir().join(format!(
            "wolfgang-mcp-runtime-receipts-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let path = dir.join("audit.jsonl");
        let mut log = ReceiptLog::open(&path).unwrap();
        log.append(&json!({"direction": "c2s", "verdict": "forwarded"}))
            .unwrap();
        let mode = std::fs::metadata(&path).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600);
        let lock_mode = std::fs::metadata(path.with_extension("lock"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(lock_mode, 0o600);

        let link = dir.join("symlink.jsonl");
        symlink(&path, &link).unwrap();
        assert!(ReceiptLog::open(&link).is_err());

        let lock_link_base = dir.join("lock-link.jsonl");
        symlink(&path, lock_link_base.with_extension("lock")).unwrap();
        assert!(ReceiptLog::open(&lock_link_base).is_err());

        let _ = std::fs::remove_dir_all(&dir);
    }
}
