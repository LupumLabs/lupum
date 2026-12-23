//! Dedicated OS-thread persistence worker for shared spoor ledgers and hash-chained receipt logs.
//!
//! Keeps blocking filesystem locks, `sync_data`, and Unix-socket I/O completely off Tokio runtime
//! threads, enforces bounded deadlines and cancellation during lock acquisition so timed-out
//! commands never execute late or strand background OS threads, and preserves exact compatibility
//! with `wolfgang-mcp`'s `<session>.spoor.jsonl` ledger and `{"chain":"sha256:...","receipt":...}`
//! receipt formats.

use std::{
    fs::{File, OpenOptions},
    io::{self, BufRead, BufReader, Read, Seek, SeekFrom, Write},
    path::{Path, PathBuf},
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
        mpsc as std_mpsc,
    },
    thread,
    time::{Duration, Instant},
};

use serde_json::{Value, json};
use tokio::sync::oneshot;
#[cfg(unix)]
use wolfgang_mcp::daemon::DaemonLedger;
use wolfgang_mcp::{
    canon::{Digest, canonical_bytes},
    ledger::{CatchUp, MAX_LINE_BYTES, TAMPERED},
    policy::SourceRegistry,
    receipt::{Receipt, label_json},
    strict::{self, JsonLimits},
};
use wolves::{DataClassification, Integrity, SourceSet, Spoor};

use crate::{RemoteLedgerConfig, RemoteMcpError};

/// Bounded queue depth for commands handed to the dedicated persistence OS thread.
const WORKER_QUEUE_CAPACITY: usize = 64;
/// Tail window inspected when verifying/recovering the receipt log chain (matches `wolfgang-mcp`).
const RECEIPT_TAIL_WINDOW: u64 = 64 * 1024;
/// Poll interval while waiting on a contended sidecar lock under deadline and cancellation.
const LOCK_POLL_INTERVAL: Duration = Duration::from_millis(5);

enum WorkerCommand {
    LedgerCatchUp {
        registry: SourceRegistry,
        deadline: Instant,
        reply: oneshot::Sender<Result<CatchUp, RemoteMcpError>>,
    },
    LedgerAppend {
        spoor: Spoor,
        registry: SourceRegistry,
        deadline: Instant,
        reply: oneshot::Sender<Result<CatchUp, RemoteMcpError>>,
    },
    AppendReceipts {
        records: Vec<Value>,
        deadline: Instant,
        reply: oneshot::Sender<Result<(), RemoteMcpError>>,
    },
}

struct WorkerOwner {
    cancelled: Arc<AtomicBool>,
    #[cfg(test)]
    handle: std::sync::Mutex<Option<thread::JoinHandle<()>>>,
}

impl Drop for WorkerOwner {
    fn drop(&mut self) {
        self.cancelled.store(true, Ordering::Release);
    }
}

/// Async handle to the dedicated persistence OS thread managing ledger and receipt operations.
pub(crate) struct PersistenceClient {
    tx: Option<std_mpsc::SyncSender<WorkerCommand>>,
    owner: Arc<WorkerOwner>,
    has_ledger: bool,
    has_receipts: bool,
    op_timeout: Duration,
}

impl Drop for PersistenceClient {
    fn drop(&mut self) {
        self.owner.cancelled.store(true, Ordering::Release);
        self.tx.take();
    }
}

enum LedgerBackend {
    File(DeadlineFileLedger),
    #[cfg(unix)]
    Daemon(DaemonLedger),
}

impl LedgerBackend {
    fn catch_up(
        &mut self,
        registry: &SourceRegistry,
        deadline: Instant,
        cancelled: &AtomicBool,
        is_abandoned: &dyn Fn() -> bool,
    ) -> Result<CatchUp, RemoteMcpError> {
        match self {
            Self::File(ledger) => ledger.catch_up(registry, deadline, cancelled, is_abandoned),
            #[cfg(unix)]
            Self::Daemon(daemon) => daemon
                .catch_up(registry)
                .map_err(|e| RemoteMcpError::Ledger(e.to_string())),
        }
    }

    fn append(
        &mut self,
        spoor: Spoor,
        registry: &SourceRegistry,
        deadline: Instant,
        cancelled: &AtomicBool,
        is_abandoned: &dyn Fn() -> bool,
    ) -> Result<CatchUp, RemoteMcpError> {
        match self {
            Self::File(ledger) => ledger.append(spoor, registry, deadline, cancelled, is_abandoned),
            #[cfg(unix)]
            Self::Daemon(daemon) => daemon
                .append(spoor, registry)
                .map_err(|e| RemoteMcpError::Ledger(e.to_string())),
        }
    }
}

impl PersistenceClient {
    /// Opens configured ledger/receipt backends and spawns the dedicated persistence OS thread.
    pub(crate) async fn open(
        ledger_cfg: RemoteLedgerConfig,
        receipts_path: Option<PathBuf>,
        op_timeout: Duration,
    ) -> Result<Self, RemoteMcpError> {
        let open_deadline = Instant::now()
            .checked_add(op_timeout)
            .ok_or(RemoteMcpError::InvalidOption("timeout overflows clock"))?;
        let has_ledger = !matches!(ledger_cfg, RemoteLedgerConfig::None);
        let has_receipts = receipts_path.is_some();

        // Validate session name and platform support eagerly before spawning.
        match &ledger_cfg {
            RemoteLedgerConfig::None => {}
            RemoteLedgerConfig::FileDir { session, .. } => {
                if !wolfgang_mcp::daemon::is_valid_session_name(session) {
                    return Err(RemoteMcpError::InvalidOption("invalid --session name"));
                }
            }
            RemoteLedgerConfig::Socket { session, .. } => {
                if !wolfgang_mcp::daemon::is_valid_session_name(session) {
                    return Err(RemoteMcpError::InvalidOption("invalid --session name"));
                }
                #[cfg(not(unix))]
                return Err(RemoteMcpError::UnsupportedLedgerSocket);
            }
        }

        let cancelled = Arc::new(AtomicBool::new(false));
        let worker_cancelled = Arc::clone(&cancelled);
        let (tx, rx) = std_mpsc::sync_channel::<WorkerCommand>(WORKER_QUEUE_CAPACITY);
        let (init_tx, init_rx) = oneshot::channel::<Result<(), RemoteMcpError>>();

        let handle = thread::Builder::new()
            .name("wolfgang-http-persist".into())
            .spawn(move || {
                let mut ledger = match open_ledger_blocking(ledger_cfg, op_timeout, open_deadline) {
                    Ok(backend) => backend,
                    Err(err) => {
                        let _ = init_tx.send(Err(err));
                        return;
                    }
                };
                let mut receipts = match receipts_path {
                    Some(path) => match ReceiptLog::open(&path, open_deadline, &worker_cancelled) {
                        Ok(log) => Some(log),
                        Err(err) => {
                            let _ = init_tx.send(Err(err));
                            return;
                        }
                    },
                    None => None,
                };
                if init_tx.send(Ok(())).is_err() {
                    return;
                }

                while let Ok(cmd) = rx.recv() {
                    if worker_cancelled.load(Ordering::Acquire) {
                        break;
                    }
                    match cmd {
                        WorkerCommand::LedgerCatchUp {
                            registry,
                            deadline,
                            reply,
                        } => {
                            if reply.is_closed() {
                                continue;
                            }
                            if Instant::now() >= deadline {
                                let _ = reply.send(Err(RemoteMcpError::Ledger(
                                    "ledger catch-up timed out before starting".into(),
                                )));
                                continue;
                            }
                            let res = match ledger.as_mut() {
                                Some(backend) => backend.catch_up(
                                    &registry,
                                    deadline,
                                    &worker_cancelled,
                                    &|| reply.is_closed(),
                                ),
                                None => Ok(CatchUp {
                                    evidence: None,
                                    tampered: false,
                                }),
                            };
                            let _ = reply.send(res);
                        }
                        WorkerCommand::LedgerAppend {
                            spoor,
                            registry,
                            deadline,
                            reply,
                        } => {
                            if reply.is_closed() {
                                continue;
                            }
                            if Instant::now() >= deadline {
                                let _ = reply.send(Err(RemoteMcpError::Ledger(
                                    "ledger commit timed out before starting".into(),
                                )));
                                continue;
                            }
                            let res = match ledger.as_mut() {
                                Some(backend) => backend.append(
                                    spoor,
                                    &registry,
                                    deadline,
                                    &worker_cancelled,
                                    &|| reply.is_closed(),
                                ),
                                None => Ok(CatchUp {
                                    evidence: None,
                                    tampered: false,
                                }),
                            };
                            let _ = reply.send(res);
                        }
                        WorkerCommand::AppendReceipts {
                            records,
                            deadline,
                            reply,
                        } => {
                            if reply.is_closed() {
                                continue;
                            }
                            if Instant::now() >= deadline {
                                let _ = reply.send(Err(RemoteMcpError::Receipts(
                                    "receipt write timed out before starting".into(),
                                )));
                                continue;
                            }
                            let res = match receipts.as_mut() {
                                Some(log) => {
                                    log.append_batch(&records, deadline, &worker_cancelled, &|| {
                                        reply.is_closed()
                                    })
                                }
                                None => Ok(()),
                            };
                            let _ = reply.send(res);
                        }
                    }
                }
            })
            .map_err(RemoteMcpError::Io)?;

        let owner = Arc::new(WorkerOwner {
            cancelled,
            #[cfg(test)]
            handle: std::sync::Mutex::new(Some(handle)),
        });
        #[cfg(not(test))]
        let _ = handle;

        match tokio::time::timeout(op_timeout, init_rx).await {
            Ok(Ok(Ok(()))) => Ok(Self {
                tx: Some(tx),
                owner,
                has_ledger,
                has_receipts,
                op_timeout,
            }),
            Ok(Ok(Err(err))) => {
                owner.cancelled.store(true, Ordering::Release);
                Err(err)
            }
            Ok(Err(_)) => {
                owner.cancelled.store(true, Ordering::Release);
                Err(RemoteMcpError::Ledger(
                    "persistence worker exited during initialization".into(),
                ))
            }
            Err(_) => {
                owner.cancelled.store(true, Ordering::Release);
                Err(RemoteMcpError::Ledger(
                    "timed out opening shared ledger or receipt log".into(),
                ))
            }
        }
    }

    pub(crate) fn has_ledger(&self) -> bool {
        self.has_ledger
    }

    pub(crate) fn has_receipts(&self) -> bool {
        self.has_receipts
    }

    /// Signals any in-progress lock wait on the persistence OS thread to abort promptly.
    pub(crate) fn cancel_handle(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.owner.cancelled)
    }

    pub(crate) async fn ledger_catch_up(
        &self,
        registry: &SourceRegistry,
    ) -> Result<CatchUp, RemoteMcpError> {
        if !self.has_ledger {
            return Ok(CatchUp {
                evidence: None,
                tampered: false,
            });
        }
        let deadline = Instant::now()
            .checked_add(self.op_timeout)
            .ok_or(RemoteMcpError::InvalidOption("timeout overflows clock"))?;
        let tx = self
            .tx
            .as_ref()
            .ok_or_else(|| RemoteMcpError::Ledger("persistence worker stopped".into()))?;
        let (reply_tx, reply_rx) = oneshot::channel();
        tx.try_send(WorkerCommand::LedgerCatchUp {
            registry: registry.clone(),
            deadline,
            reply: reply_tx,
        })
        .map_err(|_| RemoteMcpError::Ledger("persistence worker busy or stopped".into()))?;
        tokio::time::timeout(self.op_timeout, reply_rx)
            .await
            .map_err(|_| RemoteMcpError::Ledger("ledger catch-up timed out".into()))?
            .map_err(|_| RemoteMcpError::Ledger("persistence worker stopped".into()))?
    }

    pub(crate) async fn ledger_append(
        &self,
        spoor: Spoor,
        registry: &SourceRegistry,
    ) -> Result<CatchUp, RemoteMcpError> {
        if !self.has_ledger {
            return Ok(CatchUp {
                evidence: None,
                tampered: false,
            });
        }
        let deadline = Instant::now()
            .checked_add(self.op_timeout)
            .ok_or(RemoteMcpError::InvalidOption("timeout overflows clock"))?;
        let tx = self
            .tx
            .as_ref()
            .ok_or_else(|| RemoteMcpError::Ledger("persistence worker stopped".into()))?;
        let (reply_tx, reply_rx) = oneshot::channel();
        tx.try_send(WorkerCommand::LedgerAppend {
            spoor,
            registry: registry.clone(),
            deadline,
            reply: reply_tx,
        })
        .map_err(|_| RemoteMcpError::Ledger("persistence worker busy or stopped".into()))?;
        tokio::time::timeout(self.op_timeout, reply_rx)
            .await
            .map_err(|_| RemoteMcpError::Ledger("ledger commit timed out".into()))?
            .map_err(|_| RemoteMcpError::Ledger("persistence worker stopped".into()))?
    }

    pub(crate) async fn append_receipts(
        &self,
        receipts: &[Receipt],
        registry: &SourceRegistry,
    ) -> Result<(), RemoteMcpError> {
        if !self.has_receipts || receipts.is_empty() {
            return Ok(());
        }
        let deadline = Instant::now()
            .checked_add(self.op_timeout)
            .ok_or(RemoteMcpError::InvalidOption("timeout overflows clock"))?;
        let tx = self
            .tx
            .as_ref()
            .ok_or_else(|| RemoteMcpError::Receipts("persistence worker stopped".into()))?;
        let records: Vec<Value> = receipts.iter().map(|r| r.to_json(registry)).collect();
        let (reply_tx, reply_rx) = oneshot::channel();
        tx.try_send(WorkerCommand::AppendReceipts {
            records,
            deadline,
            reply: reply_tx,
        })
        .map_err(|_| RemoteMcpError::Receipts("persistence worker busy or stopped".into()))?;
        tokio::time::timeout(self.op_timeout, reply_rx)
            .await
            .map_err(|_| RemoteMcpError::Receipts("receipt write timed out".into()))?
            .map_err(|_| RemoteMcpError::Receipts("persistence worker stopped".into()))?
    }

    #[cfg(test)]
    fn shutdown_and_join(mut self) -> thread::Result<()> {
        self.owner.cancelled.store(true, Ordering::Release);
        self.tx.take();
        let handle = self
            .owner
            .handle
            .lock()
            .unwrap_or_else(|p| p.into_inner())
            .take();
        if let Some(h) = handle {
            h.join()?;
        }
        Ok(())
    }
}

fn open_ledger_blocking(
    config: RemoteLedgerConfig,
    io_timeout: Duration,
    _open_deadline: Instant,
) -> Result<Option<LedgerBackend>, RemoteMcpError> {
    match config {
        RemoteLedgerConfig::None => Ok(None),
        RemoteLedgerConfig::FileDir { dir, session } => {
            std::fs::create_dir_all(&dir).map_err(|e| RemoteMcpError::Ledger(e.to_string()))?;
            let path = dir.join(format!("{session}.spoor.jsonl"));
            let ledger = DeadlineFileLedger::open(&path)?;
            Ok(Some(LedgerBackend::File(ledger)))
        }
        RemoteLedgerConfig::Socket { path, session } => {
            #[cfg(unix)]
            {
                let daemon = DaemonLedger::connect_with_timeout(&path, session, io_timeout)
                    .map_err(|e| RemoteMcpError::Ledger(e.to_string()))?;
                Ok(Some(LedgerBackend::Daemon(daemon)))
            }
            #[cfg(not(unix))]
            {
                let _ = (path, session, io_timeout);
                Err(RemoteMcpError::UnsupportedLedgerSocket)
            }
        }
    }
}

/// File-backed shared spoor ledger compatible with `wolfgang_mcp::ledger::Ledger` that bounds
/// every sidecar lock acquisition by caller deadline and cancellation flag.
struct DeadlineFileLedger {
    path: PathBuf,
    lock_path: PathBuf,
    offset: u64,
    head: Digest,
}

impl DeadlineFileLedger {
    fn open(path: &Path) -> Result<Self, RemoteMcpError> {
        let lock_path = path.with_extension("lock");
        let _ = open_regular_file(path, true, false, true, true)
            .map_err(|e| RemoteMcpError::Ledger(e.to_string()))?;
        let _ = open_regular_file(&lock_path, true, false, true, true)
            .map_err(|e| RemoteMcpError::Ledger(e.to_string()))?;
        Ok(Self {
            path: path.to_owned(),
            lock_path,
            offset: 0,
            head: Digest::ZERO,
        })
    }

    fn catch_up(
        &mut self,
        registry: &SourceRegistry,
        deadline: Instant,
        cancelled: &AtomicBool,
        is_abandoned: &dyn Fn() -> bool,
    ) -> Result<CatchUp, RemoteMcpError> {
        let lock = open_regular_file(&self.lock_path, true, false, false, false)
            .map_err(|e| RemoteMcpError::Ledger(e.to_string()))?;
        lock_shared_bounded(&lock, deadline, cancelled, is_abandoned)
            .map_err(|e| RemoteMcpError::Ledger(e.to_string()))?;
        let res = self.read_new(registry, deadline, cancelled, is_abandoned);
        let _ = lock.unlock();
        res.map_err(|e| RemoteMcpError::Ledger(e.to_string()))
    }

    fn append(
        &mut self,
        spoor: Spoor,
        registry: &SourceRegistry,
        deadline: Instant,
        cancelled: &AtomicBool,
        is_abandoned: &dyn Fn() -> bool,
    ) -> Result<CatchUp, RemoteMcpError> {
        let lock = open_regular_file(&self.lock_path, true, false, true, true)
            .map_err(|e| RemoteMcpError::Ledger(e.to_string()))?;
        lock_exclusive_bounded(&lock, deadline, cancelled, is_abandoned, "ledger")
            .map_err(|e| RemoteMcpError::Ledger(e.to_string()))?;
        let res = (|| {
            check_not_expired(deadline, cancelled, is_abandoned, "ledger commit")?;
            let caught = self.read_new(registry, deadline, cancelled, is_abandoned)?;
            let line = json!({
                "prev": self.head.to_string(),
                "spoor": label_json(spoor, registry),
            });
            let mut bytes = serde_json::to_vec(&line).map_err(io::Error::other)?;
            bytes.push(b'\n');
            let mut file = open_regular_file(&self.path, true, true, false, false)?;
            // Final check immediately before mutating the file (truncation or append) so a caller
            // that timed out or dropped during replay/serialization never causes a late write.
            check_not_expired(deadline, cancelled, is_abandoned, "ledger commit")?;
            if !caught.tampered && file.metadata()?.len() > self.offset {
                file.set_len(self.offset)?;
            }
            file.seek(SeekFrom::End(0))?;
            file.write_all(&bytes)?;
            file.sync_data()?;
            self.head = Digest::of_bytes(&bytes[..bytes.len() - 1]);
            self.offset = file.metadata()?.len();
            Ok::<CatchUp, io::Error>(caught)
        })();
        let _ = lock.unlock();
        res.map_err(|e| RemoteMcpError::Ledger(e.to_string()))
    }

    fn read_new(
        &mut self,
        registry: &SourceRegistry,
        deadline: Instant,
        cancelled: &AtomicBool,
        is_abandoned: &dyn Fn() -> bool,
    ) -> io::Result<CatchUp> {
        check_not_expired(deadline, cancelled, is_abandoned, "ledger replay")?;
        let mut file = open_regular_file(&self.path, true, false, false, false)?;
        let len = file.metadata()?.len();
        if len < self.offset {
            return Ok(Self::tamper());
        }
        file.seek(SeekFrom::Start(self.offset))?;
        self.read_from(
            BufReader::new(file.take(len - self.offset)),
            registry,
            deadline,
            cancelled,
            is_abandoned,
        )
    }

    fn read_from<R: BufRead>(
        &mut self,
        mut reader: R,
        registry: &SourceRegistry,
        deadline: Instant,
        cancelled: &AtomicBool,
        is_abandoned: &dyn Fn() -> bool,
    ) -> io::Result<CatchUp> {
        let mut head = self.head;
        let mut offset = self.offset;
        let mut evidence: Option<Spoor> = None;
        let mut raw = Vec::new();
        loop {
            check_not_expired(deadline, cancelled, is_abandoned, "ledger replay")?;
            raw.clear();
            let cap = MAX_LINE_BYTES as u64 + 1;
            let read = (&mut reader).take(cap).read_until(b'\n', &mut raw)?;
            if read == 0 {
                break;
            }
            let Some(line) = raw.strip_suffix(b"\n") else {
                if raw.len() > MAX_LINE_BYTES {
                    return Ok(Self::tamper());
                }
                break;
            };
            let Some((prev, spoor)) = parse_ledger_line(line, registry) else {
                return Ok(Self::tamper());
            };
            if prev != head {
                return Ok(Self::tamper());
            }
            evidence = Some(evidence.map_or(spoor, |e| e.join(spoor)));
            head = Digest::of_bytes(line);
            offset += read as u64;
        }
        self.head = head;
        self.offset = offset;
        Ok(CatchUp {
            evidence,
            tampered: false,
        })
    }

    fn tamper() -> CatchUp {
        CatchUp {
            evidence: Some(TAMPERED),
            tampered: true,
        }
    }
}

fn check_not_expired(
    deadline: Instant,
    cancelled: &AtomicBool,
    is_abandoned: &dyn Fn() -> bool,
    op: &'static str,
) -> io::Result<()> {
    if cancelled.load(Ordering::Acquire) {
        return Err(io::Error::new(
            io::ErrorKind::Interrupted,
            format!("{op} cancelled"),
        ));
    }
    if is_abandoned() || Instant::now() >= deadline {
        return Err(io::Error::new(
            io::ErrorKind::TimedOut,
            format!("{op} expired before completion"),
        ));
    }
    Ok(())
}

fn parse_ledger_line(line: &[u8], registry: &SourceRegistry) -> Option<(Digest, Spoor)> {
    // Use `wolfgang_mcp::strict::parse` so duplicate keys at any depth (including after JSON
    // escape decoding) are rejected identically to `wolfgang-mcp`'s typed serde decoder.
    let value: Value = strict::parse(line, JsonLimits::DEFAULT).ok()?;
    let obj = value.as_object()?;
    if obj.len() != 2 {
        return None;
    }
    let prev: Digest = obj.get("prev")?.as_str()?.parse().ok()?;
    let spoor_obj = obj.get("spoor")?.as_object()?;
    if spoor_obj.len() != 3 {
        return None;
    }
    let confidentiality = match spoor_obj.get("confidentiality")?.as_str()? {
        "public" => DataClassification::Public,
        "internal" => DataClassification::Internal,
        "confidential" => DataClassification::Confidential,
        "restricted" => DataClassification::Restricted,
        _ => return None,
    };
    let integrity = match spoor_obj.get("integrity")?.as_str()? {
        "untrusted" => Integrity::Untrusted,
        "trusted" => Integrity::Trusted,
        _ => return None,
    };
    let source_list = spoor_obj.get("sources")?.as_array()?;
    let mut sources = SourceSet::EMPTY;
    for entry in source_list {
        let name = entry.as_str()?;
        if let Some(id) = registry.id(name) {
            sources = sources.with(id);
        }
    }
    Some((prev, Spoor::new(confidentiality, integrity, sources)))
}

/// Cross-process locked, tamper-evident receipt log compatible with `wolfgang-mcp`'s
/// `{"chain":"sha256:<hex>","receipt":...}` JSONL format.
pub(crate) struct ReceiptLog {
    path: PathBuf,
    lock_path: PathBuf,
}

impl ReceiptLog {
    pub(crate) fn open(
        path: &Path,
        deadline: Instant,
        cancelled: &AtomicBool,
    ) -> Result<Self, RemoteMcpError> {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            std::fs::create_dir_all(parent).map_err(|e| RemoteMcpError::Receipts(e.to_string()))?;
        }
        let lock_path = path.with_extension("lock");
        let _ = open_regular_file(path, true, false, true, true)
            .map_err(|e| RemoteMcpError::Receipts(e.to_string()))?;
        let lock = open_regular_file(&lock_path, true, false, true, true)
            .map_err(|e| RemoteMcpError::Receipts(e.to_string()))?;
        lock_exclusive_bounded(&lock, deadline, cancelled, &|| false, "receipt log")
            .map_err(|e| RemoteMcpError::Receipts(e.to_string()))?;
        let verify_res = (|| {
            let mut file = open_regular_file(path, true, true, false, false)?;
            let _ = settle_tail(&mut file, deadline, cancelled, &|| false)?;
            Ok::<(), io::Error>(())
        })();
        let _ = lock.unlock();
        verify_res.map_err(|e| RemoteMcpError::Receipts(e.to_string()))?;
        Ok(Self {
            path: path.to_owned(),
            lock_path,
        })
    }

    pub(crate) fn append_batch(
        &mut self,
        receipts: &[Value],
        deadline: Instant,
        cancelled: &AtomicBool,
        is_abandoned: &dyn Fn() -> bool,
    ) -> Result<(), RemoteMcpError> {
        if receipts.is_empty() {
            return Ok(());
        }
        let lock = open_regular_file(&self.lock_path, true, false, true, true)
            .map_err(|e| RemoteMcpError::Receipts(e.to_string()))?;
        lock_exclusive_bounded(&lock, deadline, cancelled, is_abandoned, "receipt log")
            .map_err(|e| RemoteMcpError::Receipts(e.to_string()))?;
        let res = (|| {
            check_not_expired(deadline, cancelled, is_abandoned, "receipt write")?;
            let mut file = open_regular_file(&self.path, true, true, false, false)?;
            let mut head = settle_tail(&mut file, deadline, cancelled, is_abandoned)?;
            let mut out = Vec::new();
            for receipt in receipts {
                check_not_expired(deadline, cancelled, is_abandoned, "receipt write")?;
                let chain = head.chain(&canonical_bytes(receipt));
                let record = json!({ "chain": chain.to_string(), "receipt": receipt });
                let bytes = serde_json::to_vec(&record).map_err(io::Error::other)?;
                out.extend_from_slice(&bytes);
                out.push(b'\n');
                head = chain;
            }
            check_not_expired(deadline, cancelled, is_abandoned, "receipt write")?;
            file.seek(SeekFrom::End(0))?;
            file.write_all(&out)?;
            file.flush()?;
            Ok::<(), io::Error>(())
        })();
        let _ = lock.unlock();
        res.map_err(|e| RemoteMcpError::Receipts(e.to_string()))
    }
}

fn open_regular_file(
    path: &Path,
    read: bool,
    write: bool,
    append: bool,
    create: bool,
) -> io::Result<File> {
    match std::fs::symlink_metadata(path) {
        Ok(meta) if !meta.file_type().is_file() => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "persistence path is not a regular file",
            ));
        }
        Ok(_) => {}
        Err(err) if err.kind() == io::ErrorKind::NotFound => {}
        Err(err) => return Err(err),
    }
    let mut opts = OpenOptions::new();
    opts.read(read).write(write).append(append).create(create);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    let file = opts.open(path)?;
    let fd_meta = file.metadata()?;
    if !fd_meta.file_type().is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "opened persistence descriptor is not a regular file",
        ));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let link_meta = std::fs::symlink_metadata(path)?;
        if !link_meta.file_type().is_file()
            || link_meta.dev() != fd_meta.dev()
            || link_meta.ino() != fd_meta.ino()
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "persistence path changed during open",
            ));
        }
    }
    Ok(file)
}

fn lock_shared_bounded(
    file: &File,
    deadline: Instant,
    cancelled: &AtomicBool,
    is_abandoned: &dyn Fn() -> bool,
) -> io::Result<()> {
    loop {
        if cancelled.load(Ordering::Acquire) {
            return Err(io::Error::new(
                io::ErrorKind::Interrupted,
                "ledger shared lock cancelled",
            ));
        }
        if is_abandoned() || Instant::now() >= deadline {
            return Err(io::Error::new(
                io::ErrorKind::TimedOut,
                "timed out waiting for ledger shared lock",
            ));
        }
        match file.try_lock_shared() {
            Ok(()) => return Ok(()),
            Err(std::fs::TryLockError::WouldBlock) => {
                let rem = deadline.saturating_duration_since(Instant::now());
                if rem.is_zero() {
                    return Err(io::Error::new(
                        io::ErrorKind::TimedOut,
                        "timed out waiting for ledger shared lock",
                    ));
                }
                thread::sleep(rem.min(LOCK_POLL_INTERVAL));
            }
            Err(std::fs::TryLockError::Error(err)) => return Err(err),
        }
    }
}

fn lock_exclusive_bounded(
    file: &File,
    deadline: Instant,
    cancelled: &AtomicBool,
    is_abandoned: &dyn Fn() -> bool,
    kind: &'static str,
) -> io::Result<()> {
    loop {
        if cancelled.load(Ordering::Acquire) {
            return Err(io::Error::new(
                io::ErrorKind::Interrupted,
                format!("{kind} exclusive lock cancelled"),
            ));
        }
        if is_abandoned() || Instant::now() >= deadline {
            return Err(io::Error::new(
                io::ErrorKind::TimedOut,
                format!("timed out waiting for {kind} exclusive lock"),
            ));
        }
        match file.try_lock() {
            Ok(()) => return Ok(()),
            Err(std::fs::TryLockError::WouldBlock) => {
                let rem = deadline.saturating_duration_since(Instant::now());
                if rem.is_zero() {
                    return Err(io::Error::new(
                        io::ErrorKind::TimedOut,
                        format!("timed out waiting for {kind} exclusive lock"),
                    ));
                }
                thread::sleep(rem.min(LOCK_POLL_INTERVAL));
            }
            Err(std::fs::TryLockError::Error(err)) => return Err(err),
        }
    }
}

/// Continues the exact `wolfgang-mcp` receipt chain format (`{"chain":"sha256:...","receipt":...}`)
/// verifying the last link and cutting a torn trailing partial record start only when every byte
/// could be a valid prefix of a compact JSON receipt record.
fn settle_tail(
    file: &mut File,
    deadline: Instant,
    cancelled: &AtomicBool,
    is_abandoned: &dyn Fn() -> bool,
) -> io::Result<Digest> {
    let refuse = |what: &str| io::Error::new(io::ErrorKind::InvalidData, what.to_owned());
    let len = file.metadata()?.len();
    if len == 0 {
        return Ok(Digest::ZERO);
    }
    let start = len.saturating_sub(RECEIPT_TAIL_WINDOW);
    file.seek(SeekFrom::Start(start))?;
    let mut tail = Vec::new();
    file.read_to_end(&mut tail)?;
    let Some(end) = tail.iter().rposition(|&b| b == b'\n') else {
        return Err(refuse("the file holds no complete receipt record"));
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
        check_not_expired(deadline, cancelled, is_abandoned, "receipt tail recovery")?;
        file.set_len(start + end as u64 + 1)?;
    }
    Ok(chain)
}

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
        ValueOrClose,
        Key,
        KeyOrClose,
        Colon,
        Next,
    }
    if bytes.first().is_some_and(|&b| b != b'{') {
        return false;
    }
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

#[cfg(test)]
mod tests {
    use super::*;
    use wolfgang_mcp::policy::Policy;

    #[test]
    fn receipt_log_verifies_wolfgang_chain_handles_concurrent_appends_refuses_symlinks_and_preserves_malformed_tail()
     {
        let dir =
            std::env::temp_dir().join(format!("wolfgang-http-receipt-log-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("receipts.jsonl");
        let cancelled = AtomicBool::new(false);
        let dl = || Instant::now() + Duration::from_secs(2);

        // Broken chain fails closed.
        std::fs::write(
            &path,
            "{\"chain\":\"sha256:ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff\",\"receipt\":{}}\n",
        )
        .unwrap();
        assert!(ReceiptLog::open(&path, dl(), &cancelled).is_err());

        // Start clean and perform concurrent appends from two independent ReceiptLog handles.
        std::fs::remove_file(&path).unwrap();
        let mut log_a = ReceiptLog::open(&path, dl(), &cancelled).unwrap();
        let mut log_b = ReceiptLog::open(&path, dl(), &cancelled).unwrap();
        let t_a = thread::spawn(move || {
            let cancel = AtomicBool::new(false);
            for i in 0..10 {
                log_a
                    .append_batch(
                        &[json!({ "worker": "a", "seq": i })],
                        Instant::now() + Duration::from_secs(2),
                        &cancel,
                        &|| false,
                    )
                    .unwrap();
            }
        });
        let t_b = thread::spawn(move || {
            let cancel = AtomicBool::new(false);
            for i in 0..10 {
                log_b
                    .append_batch(
                        &[json!({ "worker": "b", "seq": i })],
                        Instant::now() + Duration::from_secs(2),
                        &cancel,
                        &|| false,
                    )
                    .unwrap();
            }
        });
        t_a.join().unwrap();
        t_b.join().unwrap();

        // Reopen validates the full resulting chain cleanly across all 20 records.
        let mut reopened = ReceiptLog::open(&path, dl(), &cancelled).unwrap();
        reopened
            .append_batch(&[json!({ "worker": "final" })], dl(), &cancelled, &|| false)
            .unwrap();
        let content = std::fs::read_to_string(&path).unwrap();
        let lines: Vec<&str> = content.lines().collect();
        assert_eq!(lines.len(), 21);

        // Verify full hash chain from genesis to tail.
        let mut prev = Digest::ZERO;
        for line in lines {
            let v: Value = serde_json::from_str(line).unwrap();
            let chain: Digest = v["chain"].as_str().unwrap().parse().unwrap();
            let expected = prev.chain(&canonical_bytes(&v["receipt"]));
            assert_eq!(chain, expected);
            prev = chain;
        }

        // Malformed bytes after the opening `{` of a receipt MUST be rejected WITHOUT truncating
        // or modifying the file!
        let malformed_suffix = format!(
            "{{\"chain\":\"sha256:{}\",\"receipt\":{{garbage",
            "a".repeat(64)
        );
        let corrupted = format!("{content}{malformed_suffix}");
        std::fs::write(&path, &corrupted).unwrap();
        assert!(
            ReceiptLog::open(&path, dl(), &cancelled).is_err(),
            "malformed suffix after receipt opening brace must fail closed"
        );
        assert_eq!(
            std::fs::read_to_string(&path).unwrap(),
            corrupted,
            "refused malformed tail must be preserved verbatim"
        );

        // A genuinely valid partial JSON prefix IS safely truncated and recovered.
        let valid_torn = format!(
            "{{\"chain\":\"sha256:{}\",\"receipt\":{{\"verdict\":\"allo",
            "a".repeat(64)
        );
        std::fs::write(&path, format!("{content}{valid_torn}")).unwrap();
        assert!(ReceiptLog::open(&path, dl(), &cancelled).is_ok());
        assert_eq!(std::fs::read_to_string(&path).unwrap(), content);

        // An escape the writer never emits (a lone surrogate, which its reader refuses) proves the
        // tail foreign: refused and kept, not cut.
        for foreign in [r"\ud800", r"\u0020", r"\u000a", r"\/"] {
            let tail = format!(
                "{content}{{\"chain\":\"sha256:{}\",\"receipt\":{{\"verdict\":\"{foreign}",
                "a".repeat(64)
            );
            std::fs::write(&path, &tail).unwrap();
            assert!(
                ReceiptLog::open(&path, dl(), &cancelled).is_err(),
                "{foreign}"
            );
            assert_eq!(std::fs::read_to_string(&path).unwrap(), tail, "{foreign}");
        }
        std::fs::write(&path, &content).unwrap();

        // Symlink refusal.
        #[cfg(unix)]
        {
            let link = dir.join("link.jsonl");
            std::os::unix::fs::symlink(&path, &link).unwrap();
            assert!(ReceiptLog::open(&link, dl(), &cancelled).is_err());
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[tokio::test]
    async fn contended_file_ledger_timeout_exits_worker_and_prevents_late_append() {
        let dir = std::env::temp_dir().join(format!(
            "wolfgang-http-ledger-timeout-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let policy = Policy::from_json(
            br#"{
                "server": { "name": "s", "emits": { "confidentiality": "public", "integrity": "trusted" }, "accepts": { "max_confidentiality": "public", "min_integrity": "trusted", "reach": "local" } },
                "sources": ["s"],
                "floor": { "confidentiality": "public", "integrity": "trusted", "sources": [] },
                "pinning": "observe",
                "grant": { "principal": "a", "capabilities": ["tool_invoke"], "max_egress_classification": "public", "tool_policy": { "mode": { "mode": "deny_list", "tools": [] }, "max_arg_bytes": 65536 }, "budget": {} },
                "tools": {}
            }"#,
        )
        .unwrap();
        let registry = policy.sources().clone();

        let client = PersistenceClient::open(
            RemoteLedgerConfig::FileDir {
                dir: dir.clone(),
                session: "stuck".into(),
            },
            None,
            Duration::from_millis(80),
        )
        .await
        .unwrap();

        // Hold an exclusive lock on `<session>.spoor.lock` past `op_timeout`.
        let lock_file = OpenOptions::new()
            .create(true)
            .write(true)
            .truncate(false)
            .open(dir.join("stuck.spoor.lock"))
            .unwrap();
        lock_file.lock().unwrap();

        let rise = Spoor::new(
            DataClassification::Confidential,
            Integrity::Untrusted,
            SourceSet::EMPTY,
        );
        let err = client
            .ledger_append(rise, &registry)
            .await
            .expect_err("contended lock past timeout must fail");
        assert!(err.to_string().contains("timed out"));

        // Shut down and join the OS worker thread while the lock is STILL held -> must terminate
        // promptly instead of staying stranded indefinitely!
        let join_res = tokio::task::spawn_blocking(move || client.shutdown_and_join());
        tokio::time::timeout(Duration::from_secs(2), join_res)
            .await
            .expect("persistence OS thread must exit promptly even while lock is held")
            .unwrap()
            .unwrap();

        // Release the lock and verify NO late append occurred!
        drop(lock_file);
        let ledger_contents = std::fs::read_to_string(dir.join("stuck.spoor.jsonl")).unwrap();
        assert!(
            ledger_contents.is_empty(),
            "timed-out append must never execute late after lock release"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn duplicate_ledger_fields_tamper_and_mid_replay_abandonment_skips_mutation() {
        let dir =
            std::env::temp_dir().join(format!("wolfgang-http-ledger-dups-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let policy = Policy::from_json(
            br#"{
                "server": { "name": "s", "emits": { "confidentiality": "public", "integrity": "trusted" }, "accepts": { "max_confidentiality": "public", "min_integrity": "trusted", "reach": "local" } },
                "sources": ["s"],
                "floor": { "confidentiality": "public", "integrity": "trusted", "sources": [] },
                "pinning": "observe",
                "grant": { "principal": "a", "capabilities": ["tool_invoke"], "max_egress_classification": "public", "tool_policy": { "mode": { "mode": "deny_list", "tools": [] }, "max_arg_bytes": 65536 }, "budget": {} },
                "tools": {}
            }"#,
        )
        .unwrap();
        let registry = policy.sources().clone();
        let cancelled = AtomicBool::new(false);
        let dl = || Instant::now() + Duration::from_secs(2);

        // 1. Duplicate nested `confidentiality` field must be rejected as TAMPERED, matching
        // `wolfgang-mcp::ledger::Ledger`.
        let nested_dup = dir.join("nested.spoor.jsonl");
        std::fs::write(
            &nested_dup,
            format!(
                "{{\"prev\":\"{}\",\"spoor\":{{\"confidentiality\":\"confidential\",\"confidentiality\":\"public\",\"integrity\":\"trusted\",\"sources\":[]}}}}\n",
                Digest::ZERO
            ),
        )
        .unwrap();
        let mut l1 = DeadlineFileLedger::open(&nested_dup).unwrap();
        let cu1 = l1.catch_up(&registry, dl(), &cancelled, &|| false).unwrap();
        assert!(cu1.tampered);
        assert_eq!(cu1.evidence, Some(TAMPERED));

        // 2. Duplicate top-level `prev` field must also be rejected as TAMPERED.
        let top_dup = dir.join("top.spoor.jsonl");
        std::fs::write(
            &top_dup,
            format!(
                "{{\"prev\":\"{}\",\"prev\":\"{}\",\"spoor\":{{\"confidentiality\":\"public\",\"integrity\":\"trusted\",\"sources\":[]}}}}\n",
                Digest::ZERO,
                Digest::ZERO
            ),
        )
        .unwrap();
        let mut l2 = DeadlineFileLedger::open(&top_dup).unwrap();
        let cu2 = l2.catch_up(&registry, dl(), &cancelled, &|| false).unwrap();
        assert!(cu2.tampered);
        assert_eq!(cu2.evidence, Some(TAMPERED));

        // 3. Cancellation/abandonment occurring AFTER lock acquisition (during replay, right
        // before file mutation) must abort WITHOUT mutating or appending to the file!
        let cancel_path = dir.join("cancel_mid.spoor.jsonl");
        let mut l3 = DeadlineFileLedger::open(&cancel_path).unwrap();
        let rise = Spoor::new(
            DataClassification::Internal,
            Integrity::Trusted,
            SourceSet::EMPTY,
        );
        l3.append(rise, &registry, dl(), &cancelled, &|| false)
            .unwrap();
        let before = std::fs::read_to_string(&cancel_path).unwrap();

        // Trigger abandonment on the 3rd check (after lock acquisition + initial check, during
        // replay / before mutation!).
        let checks = std::sync::atomic::AtomicUsize::new(0);
        let abandon_mid = || checks.fetch_add(1, Ordering::AcqRel) >= 2;
        let err = l3
            .append(
                Spoor::new(
                    DataClassification::Confidential,
                    Integrity::Untrusted,
                    SourceSet::EMPTY,
                ),
                &registry,
                dl(),
                &cancelled,
                &abandon_mid,
            )
            .expect_err("mid-replay abandonment must abort before mutating file");
        assert!(err.to_string().contains("expired"));
        assert_eq!(
            std::fs::read_to_string(&cancel_path).unwrap(),
            before,
            "abandoned append after lock acquisition must not mutate ledger file"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }
}
