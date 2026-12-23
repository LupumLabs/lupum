//! Isolated session-ledger daemon and Unix-socket client.
//!
//! A file-only ledger cannot stop a process with write access to the ledger directory from
//! replacing `<session>.spoor.jsonl` with a shorter valid chain. Running `wolfgang-mcp
//! ledger-daemon` outside the wrapped server's writable area keeps each session's raise-only
//! trail in daemon memory (with optional hash-chained disk persistence and full prefix
//! verification):
//!
//! - Every daemon incarnation mints a unique 128-bit identity (`incarnation`); clients pin that
//!   identity on their first verified operation and fail closed if the daemon is replaced.
//! - In-memory labels only rise via lattice join (`wolves::Spoor::join`) and source-name union.
//! - Sessions are never evicted once active (bounded by [`MAX_SESSIONS`], refusing new sessions
//!   rather than forgetting an active session's trail).
//! - Socket ownership is serialized with a private sidecar lock held for the daemon lifetime,
//!   and shutdown unlinks the socket only if its inode still belongs to this daemon.
//! - When backed by a `--ledger` directory, the daemon refuses symlink targets (`O_NOFOLLOW` +
//!   regular-file and inode verification), locks per session with a bounded deadline (so one
//!   blocked session never stalls unrelated sessions), verifies the full hash-chain prefix on
//!   every operation (catching truncation, atomic swaps, and same-inode in-place rewrites), and
//!   durably writes a tamper marker before acknowledging any overflowed or tampered append.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs::File,
    hash::{BuildHasher, Hasher},
    io::{self, BufRead, BufReader, Read, Seek, SeekFrom, Write},
    path::{Path, PathBuf},
    sync::{Mutex, PoisonError},
    time::{Duration, Instant},
};

#[cfg(any(not(unix), test))]
use std::fs::OpenOptions;

use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use wolves::{DataClassification, Integrity, MAX_SOURCES, SourceSet, Spoor};

use crate::{
    canon::Digest,
    ledger::{CatchUp, LedgerError, MAX_LINE_BYTES, TAMPERED},
    policy::{SourceRegistry, is_valid_source_name},
    strict::{self, JsonLimits},
};

#[cfg(unix)]
use std::{
    os::unix::{
        fs::{FileTypeExt, MetadataExt, PermissionsExt},
        net::{UnixListener, UnixStream},
    },
    sync::{
        Arc,
        atomic::{AtomicBool, AtomicUsize, Ordering},
    },
    thread,
};

#[cfg(unix)]
use rustix::{
    event::{PollFd, PollFlags, Timespec, poll as rustix_poll},
    fs::{Mode, OFlags, fcntl_getfl, fcntl_setfl, open as rustix_open, openat as rustix_openat},
    io::{Errno, ioctl_fionbio},
    net::{AddressFamily, SocketAddrUnix, SocketType, connect as rustix_connect, sockopt},
};

#[cfg(not(unix))]
use std::sync::Arc;

/// Longest request or response line accepted on the ledger daemon socket, newline excluded.
pub const MAX_DAEMON_LINE_BYTES: usize = MAX_LINE_BYTES;
/// Most distinct sessions one daemon tracks before refusing new sessions (never evicts).
pub const MAX_SESSIONS: usize = 1024;
/// Most distinct source names retained per session before failing closed as tampered.
pub const MAX_SESSION_SOURCES: usize = 512;
/// Maximum backing ledger file size replayed by the daemon before failing closed as tampered.
pub const MAX_LEDGER_FILE_BYTES: u64 = 16 * 1024 * 1024;
/// Default deadline for acquiring a per-session disk sidecar lock.
pub const DEFAULT_DISK_LOCK_TIMEOUT: Duration = Duration::from_secs(2);
/// Most concurrent client connections served by one daemon.
#[cfg(unix)]
pub const MAX_CONCURRENT_CONNS: usize = 64;
/// Default overall socket connect + request/response timeout for daemon clients and workers.
#[cfg(unix)]
pub const DAEMON_IO_TIMEOUT: Duration = Duration::from_secs(5);

/// Durable marker appended when a clean backing file cannot store an overflowed rise; fails
/// strict `DiskLine` parsing on reload so any reader marks the session permanently tampered.
const DURABLE_TAMPER_MARKER: &[u8] = b"{\"tampered\":true}\n";

/// Returns `true` when `name` is a valid session identity (`[A-Za-z0-9_.-]{1,64}`, excluding
/// `.` and `..`).
pub fn is_valid_session_name(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= 64
        && name != "."
        && name != ".."
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"_.-".contains(&b))
}

fn is_valid_incarnation(text: &str) -> bool {
    text.len() == 32
        && text
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn generate_incarnation() -> String {
    let mut bytes = [0u8; 16];
    let filled = File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut bytes))
        .is_ok();
    if !filled {
        let mut hasher = Sha256::new();
        hasher.update(b"wolfgang-mcp:daemon-incarnation:v1");
        hasher.update(std::process::id().to_be_bytes());
        for i in 0u64..4 {
            let mut h = std::collections::hash_map::RandomState::new().build_hasher();
            h.write_u64(i);
            hasher.update(h.finish().to_be_bytes());
        }
        let digest = hasher.finalize();
        bytes.copy_from_slice(&digest[..16]);
    }
    let mut out = String::with_capacity(32);
    for byte in bytes {
        use core::fmt::Write as _;
        let _ = write!(out, "{byte:02x}");
    }
    out
}

/// Wire spoor representation carried between wrappers and the ledger daemon.
#[derive(Clone, Debug, Eq, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct WireSpoor {
    /// Confidentiality axis.
    pub confidentiality: DataClassification,
    /// Integrity axis.
    pub integrity: Integrity,
    /// Validated source names.
    pub sources: Vec<String>,
}

impl WireSpoor {
    #[cfg(unix)]
    fn from_spoor(spoor: Spoor, registry: &SourceRegistry) -> Self {
        Self {
            confidentiality: spoor.confidentiality(),
            integrity: spoor.integrity(),
            sources: registry
                .names(spoor.sources())
                .map(|name| name.as_str().to_owned())
                .collect(),
        }
    }

    #[cfg(any(unix, test))]
    fn to_spoor(&self, registry: &SourceRegistry) -> Spoor {
        let sources = self
            .sources
            .iter()
            .filter_map(|name| registry.id(name))
            .fold(SourceSet::EMPTY, SourceSet::with);
        Spoor::new(self.confidentiality, self.integrity, sources)
    }
}

/// Request sent by a wrapper over the ledger daemon protocol.
#[derive(Clone, Debug, Eq, PartialEq, Deserialize, Serialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum DaemonRequest {
    /// Read the session's current monotonic label.
    CatchUp {
        /// Validated session identifier.
        session: String,
    },
    /// Join `spoor` into the session's trail (durably when disk-backed) and return the new label.
    Append {
        /// Validated session identifier.
        session: String,
        /// Rise to merge into the session trail.
        spoor: WireSpoor,
    },
}

/// Response returned by the ledger daemon for one [`DaemonRequest`].
#[derive(Clone, Debug, Eq, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct DaemonResponse {
    /// Whether the operation succeeded.
    pub ok: bool,
    /// Present when `ok == true`: unique 128-bit identity of this daemon incarnation.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub incarnation: Option<String>,
    /// Present when `ok == true`: whether backing storage showed tampering or overflowed bounds.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub tampered: Option<bool>,
    /// Present when `ok == true`: current monotonic session spoor.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub spoor: Option<WireSpoor>,
    /// Present when `ok == false`: static error code (never echoes untrusted input).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

impl DaemonResponse {
    fn ok(incarnation: &str, spoor: WireSpoor, tampered: bool) -> Self {
        Self {
            ok: true,
            incarnation: Some(incarnation.to_owned()),
            tampered: Some(tampered),
            spoor: Some(spoor),
            error: None,
        }
    }

    fn err(code: &'static str) -> Self {
        Self {
            ok: false,
            incarnation: None,
            tampered: None,
            spoor: None,
            error: Some(code.to_owned()),
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DiskLine {
    prev: Digest,
    spoor: WireSpoor,
}

#[cfg(unix)]
fn build_open_flags(read: bool, write: bool, append: bool, create: bool) -> OFlags {
    let mut flags = match (read, write || append) {
        (true, true) => OFlags::RDWR,
        (false, true) => OFlags::WRONLY,
        _ => OFlags::RDONLY,
    };
    if append {
        flags |= OFlags::APPEND;
    }
    if create {
        flags |= OFlags::CREATE;
    }
    flags | OFlags::NOFOLLOW | OFlags::CLOEXEC | OFlags::NONBLOCK
}

#[cfg(unix)]
fn finish_regular_fd(fd: rustix::fd::OwnedFd) -> io::Result<File> {
    let file = File::from(fd);
    let fd_meta = file.metadata()?;
    if !fd_meta.file_type().is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "opened descriptor is not a regular file",
        ));
    }
    let flags = fcntl_getfl(&file).map_err(io::Error::from)?;
    if flags.contains(OFlags::NONBLOCK) {
        let _ = fcntl_setfl(&file, flags & !OFlags::NONBLOCK);
    }
    Ok(file)
}

#[cfg(unix)]
fn is_symlink_loop(err: &io::Error) -> bool {
    err.raw_os_error() == Some(Errno::LOOP.raw_os_error())
}

#[cfg(not(unix))]
fn is_symlink_loop(_err: &io::Error) -> bool {
    false
}

/// Opens a regular file without following symlinks and verifies the resulting descriptor refers
/// to a regular file matching the directory entry.
fn open_regular_nofollow(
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
                "path is not a regular file",
            ));
        }
        Ok(_) => {}
        Err(err) if err.kind() == io::ErrorKind::NotFound => {}
        Err(err) => return Err(err),
    }
    #[cfg(unix)]
    let file = {
        let flags = build_open_flags(read, write, append, create);
        let fd = rustix_open(path, flags, Mode::RUSR | Mode::WUSR).map_err(io::Error::from)?;
        finish_regular_fd(fd)?
    };
    #[cfg(not(unix))]
    let file = {
        let mut opts = OpenOptions::new();
        opts.read(read).write(write).append(append).create(create);
        let file = opts.open(path)?;
        if !file.metadata()?.file_type().is_file() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "opened descriptor is not a regular file",
            ));
        }
        file
    };
    #[cfg(unix)]
    {
        let fd_meta = file.metadata()?;
        let link_meta = std::fs::symlink_metadata(path)?;
        if !link_meta.file_type().is_file()
            || link_meta.dev() != fd_meta.dev()
            || link_meta.ino() != fd_meta.ino()
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "path changed during open",
            ));
        }
    }
    Ok(file)
}

/// A backing ledger directory pinned by an open directory descriptor and `(dev, ino)` identity so
/// replacing the directory path with a symlink or foreign directory after store construction can
/// never redirect child opens outside the original directory inode.
#[derive(Debug)]
struct TrustedDir {
    path: PathBuf,
    #[cfg(unix)]
    handle: File,
    #[cfg(unix)]
    dev: u64,
    #[cfg(unix)]
    ino: u64,
}

impl TrustedDir {
    fn open(dir: &Path) -> io::Result<Self> {
        create_private_dir(dir)?;
        let meta = std::fs::symlink_metadata(dir)?;
        if !meta.file_type().is_dir() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "ledger directory must be a real directory, not a symlink",
            ));
        }
        #[cfg(unix)]
        {
            let fd = rustix_open(
                dir,
                OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
                Mode::empty(),
            )
            .map_err(io::Error::from)?;
            let handle = File::from(fd);
            let fd_meta = handle.metadata()?;
            if !fd_meta.file_type().is_dir()
                || fd_meta.dev() != meta.dev()
                || fd_meta.ino() != meta.ino()
            {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "ledger directory changed during open",
                ));
            }
            Ok(Self {
                path: dir.to_owned(),
                handle,
                dev: fd_meta.dev(),
                ino: fd_meta.ino(),
            })
        }
        #[cfg(not(unix))]
        {
            Ok(Self {
                path: dir.to_owned(),
            })
        }
    }

    /// Opens `name` strictly inside the pinned directory descriptor without following symlinks,
    /// verifying that the directory path still points at the same pinned inode before and after.
    fn open_child_nofollow(
        &self,
        name: &str,
        read: bool,
        write: bool,
        append: bool,
        create: bool,
    ) -> io::Result<File> {
        self.verify()?;
        let file = self.open_child_at(name, read, write, append, create)?;
        self.verify()?;
        Ok(file)
    }

    /// Descriptor-relative child open (`openat` on Unix) that resolves strictly inside the pinned
    /// directory inode even if `self.path` is concurrently replaced.
    fn open_child_at(
        &self,
        name: &str,
        read: bool,
        write: bool,
        append: bool,
        create: bool,
    ) -> io::Result<File> {
        if name.is_empty()
            || name == "."
            || name == ".."
            || name.contains('/')
            || name.contains('\\')
            || name.contains('\0')
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "child ledger filename must be a single relative segment",
            ));
        }
        #[cfg(unix)]
        {
            let flags = build_open_flags(read, write, append, create);
            let fd = rustix_openat(&self.handle, name, flags, Mode::RUSR | Mode::WUSR)
                .map_err(io::Error::from)?;
            finish_regular_fd(fd)
        }
        #[cfg(not(unix))]
        {
            open_regular_nofollow(&self.path.join(name), read, write, append, create)
        }
    }

    fn verify(&self) -> io::Result<()> {
        let meta = std::fs::symlink_metadata(&self.path)?;
        if !meta.file_type().is_dir() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "ledger directory replaced with non-directory",
            ));
        }
        #[cfg(unix)]
        if meta.dev() != self.dev || meta.ino() != self.ino {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "ledger directory identity changed",
            ));
        }
        Ok(())
    }
}

fn lock_bounded(file: &File, exclusive: bool, timeout: Duration) -> io::Result<()> {
    let deadline = Instant::now().checked_add(timeout);
    loop {
        let attempt = if exclusive {
            file.try_lock()
        } else {
            file.try_lock_shared()
        };
        match attempt {
            Ok(()) => return Ok(()),
            Err(std::fs::TryLockError::WouldBlock) => {
                if deadline.is_some_and(|d| Instant::now() >= d) {
                    return Err(io::Error::new(
                        io::ErrorKind::TimedOut,
                        "timed out waiting for ledger sidecar lock",
                    ));
                }
                std::thread::sleep(Duration::from_millis(5));
            }
            Err(std::fs::TryLockError::Error(err)) => return Err(err),
        }
    }
}

#[derive(Debug)]
struct DiskBacking {
    dir: Arc<TrustedDir>,
    file_name: String,
    lock_name: String,
    offset: u64,
    head: Digest,
    #[cfg(unix)]
    dev: u64,
    #[cfg(unix)]
    ino: u64,
}

impl DiskBacking {
    fn open(dir: Arc<TrustedDir>, session: &str) -> io::Result<Self> {
        let file_name = format!("{session}.spoor.jsonl");
        let lock_name = format!("{session}.spoor.lock");
        let file = dir.open_child_nofollow(&file_name, true, false, true, true)?;
        let _ = dir.open_child_nofollow(&lock_name, true, false, true, true)?;
        let meta = file.metadata()?;
        Ok(Self {
            dir,
            file_name,
            lock_name,
            offset: 0,
            head: Digest::ZERO,
            #[cfg(unix)]
            dev: meta.dev(),
            #[cfg(unix)]
            ino: meta.ino(),
        })
    }

    /// Verifies pinned directory identity, file identity, length, and the ENTIRE hash-chain prefix
    /// from byte 0 (catching truncation, atomic swaps, and same-inode in-place rewrites of
    /// consumed bytes), joining any newly appended verified lines into `record`.
    fn sync_locked(&mut self, record: &mut SessionRecord) -> io::Result<()> {
        let file = match self
            .dir
            .open_child_nofollow(&self.file_name, true, false, false, false)
        {
            Ok(file) => file,
            Err(err) if err.kind() == io::ErrorKind::NotFound => {
                record.tampered = true;
                return Ok(());
            }
            Err(err) if err.kind() == io::ErrorKind::InvalidInput || is_symlink_loop(&err) => {
                record.tampered = true;
                return Ok(());
            }
            Err(err) => return Err(err),
        };
        let meta = file.metadata()?;
        #[cfg(unix)]
        if meta.dev() != self.dev || meta.ino() != self.ino {
            record.tampered = true;
            return Ok(());
        }
        let len = meta.len();
        if len < self.offset || len > MAX_LEDGER_FILE_BYTES {
            record.tampered = true;
            return Ok(());
        }
        let mut reader = BufReader::new(file.take(len));
        let mut head = Digest::ZERO;
        let mut pos = 0u64;
        let mut prefix_verified = self.offset == 0;
        let mut raw = Vec::new();
        loop {
            raw.clear();
            let cap = MAX_LINE_BYTES as u64 + 1;
            let read = (&mut reader).take(cap).read_until(b'\n', &mut raw)?;
            if read == 0 {
                break;
            }
            let Some(line) = raw.strip_suffix(b"\n") else {
                if raw.len() > MAX_LINE_BYTES || pos < self.offset {
                    record.tampered = true;
                    return Ok(());
                }
                // Torn tail past previously verified offset; cut on next append.
                break;
            };
            let Ok(parsed) = serde_json::from_slice::<DiskLine>(line) else {
                record.tampered = true;
                return Ok(());
            };
            if parsed.prev != head {
                record.tampered = true;
                return Ok(());
            }
            head = Digest::of_bytes(line);
            pos += read as u64;
            if pos == self.offset {
                if head != self.head {
                    record.tampered = true;
                    return Ok(());
                }
                prefix_verified = true;
            } else if pos > self.offset && !prefix_verified {
                // Rewritten prefix shifted line boundaries past `self.offset`.
                record.tampered = true;
                return Ok(());
            }
            record.merge_wire(&parsed.spoor);
        }
        if !prefix_verified {
            record.tampered = true;
            return Ok(());
        }
        self.head = head;
        self.offset = pos;
        Ok(())
    }

    fn catch_up(&mut self, record: &mut SessionRecord, lock_timeout: Duration) -> io::Result<()> {
        let lock = self
            .dir
            .open_child_nofollow(&self.lock_name, true, false, false, false)?;
        lock_bounded(&lock, false, lock_timeout)?;
        let res = self.sync_locked(record);
        let _ = lock.unlock();
        res
    }

    fn append(
        &mut self,
        record: &mut SessionRecord,
        spoor: &WireSpoor,
        lock_timeout: Duration,
    ) -> io::Result<()> {
        let lock = self
            .dir
            .open_child_nofollow(&self.lock_name, true, false, true, true)?;
        lock_bounded(&lock, true, lock_timeout)?;
        let res = (|| {
            self.sync_locked(record)?;
            if record.tampered {
                // Backing storage is already compromised or swapped; refuse to claim durability.
                record.merge_wire(spoor);
                return Err(io::Error::other("backing ledger is tampered"));
            }
            record.merge_wire(spoor);
            let mut file =
                self.dir
                    .open_child_nofollow(&self.file_name, true, true, false, false)?;
            let meta = file.metadata()?;
            #[cfg(unix)]
            if meta.dev() != self.dev || meta.ino() != self.ino {
                record.tampered = true;
                return Err(io::Error::other("backing ledger inode changed"));
            }
            if record.tampered {
                // Source-limit overflow on a clean backing file: durably persist a sticky tamper
                // marker so restarts also reload this session as tampered.
                if meta.len() > self.offset {
                    file.set_len(self.offset)?;
                }
                file.seek(SeekFrom::End(0))?;
                file.write_all(DURABLE_TAMPER_MARKER)?;
                file.sync_data()?;
                return Ok(());
            }
            let line = serde_json::json!({
                "prev": self.head.to_string(),
                "spoor": {
                    "confidentiality": record.confidentiality,
                    "integrity": record.integrity,
                    "sources": record.sources.iter().cloned().collect::<Vec<_>>(),
                },
            });
            let mut bytes = serde_json::to_vec(&line).unwrap_or_default();
            if bytes.len() > MAX_LINE_BYTES
                || self.offset.saturating_add(bytes.len() as u64 + 1) > MAX_LEDGER_FILE_BYTES
            {
                record.tampered = true;
                if meta.len() > self.offset {
                    file.set_len(self.offset)?;
                }
                file.seek(SeekFrom::End(0))?;
                file.write_all(DURABLE_TAMPER_MARKER)?;
                file.sync_data()?;
                return Ok(());
            }
            bytes.push(b'\n');
            if meta.len() > self.offset {
                file.set_len(self.offset)?;
            }
            file.seek(SeekFrom::End(0))?;
            file.write_all(&bytes)?;
            file.sync_data()?;
            self.head = Digest::of_bytes(&bytes[..bytes.len() - 1]);
            self.offset = file.metadata()?.len();
            Ok(())
        })();
        let _ = lock.unlock();
        res
    }
}

#[derive(Debug)]
struct SessionRecord {
    confidentiality: DataClassification,
    integrity: Integrity,
    sources: BTreeSet<String>,
    tampered: bool,
    disk_loaded: bool,
    disk: Option<DiskBacking>,
}

impl SessionRecord {
    fn new() -> Self {
        Self {
            confidentiality: DataClassification::Public,
            integrity: Integrity::Trusted,
            sources: BTreeSet::new(),
            tampered: false,
            disk_loaded: false,
            disk: None,
        }
    }

    fn is_untouched(&self) -> bool {
        !self.disk_loaded
            && !self.tampered
            && self.confidentiality == DataClassification::Public
            && self.integrity == Integrity::Trusted
            && self.sources.is_empty()
    }

    /// Monotonically joins `wire` into this session's state using `wolves::Spoor::join`.
    fn merge_wire(&mut self, wire: &WireSpoor) {
        let joined = Spoor::new(self.confidentiality, self.integrity, SourceSet::EMPTY).join(
            Spoor::new(wire.confidentiality, wire.integrity, SourceSet::EMPTY),
        );
        self.confidentiality = joined.confidentiality();
        self.integrity = joined.integrity();
        for name in &wire.sources {
            if !is_valid_source_name(name) {
                continue;
            }
            if !self.sources.contains(name) {
                if self.sources.len() >= MAX_SESSION_SOURCES {
                    // Never drop provenance silently; fail closed as tampered.
                    self.tampered = true;
                    return;
                }
                self.sources.insert(name.clone());
            }
        }
    }

    fn response(&self, incarnation: &str) -> DaemonResponse {
        let (confidentiality, integrity) = if self.tampered {
            (DataClassification::Restricted, Integrity::Untrusted)
        } else {
            (self.confidentiality, self.integrity)
        };
        DaemonResponse::ok(
            incarnation,
            WireSpoor {
                confidentiality,
                integrity,
                sources: self.sources.iter().cloned().collect(),
            },
            self.tampered,
        )
    }
}

/// Thread-safe, monotonic session store (optionally backed by hash-chained files).
///
/// The outer map lock is held only for session lookup and insertion; disk I/O and sidecar locking
/// run per session so one blocked session never stalls unrelated sessions.
#[derive(Debug)]
pub struct SessionStore {
    incarnation: String,
    ledger_dir: Option<Arc<TrustedDir>>,
    disk_lock_timeout: Duration,
    sessions: Mutex<BTreeMap<String, Arc<Mutex<SessionRecord>>>>,
}

impl SessionStore {
    /// Creates an in-memory store, optionally persisting each session under `ledger_dir`.
    pub fn new(ledger_dir: Option<PathBuf>) -> io::Result<Self> {
        let ledger_dir = match ledger_dir {
            Some(dir) => Some(Arc::new(TrustedDir::open(&dir)?)),
            None => None,
        };
        Ok(Self {
            incarnation: generate_incarnation(),
            ledger_dir,
            disk_lock_timeout: DEFAULT_DISK_LOCK_TIMEOUT,
            sessions: Mutex::new(BTreeMap::new()),
        })
    }

    /// Configures the per-session disk sidecar lock deadline.
    pub fn with_disk_lock_timeout(mut self, timeout: Duration) -> Self {
        self.disk_lock_timeout = timeout;
        self
    }

    /// Unique 128-bit identity of this store incarnation.
    pub fn incarnation(&self) -> &str {
        &self.incarnation
    }

    /// Number of tracked sessions.
    pub fn session_count(&self) -> usize {
        self.sessions
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .len()
    }

    /// Parses and handles one raw JSON line from a client connection.
    pub fn handle_line(&self, line: &[u8]) -> DaemonResponse {
        if line.len() > MAX_DAEMON_LINE_BYTES {
            return DaemonResponse::err("line_too_long");
        }
        if strict::parse(line, JsonLimits::DEFAULT).is_err() {
            return DaemonResponse::err("invalid_json");
        }
        let Ok(request) = serde_json::from_slice::<DaemonRequest>(line) else {
            return DaemonResponse::err("invalid_request");
        };
        self.handle(request)
    }

    /// Handles one parsed [`DaemonRequest`].
    pub fn handle(&self, request: DaemonRequest) -> DaemonResponse {
        match request {
            DaemonRequest::CatchUp { session } => self.catch_up(&session),
            DaemonRequest::Append { session, spoor } => self.append(&session, &spoor),
        }
    }

    fn catch_up(&self, session: &str) -> DaemonResponse {
        if !is_valid_session_name(session) {
            return DaemonResponse::err("invalid_session");
        }
        let entry = match self.session_arc(session) {
            Ok(entry) => entry,
            Err(code) => return DaemonResponse::err(code),
        };
        let mut record = entry.lock().unwrap_or_else(PoisonError::into_inner);
        if let Err(code) = self.ensure_disk_loaded(session, &mut record) {
            drop(record);
            self.prune_if_untouched(session, &entry);
            return DaemonResponse::err(code);
        }
        if let Some(mut disk) = record.disk.take() {
            let res = disk.catch_up(&mut record, self.disk_lock_timeout);
            record.disk = Some(disk);
            if res.is_err() {
                return DaemonResponse::err("persistence_failed");
            }
        }
        record.response(&self.incarnation)
    }

    fn append(&self, session: &str, spoor: &WireSpoor) -> DaemonResponse {
        if !is_valid_session_name(session) {
            return DaemonResponse::err("invalid_session");
        }
        if spoor.sources.len() > MAX_SOURCES
            || !spoor.sources.iter().all(|s| is_valid_source_name(s))
        {
            return DaemonResponse::err("invalid_sources");
        }
        let entry = match self.session_arc(session) {
            Ok(entry) => entry,
            Err(code) => return DaemonResponse::err(code),
        };
        let mut record = entry.lock().unwrap_or_else(PoisonError::into_inner);
        if let Err(code) = self.ensure_disk_loaded(session, &mut record) {
            drop(record);
            self.prune_if_untouched(session, &entry);
            return DaemonResponse::err(code);
        }
        if let Some(mut disk) = record.disk.take() {
            let res = disk.append(&mut record, spoor, self.disk_lock_timeout);
            record.disk = Some(disk);
            if res.is_err() {
                // Keep the raised label in memory even if disk persistence failed, while telling
                // the caller not to release content before durability.
                record.merge_wire(spoor);
                return DaemonResponse::err("persistence_failed");
            }
        } else {
            record.merge_wire(spoor);
        }
        record.response(&self.incarnation)
    }

    fn ensure_disk_loaded(
        &self,
        session: &str,
        record: &mut SessionRecord,
    ) -> Result<(), &'static str> {
        if record.disk_loaded {
            return Ok(());
        }
        if let Some(dir) = &self.ledger_dir {
            let mut disk =
                DiskBacking::open(Arc::clone(dir), session).map_err(|_| "persistence_failed")?;
            disk.catch_up(record, self.disk_lock_timeout)
                .map_err(|_| "persistence_failed")?;
            record.disk = Some(disk);
        }
        record.disk_loaded = true;
        Ok(())
    }

    fn session_arc(&self, session: &str) -> Result<Arc<Mutex<SessionRecord>>, &'static str> {
        let mut map = self.sessions.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(existing) = map.get(session) {
            return Ok(Arc::clone(existing));
        }
        if map.len() >= MAX_SESSIONS {
            return Err("session_limit");
        }
        let fresh = Arc::new(Mutex::new(SessionRecord::new()));
        map.insert(session.to_owned(), Arc::clone(&fresh));
        Ok(fresh)
    }

    /// Removes a failed, untouched session entry only when no other worker holds a reference to
    /// it and the entry is still verified untouched under the map lock.
    fn prune_if_untouched(&self, session: &str, candidate: &Arc<Mutex<SessionRecord>>) {
        let mut map = self.sessions.lock().unwrap_or_else(PoisonError::into_inner);
        let removable = map.get(session).is_some_and(|stored| {
            Arc::ptr_eq(stored, candidate)
                && Arc::strong_count(stored) == 2
                && stored.try_lock().is_ok_and(|guard| guard.is_untouched())
        });
        if removable {
            map.remove(session);
        }
    }
}

fn create_private_dir(dir: &Path) -> io::Result<()> {
    match std::fs::symlink_metadata(dir) {
        Ok(meta) if meta.file_type().is_dir() => Ok(()),
        Ok(_) => Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "directory path exists and is not a real directory",
        )),
        Err(err) if err.kind() == io::ErrorKind::NotFound => {
            std::fs::create_dir_all(dir)?;
            #[cfg(unix)]
            std::fs::set_permissions(dir, std::fs::Permissions::from_mode(0o700))?;
            Ok(())
        }
        Err(err) => Err(err),
    }
}

/// Unix domain socket server exposing a [`SessionStore`] to wrapper processes.
#[cfg(unix)]
pub struct LedgerDaemon {
    socket_path: PathBuf,
    socket_dev: u64,
    socket_ino: u64,
    _socket_lock: File,
    listener: UnixListener,
    store: Arc<SessionStore>,
}

#[cfg(unix)]
impl LedgerDaemon {
    /// Binds a private (`0600`) Unix domain socket at `socket_path`, holding an exclusive sidecar
    /// lock for the daemon's lifetime so concurrent starters cannot race stale-socket recovery.
    pub fn bind(socket_path: &Path, ledger_dir: Option<PathBuf>) -> io::Result<Self> {
        let store = SessionStore::new(ledger_dir)?;
        Self::bind_with_store(socket_path, store)
    }

    /// Binds a private (`0600`) Unix domain socket around a preconfigured [`SessionStore`].
    pub fn bind_with_store(socket_path: &Path, store: SessionStore) -> io::Result<Self> {
        if let Some(parent) = socket_path.parent()
            && !parent.as_os_str().is_empty()
        {
            create_private_dir(parent)?;
        }
        let lock_path = socket_lock_path(socket_path);
        let socket_lock = open_regular_nofollow(&lock_path, true, false, true, true)?;
        match socket_lock.try_lock() {
            Ok(()) => {}
            Err(std::fs::TryLockError::WouldBlock) => {
                return Err(io::Error::new(
                    io::ErrorKind::AddrInUse,
                    "another ledger daemon holds this socket lock",
                ));
            }
            Err(std::fs::TryLockError::Error(err)) => return Err(err),
        }
        prepare_socket_path(socket_path)?;
        let listener = UnixListener::bind(socket_path)?;
        if let Err(err) =
            std::fs::set_permissions(socket_path, std::fs::Permissions::from_mode(0o600))
        {
            let _ = std::fs::remove_file(socket_path);
            return Err(err);
        }
        let sock_meta = std::fs::symlink_metadata(socket_path)?;
        Ok(Self {
            socket_path: socket_path.to_owned(),
            socket_dev: sock_meta.dev(),
            socket_ino: sock_meta.ino(),
            _socket_lock: socket_lock,
            listener,
            store: Arc::new(store),
        })
    }

    /// Path of the bound Unix domain socket.
    pub fn socket_path(&self) -> &Path {
        &self.socket_path
    }

    /// Unique 128-bit identity of this daemon incarnation.
    pub fn incarnation(&self) -> &str {
        self.store.incarnation()
    }

    /// Serves connections until `stop` becomes `true`, then removes the socket if this daemon
    /// still owns its inode.
    pub fn run_until(&self, stop: &Arc<AtomicBool>) -> io::Result<()> {
        self.listener.set_nonblocking(true)?;
        let active = Arc::new(AtomicUsize::new(0));
        while !stop.load(Ordering::Acquire) {
            match self.listener.accept() {
                Ok((stream, _)) => {
                    if !try_acquire_conn(&active) {
                        drop(stream);
                        continue;
                    }
                    let store = Arc::clone(&self.store);
                    let active_clone = Arc::clone(&active);
                    let stop_clone = Arc::clone(stop);
                    let spawn =
                        thread::Builder::new()
                            .name("ledger-conn".into())
                            .spawn(move || {
                                let _guard = ConnGuard(active_clone);
                                serve_connection(stream, &store, &stop_clone);
                            });
                    if spawn.is_err() {
                        active.fetch_sub(1, Ordering::AcqRel);
                    }
                }
                Err(err) if err.kind() == io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(15));
                }
                Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
                Err(err) => return Err(err),
            }
        }
        self.unlink_if_owned();
        Ok(())
    }

    /// Serves connections indefinitely.
    pub fn run(&self) -> io::Result<()> {
        let never = Arc::new(AtomicBool::new(false));
        self.run_until(&never)
    }

    fn unlink_if_owned(&self) {
        if let Ok(meta) = std::fs::symlink_metadata(&self.socket_path)
            && meta.file_type().is_socket()
            && meta.dev() == self.socket_dev
            && meta.ino() == self.socket_ino
        {
            let _ = std::fs::remove_file(&self.socket_path);
        }
    }
}

#[cfg(unix)]
impl Drop for LedgerDaemon {
    fn drop(&mut self) {
        self.unlink_if_owned();
    }
}

#[cfg(unix)]
fn socket_lock_path(socket_path: &Path) -> PathBuf {
    let mut os = socket_path.as_os_str().to_os_string();
    os.push(".lock");
    PathBuf::from(os)
}

#[cfg(unix)]
fn prepare_socket_path(socket_path: &Path) -> io::Result<()> {
    let meta = match std::fs::symlink_metadata(socket_path) {
        Ok(meta) => meta,
        Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(err) => return Err(err),
    };
    if !meta.file_type().is_socket() {
        return Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            "socket path exists and is not a Unix socket",
        ));
    }
    match connect_with_deadline(socket_path, Instant::now() + Duration::from_millis(200)) {
        Ok(_) => Err(io::Error::new(
            io::ErrorKind::AddrInUse,
            "another ledger daemon is already listening on this socket",
        )),
        Err(err)
            if matches!(
                err.kind(),
                io::ErrorKind::ConnectionRefused | io::ErrorKind::NotFound
            ) =>
        {
            std::fs::remove_file(socket_path)
        }
        Err(err) => Err(err),
    }
}

#[cfg(unix)]
fn try_acquire_conn(active: &AtomicUsize) -> bool {
    let mut current = active.load(Ordering::Acquire);
    while current < MAX_CONCURRENT_CONNS {
        match active.compare_exchange_weak(
            current,
            current + 1,
            Ordering::AcqRel,
            Ordering::Acquire,
        ) {
            Ok(_) => return true,
            Err(observed) => current = observed,
        }
    }
    false
}

#[cfg(unix)]
struct ConnGuard(Arc<AtomicUsize>);

#[cfg(unix)]
impl Drop for ConnGuard {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::AcqRel);
    }
}

#[cfg(unix)]
fn serve_connection(stream: UnixStream, store: &Arc<SessionStore>, stop: &AtomicBool) {
    let _ = stream.set_nonblocking(false);
    let _ = stream.set_read_timeout(Some(DAEMON_IO_TIMEOUT));
    let _ = stream.set_write_timeout(Some(DAEMON_IO_TIMEOUT));
    let Ok(mut writer) = stream.try_clone() else {
        return;
    };
    let mut reader = BufReader::new(stream);
    let mut buf = Vec::new();
    loop {
        if stop.load(Ordering::Acquire) {
            return;
        }
        buf.clear();
        let cap = MAX_DAEMON_LINE_BYTES as u64 + 1;
        let read = match (&mut reader).take(cap).read_until(b'\n', &mut buf) {
            Ok(0) => return,
            Ok(n) => n,
            Err(_) => return,
        };
        if stop.load(Ordering::Acquire) {
            return;
        }
        let Some(line) = buf.strip_suffix(b"\n") else {
            let _ = write_response(&mut writer, &DaemonResponse::err("line_too_long"));
            return;
        };
        let line = line.strip_suffix(b"\r").unwrap_or(line);
        if read > MAX_DAEMON_LINE_BYTES + 1 || line.len() > MAX_DAEMON_LINE_BYTES {
            let _ = write_response(&mut writer, &DaemonResponse::err("line_too_long"));
            return;
        }
        let response = store.handle_line(line);
        if write_response(&mut writer, &response).is_err() {
            return;
        }
    }
}

#[cfg(unix)]
fn write_response<W: Write>(writer: &mut W, response: &DaemonResponse) -> io::Result<()> {
    let mut bytes = serde_json::to_vec(response).unwrap_or_default();
    bytes.push(b'\n');
    writer.write_all(&bytes)?;
    writer.flush()
}

/// Wrapper client talking to a [`LedgerDaemon`] over a Unix domain socket.
///
/// Pins the daemon's 128-bit `incarnation` identity on its first verified response and fails
/// closed if the daemon is replaced, becomes unreachable, exceeds its operation deadline, or
/// returns a label that does not dominate previously observed labels.
#[cfg(unix)]
#[derive(Debug)]
pub struct DaemonLedger {
    socket_path: PathBuf,
    session: String,
    io_timeout: Duration,
    stream: Option<UnixStream>,
    pinned_incarnation: Option<String>,
    last_seen: Spoor,
    last_tampered: bool,
}

#[cfg(unix)]
impl DaemonLedger {
    /// Connects to the ledger daemon at `socket_path` for `session` using [`DAEMON_IO_TIMEOUT`].
    pub fn connect(socket_path: &Path, session: String) -> Result<Self, LedgerError> {
        Self::connect_with_timeout(socket_path, session, DAEMON_IO_TIMEOUT)
    }

    /// Connects to the ledger daemon with a bounded connect and per-request deadline.
    pub fn connect_with_timeout(
        socket_path: &Path,
        session: String,
        io_timeout: Duration,
    ) -> Result<Self, LedgerError> {
        if !is_valid_session_name(&session) {
            return Err(LedgerError::Protocol("invalid session name"));
        }
        let deadline = checked_deadline(io_timeout)?;
        let stream = connect_with_deadline(socket_path, deadline)?;
        Ok(Self {
            socket_path: socket_path.to_owned(),
            session,
            io_timeout,
            stream: Some(stream),
            pinned_incarnation: None,
            last_seen: Spoor::PRISTINE,
            last_tampered: false,
        })
    }

    /// Reads the session's current monotonic label from the daemon.
    pub fn catch_up(&mut self, registry: &SourceRegistry) -> Result<CatchUp, LedgerError> {
        let req = DaemonRequest::CatchUp {
            session: self.session.clone(),
        };
        let resp = self.round_trip(&req)?;
        self.verify_response(resp, self.last_seen, registry, false)
    }

    /// Merges `spoor` into the daemon's session trail and returns the updated label.
    pub fn append(
        &mut self,
        spoor: Spoor,
        registry: &SourceRegistry,
    ) -> Result<CatchUp, LedgerError> {
        let req = DaemonRequest::Append {
            session: self.session.clone(),
            spoor: WireSpoor::from_spoor(spoor, registry),
        };
        let resp = self.round_trip(&req)?;
        self.verify_response(resp, self.last_seen.join(spoor), registry, true)
    }

    fn verify_response(
        &mut self,
        resp: DaemonResponse,
        expected_floor: Spoor,
        registry: &SourceRegistry,
        is_append: bool,
    ) -> Result<CatchUp, LedgerError> {
        if !resp.ok {
            return Err(LedgerError::Protocol("daemon rejected request"));
        }
        let (Some(incarnation), Some(tampered), Some(wire)) =
            (resp.incarnation, resp.tampered, resp.spoor)
        else {
            return Err(LedgerError::Protocol("daemon response missing fields"));
        };
        if !is_valid_incarnation(&incarnation) {
            return Err(LedgerError::Protocol("daemon incarnation invalid"));
        }
        match &self.pinned_incarnation {
            Some(pinned) if *pinned != incarnation => {
                return Err(LedgerError::Protocol("daemon incarnation changed"));
            }
            None => self.pinned_incarnation = Some(incarnation),
            Some(_) => {}
        }
        if tampered {
            self.last_tampered = true;
            self.last_seen = TAMPERED;
            return Ok(CatchUp {
                evidence: Some(TAMPERED),
                tampered: true,
            });
        }
        if self.last_tampered {
            return Err(LedgerError::Protocol("daemon cleared tamper state"));
        }
        let returned = wire.to_spoor(registry);
        if !expected_floor.flows_to(returned) {
            return Err(LedgerError::Protocol("daemon trail regressed"));
        }
        self.last_seen = returned;
        let evidence = if is_append || returned != Spoor::PRISTINE {
            Some(returned)
        } else {
            None
        };
        Ok(CatchUp {
            evidence,
            tampered: false,
        })
    }

    fn round_trip(&mut self, request: &DaemonRequest) -> Result<DaemonResponse, LedgerError> {
        let mut encoded = serde_json::to_vec(request).unwrap_or_default();
        if encoded.len() > MAX_DAEMON_LINE_BYTES {
            return Err(LedgerError::Protocol("request exceeds line limit"));
        }
        encoded.push(b'\n');
        let deadline = checked_deadline(self.io_timeout)?;
        // Retry once on an idle/dropped socket within the same overall deadline; do not retry a
        // connect timeout.
        for attempt in 0..2 {
            let _ = remaining_budget(deadline)?;
            if self.stream.is_none() {
                let connected = connect_with_deadline(&self.socket_path, deadline);
                self.stream = Some(connected?);
            }
            let stream = self.stream.as_mut().expect("connected above");
            let result = send_and_read(stream, &encoded, deadline);
            match result {
                Ok(resp) => return Ok(resp),
                Err(LedgerError::Io(ref err))
                    if attempt == 0 && err.kind() != io::ErrorKind::TimedOut =>
                {
                    self.stream = None;
                }
                Err(err) => {
                    self.stream = None;
                    return Err(err);
                }
            }
        }
        Err(LedgerError::Protocol("daemon unreachable"))
    }
}

#[cfg(unix)]
fn checked_deadline(timeout: Duration) -> Result<Instant, LedgerError> {
    if timeout.is_zero() {
        return Err(LedgerError::Io(io::Error::new(
            io::ErrorKind::InvalidInput,
            "ledger daemon timeout must be non-zero",
        )));
    }
    Instant::now().checked_add(timeout).ok_or_else(|| {
        LedgerError::Io(io::Error::new(
            io::ErrorKind::InvalidInput,
            "ledger daemon timeout overflows instant clock",
        ))
    })
}

#[cfg(unix)]
fn remaining_budget(deadline: Instant) -> Result<Duration, LedgerError> {
    let left = deadline.saturating_duration_since(Instant::now());
    if left.is_zero() {
        return Err(LedgerError::Io(io::Error::new(
            io::ErrorKind::TimedOut,
            "ledger daemon operation timed out",
        )));
    }
    Ok(left)
}

#[cfg(unix)]
fn create_nonblocking_unix_socket() -> io::Result<rustix::fd::OwnedFd> {
    #[cfg(any(
        target_os = "linux",
        target_os = "android",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly",
        target_os = "illumos",
        target_os = "solaris",
    ))]
    {
        use rustix::net::{SocketFlags, socket_with};
        socket_with(
            AddressFamily::UNIX,
            SocketType::STREAM,
            SocketFlags::CLOEXEC | SocketFlags::NONBLOCK,
            None,
        )
        .map_err(io::Error::from)
    }
    #[cfg(not(any(
        target_os = "linux",
        target_os = "android",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
        target_os = "dragonfly",
        target_os = "illumos",
        target_os = "solaris",
    )))]
    {
        use rustix::io::{FdFlags, fcntl_setfd};
        use rustix::net::socket;
        let fd = socket(AddressFamily::UNIX, SocketType::STREAM, None).map_err(io::Error::from)?;
        fcntl_setfd(&fd, FdFlags::CLOEXEC).map_err(io::Error::from)?;
        ioctl_fionbio(&fd, true).map_err(io::Error::from)?;
        Ok(fd)
    }
}

#[cfg(unix)]
fn wait_connect_ready(fd: &rustix::fd::OwnedFd, deadline: Instant) -> io::Result<()> {
    loop {
        let remaining = deadline.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            return Err(io::Error::new(
                io::ErrorKind::TimedOut,
                "ledger daemon connect timed out",
            ));
        }
        let ts = Timespec::try_from(remaining).map_err(|_| {
            io::Error::new(io::ErrorKind::InvalidInput, "poll timeout out of range")
        })?;
        let mut fds = [PollFd::new(fd, PollFlags::OUT)];
        match rustix_poll(&mut fds, Some(&ts)) {
            Ok(0) => {
                return Err(io::Error::new(
                    io::ErrorKind::TimedOut,
                    "ledger daemon connect timed out",
                ));
            }
            Ok(_) => {
                let revents = fds[0].revents();
                if revents.contains(PollFlags::NVAL) {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidInput,
                        "ledger daemon socket became invalid during connect",
                    ));
                }
                match sockopt::socket_error(fd).map_err(io::Error::from)? {
                    Ok(()) => {
                        if revents.intersects(PollFlags::ERR | PollFlags::HUP) {
                            return Err(io::Error::new(
                                io::ErrorKind::ConnectionRefused,
                                "ledger daemon connect failed",
                            ));
                        }
                        if revents.contains(PollFlags::OUT) {
                            return Ok(());
                        }
                    }
                    Err(err) => return Err(io::Error::from(err)),
                }
            }
            Err(Errno::INTR) => continue,
            Err(err) => return Err(io::Error::from(err)),
        }
    }
}

/// Non-blocking, kernel-cancellable Unix domain socket connect bounded by `deadline`.
/// Dropping the descriptor on timeout aborts the pending connection without leaking threads or
/// consuming shared global slots.
#[cfg(unix)]
fn connect_with_deadline(socket_path: &Path, deadline: Instant) -> io::Result<UnixStream> {
    let addr = SocketAddrUnix::new(socket_path).map_err(io::Error::from)?;
    let fd = create_nonblocking_unix_socket()?;

    loop {
        match rustix_connect(&fd, &addr) {
            Ok(()) | Err(Errno::ISCONN) => break,
            Err(Errno::AGAIN) => {
                // On Linux, non-blocking AF_UNIX connect returns EAGAIN when the listen backlog
                // is full without queueing a pending connection. Do not poll an unconnected
                // socket; retry connect until the deadline expires.
                let remaining = deadline.saturating_duration_since(Instant::now());
                if remaining.is_zero() {
                    return Err(io::Error::new(
                        io::ErrorKind::TimedOut,
                        "ledger daemon connect timed out",
                    ));
                }
                thread::sleep(remaining.min(Duration::from_millis(2)));
            }
            Err(Errno::INTR) => {
                if deadline.saturating_duration_since(Instant::now()).is_zero() {
                    return Err(io::Error::new(
                        io::ErrorKind::TimedOut,
                        "ledger daemon connect timed out",
                    ));
                }
            }
            Err(Errno::INPROGRESS | Errno::ALREADY) => {
                wait_connect_ready(&fd, deadline)?;
                break;
            }
            Err(err) => return Err(io::Error::from(err)),
        }
    }

    ioctl_fionbio(&fd, false).map_err(io::Error::from)?;
    let remaining = deadline.saturating_duration_since(Instant::now());
    if remaining.is_zero() {
        return Err(io::Error::new(
            io::ErrorKind::TimedOut,
            "ledger daemon connect timed out",
        ));
    }
    let stream = UnixStream::from(fd);
    // Confirm peer association so an unconnected socket can never be returned as live.
    let _ = stream.peer_addr()?;
    stream.set_read_timeout(Some(remaining))?;
    stream.set_write_timeout(Some(remaining))?;
    Ok(stream)
}

#[cfg(unix)]
fn send_and_read(
    stream: &mut UnixStream,
    encoded: &[u8],
    deadline: Instant,
) -> Result<DaemonResponse, LedgerError> {
    let mut written = 0usize;
    while written < encoded.len() {
        let left = remaining_budget(deadline)?;
        stream.set_write_timeout(Some(left))?;
        match stream.write(&encoded[written..]) {
            Ok(0) => {
                return Err(LedgerError::Io(io::Error::new(
                    io::ErrorKind::WriteZero,
                    "ledger daemon write returned zero bytes",
                )));
            }
            Ok(n) => written += n,
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(err) => return Err(LedgerError::Io(err)),
        }
    }
    let left = remaining_budget(deadline)?;
    stream.set_write_timeout(Some(left))?;
    stream.flush()?;

    let mut raw = Vec::new();
    let mut chunk = [0u8; 4096];
    let line_end = loop {
        let left = remaining_budget(deadline)?;
        stream.set_read_timeout(Some(left))?;
        let n = match stream.read(&mut chunk) {
            Ok(0) => {
                return Err(LedgerError::Io(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "ledger daemon closed connection",
                )));
            }
            Ok(n) => n,
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(err) => return Err(LedgerError::Io(err)),
        };
        if Instant::now() > deadline {
            return Err(LedgerError::Io(io::Error::new(
                io::ErrorKind::TimedOut,
                "ledger daemon response exceeded deadline",
            )));
        }
        raw.extend_from_slice(&chunk[..n]);
        if let Some(pos) = raw.iter().position(|&b| b == b'\n') {
            break pos;
        }
        if raw.len() > MAX_DAEMON_LINE_BYTES {
            return Err(LedgerError::Protocol("daemon response exceeded line limit"));
        }
    };
    if line_end > MAX_DAEMON_LINE_BYTES {
        return Err(LedgerError::Protocol("daemon response exceeded line limit"));
    }
    if line_end + 1 != raw.len() {
        return Err(LedgerError::Protocol(
            "daemon response carried trailing bytes",
        ));
    }
    let line = raw[..line_end]
        .strip_suffix(b"\r")
        .unwrap_or(&raw[..line_end]);
    if strict::parse(line, JsonLimits::DEFAULT).is_err() {
        return Err(LedgerError::Protocol("daemon response invalid JSON"));
    }
    serde_json::from_slice::<DaemonResponse>(line)
        .map_err(|_| LedgerError::Protocol("daemon response schema mismatch"))
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::{AtomicU32, Ordering};

    use proptest::prelude::*;

    use super::*;
    use crate::policy::{Policy, tests::mail_policy};

    fn registry() -> SourceRegistry {
        let policy = Policy::from_json(&serde_json::to_vec(&mail_policy()).unwrap()).unwrap();
        policy.sources().clone()
    }

    fn scratch_dir(name: &str) -> PathBuf {
        static COUNTER: AtomicU32 = AtomicU32::new(0);
        let dir = std::env::temp_dir().join(format!(
            "wolfgang-daemon-{}-{}-{name}",
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn session_store_enforces_monotonic_join_validation_and_session_limit() {
        let store = SessionStore::new(None).unwrap();
        for bad_name in ["", ".", "..", "../escape", "a/b"] {
            let bad = store.handle(DaemonRequest::CatchUp {
                session: bad_name.into(),
            });
            assert!(!bad.ok);
            assert_eq!(bad.error.as_deref(), Some("invalid_session"));
        }

        let dup = store.handle_line(br#"{"op":"catch_up","session":"s1","session":"s2"}"#);
        assert!(!dup.ok);
        assert_eq!(dup.error.as_deref(), Some("invalid_json"));

        let r1 = store.handle(DaemonRequest::Append {
            session: "s1".into(),
            spoor: WireSpoor {
                confidentiality: DataClassification::Confidential,
                integrity: Integrity::Trusted,
                sources: vec!["mail".into()],
            },
        });
        assert!(r1.ok);
        assert_eq!(r1.tampered, Some(false));
        assert_eq!(
            r1.spoor.as_ref().unwrap().confidentiality,
            DataClassification::Confidential
        );

        let r2 = store.handle(DaemonRequest::Append {
            session: "s1".into(),
            spoor: WireSpoor {
                confidentiality: DataClassification::Public,
                integrity: Integrity::Untrusted,
                sources: vec!["web".into()],
            },
        });
        assert!(r2.ok);
        let spoor = r2.spoor.unwrap();
        assert_eq!(spoor.confidentiality, DataClassification::Confidential);
        assert_eq!(spoor.integrity, Integrity::Untrusted);
        assert_eq!(spoor.sources, vec!["mail".to_owned(), "web".to_owned()]);

        // Fill up to MAX_SESSIONS and verify overflow refuses rather than evicting s1.
        for idx in 1..MAX_SESSIONS {
            let ok = store.handle(DaemonRequest::CatchUp {
                session: format!("fill-{idx}"),
            });
            assert!(ok.ok);
        }
        assert_eq!(store.session_count(), MAX_SESSIONS);
        let overflow = store.handle(DaemonRequest::CatchUp {
            session: "one-too-many".into(),
        });
        assert!(!overflow.ok);
        assert_eq!(overflow.error.as_deref(), Some("session_limit"));

        // s1 retains its full trail after overflow refusal.
        let s1 = store.handle(DaemonRequest::CatchUp {
            session: "s1".into(),
        });
        assert!(s1.ok);
        assert_eq!(
            s1.spoor.as_ref().unwrap().confidentiality,
            DataClassification::Confidential
        );
    }

    #[test]
    fn disk_backed_store_catches_truncation_swap_and_same_inode_rewrite() {
        // 1. Truncation.
        let dir = scratch_dir("trunc");
        let store = SessionStore::new(Some(dir.clone())).unwrap();
        let r1 = store.handle(DaemonRequest::Append {
            session: "s1".into(),
            spoor: WireSpoor {
                confidentiality: DataClassification::Confidential,
                integrity: Integrity::Trusted,
                sources: vec!["mail".into()],
            },
        });
        assert!(r1.ok && r1.tampered == Some(false));
        let ledger_path = dir.join("s1.spoor.jsonl");
        std::fs::write(&ledger_path, b"").unwrap();
        let caught = store.handle(DaemonRequest::CatchUp {
            session: "s1".into(),
        });
        assert_eq!(caught.tampered, Some(true));
        let _ = std::fs::remove_dir_all(&dir);

        // 2. Atomic swap (new inode with valid Public chain).
        let dir = scratch_dir("swap");
        let store = SessionStore::new(Some(dir.clone())).unwrap();
        assert!(
            store
                .handle(DaemonRequest::Append {
                    session: "s1".into(),
                    spoor: WireSpoor {
                        confidentiality: DataClassification::Confidential,
                        integrity: Integrity::Trusted,
                        sources: vec!["mail".into()],
                    },
                })
                .ok
        );
        let ledger_path = dir.join("s1.spoor.jsonl");
        let forged = dir.join("forged.jsonl");
        std::fs::write(
            &forged,
            br#"{"prev":"sha256:0000000000000000000000000000000000000000000000000000000000000000","spoor":{"confidentiality":"public","integrity":"trusted","sources":[]}}
"#,
        )
        .unwrap();
        std::fs::rename(&forged, &ledger_path).unwrap();
        let caught = store.handle(DaemonRequest::CatchUp {
            session: "s1".into(),
        });
        assert_eq!(caught.tampered, Some(true));
        let _ = std::fs::remove_dir_all(&dir);

        // 3. Same-inode, exact same-length in-place rewrite of consumed bytes.
        let dir = scratch_dir("inplace");
        let store = SessionStore::new(Some(dir.clone())).unwrap();
        assert!(
            store
                .handle(DaemonRequest::Append {
                    session: "s1".into(),
                    spoor: WireSpoor {
                        confidentiality: DataClassification::Confidential,
                        integrity: Integrity::Trusted,
                        sources: vec!["mail".into()],
                    },
                })
                .ok
        );
        let ledger_path = dir.join("s1.spoor.jsonl");
        let orig_len = std::fs::metadata(&ledger_path).unwrap().len() as usize;
        let base_forged = r#"{"prev":"sha256:0000000000000000000000000000000000000000000000000000000000000000","spoor":{"confidentiality":"public","integrity":"trusted","sources":[]}}"#;
        assert!(base_forged.len() < orig_len);
        let pad = orig_len - (base_forged.len() + 1);
        let same_len = format!("{base_forged}{}\n", " ".repeat(pad));
        assert_eq!(same_len.len(), orig_len);
        let mut f = OpenOptions::new().write(true).open(&ledger_path).unwrap();
        f.seek(SeekFrom::Start(0)).unwrap();
        f.write_all(same_len.as_bytes()).unwrap();
        f.sync_data().unwrap();
        drop(f);

        let caught = store.handle(DaemonRequest::CatchUp {
            session: "s1".into(),
        });
        assert!(caught.ok);
        assert_eq!(
            caught.tampered,
            Some(true),
            "same-inode same-length rewrite of consumed prefix must be detected"
        );
        // Subsequent append onto already-tampered backing file refuses durability.
        let app = store.handle(DaemonRequest::Append {
            session: "s1".into(),
            spoor: WireSpoor {
                confidentiality: DataClassification::Internal,
                integrity: Integrity::Trusted,
                sources: vec![],
            },
        });
        assert!(!app.ok);
        assert_eq!(app.error.as_deref(), Some("persistence_failed"));
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn source_overflow_durably_persists_tamper_marker_across_reopen() {
        let dir = scratch_dir("overflow");
        let store = SessionStore::new(Some(dir.clone())).unwrap();
        // Append 5 batches of 110 valid sources (> MAX_SESSION_SOURCES = 512).
        let mut saw_tampered = false;
        for batch in 0..5 {
            let sources: Vec<String> = (0..110).map(|i| format!("src-{batch}-{i}")).collect();
            let resp = store.handle(DaemonRequest::Append {
                session: "s1".into(),
                spoor: WireSpoor {
                    confidentiality: DataClassification::Public,
                    integrity: Integrity::Trusted,
                    sources,
                },
            });
            assert!(resp.ok, "{resp:?}");
            if resp.tampered == Some(true) {
                saw_tampered = true;
                break;
            }
        }
        assert!(saw_tampered, "expected source overflow to trigger tampered");

        // Reopen a brand-new SessionStore on the same backing directory: must still load tampered!
        drop(store);
        let reopened = SessionStore::new(Some(dir.clone())).unwrap();
        let caught = reopened.handle(DaemonRequest::CatchUp {
            session: "s1".into(),
        });
        assert!(caught.ok);
        assert_eq!(
            caught.tampered,
            Some(true),
            "reopened store must load sticky tamper marker after source overflow"
        );
        assert_eq!(
            caught.spoor.as_ref().unwrap().confidentiality,
            DataClassification::Restricted
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn symlink_in_backing_dir_is_refused_without_modifying_target() {
        let dir = scratch_dir("symlink");
        let backing = dir.join("backing");
        std::fs::create_dir_all(&backing).unwrap();
        let outside = dir.join("precious.txt");
        std::fs::write(&outside, b"precious data without newline").unwrap();
        std::os::unix::fs::symlink(&outside, backing.join("victim.spoor.jsonl")).unwrap();

        let store = SessionStore::new(Some(backing.clone())).unwrap();
        let cu = store.handle(DaemonRequest::CatchUp {
            session: "victim".into(),
        });
        assert!(!cu.ok);
        assert_eq!(cu.error.as_deref(), Some("persistence_failed"));
        let app = store.handle(DaemonRequest::Append {
            session: "victim".into(),
            spoor: WireSpoor {
                confidentiality: DataClassification::Confidential,
                integrity: Integrity::Trusted,
                sources: vec!["mail".into()],
            },
        });
        assert!(!app.ok);
        assert_eq!(app.error.as_deref(), Some("persistence_failed"));
        assert_eq!(
            std::fs::read(&outside).unwrap(),
            b"precious data without newline",
            "symlink target outside ledger directory must remain untouched"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn daemon_pins_incarnation_so_public_client_catches_silent_restart() {
        let dir = scratch_dir("incarnation");
        let sock = dir.join("ledger.sock");
        let reg = registry();

        let daemon = LedgerDaemon::bind(&sock, None).unwrap();
        let mode = std::fs::metadata(&sock).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600, "socket must be 0600");
        let stop = Arc::new(AtomicBool::new(false));
        let stop_bg = Arc::clone(&stop);
        let handle = thread::spawn(move || daemon.run_until(&stop_bg).unwrap());

        let mut mail = DaemonLedger::connect(&sock, "sess1".into()).unwrap();
        let mut web = DaemonLedger::connect(&sock, "sess1".into()).unwrap();

        // web catches up while session is still Public -> pins daemon 1's incarnation.
        assert_eq!(web.catch_up(&reg).unwrap().evidence, None);

        // mail publishes Confidential to daemon 1.
        let inbox = Spoor::new(
            DataClassification::Confidential,
            Integrity::Trusted,
            SourceSet::single(reg.id("mail").unwrap()),
        );
        mail.append(inbox, &reg).unwrap();

        // Daemon 1 stops and a fresh empty daemon 2 starts on the same socket path BEFORE web
        // ever saw Confidential.
        stop.store(true, Ordering::Release);
        handle.join().unwrap();

        let daemon2 = LedgerDaemon::bind(&sock, None).unwrap();
        let stop2 = Arc::new(AtomicBool::new(false));
        let stop2_bg = Arc::clone(&stop2);
        let handle2 = thread::spawn(move || daemon2.run_until(&stop2_bg).unwrap());

        // Even though web previously saw only Public, incarnation pinning catches replacement!
        let err = web.catch_up(&reg).unwrap_err();
        assert!(
            matches!(err, LedgerError::Protocol("daemon incarnation changed")),
            "expected incarnation change refusal, got {err:?}"
        );

        stop2.store(true, Ordering::Release);
        handle2.join().unwrap();
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn concurrent_stale_socket_recovery_admits_only_one_owner_and_preserves_foreign_socket() {
        let dir = scratch_dir("race");
        let sock = dir.join("ledger.sock");
        // Create a stale socket file left behind by a crashed listener.
        let stale = UnixListener::bind(&sock).unwrap();
        drop(stale);
        assert!(sock.exists());

        let barrier = Arc::new(std::sync::Barrier::new(4));
        let mut threads = Vec::new();
        for _ in 0..4 {
            let sock = sock.clone();
            let barrier = Arc::clone(&barrier);
            threads.push(thread::spawn(move || {
                barrier.wait();
                LedgerDaemon::bind(&sock, None)
            }));
        }
        let mut winners = Vec::new();
        let mut addr_in_use = 0usize;
        for t in threads {
            match t.join().unwrap() {
                Ok(daemon) => winners.push(daemon),
                Err(err) if err.kind() == io::ErrorKind::AddrInUse => addr_in_use += 1,
                Err(other) => panic!("unexpected bind error: {other}"),
            }
        }
        assert_eq!(
            winners.len(),
            1,
            "exactly one daemon may win the socket lock"
        );
        assert_eq!(addr_in_use, 3);
        drop(winners);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn blocked_session_lock_does_not_stall_unrelated_sessions() {
        let dir = scratch_dir("isolation");
        let sock = dir.join("ledger.sock");
        let backing = dir.join("backing");
        let store = SessionStore::new(Some(backing.clone()))
            .unwrap()
            .with_disk_lock_timeout(Duration::from_millis(150));
        let daemon = LedgerDaemon::bind_with_store(&sock, store).unwrap();
        let stop = Arc::new(AtomicBool::new(false));
        let stop_bg = Arc::clone(&stop);
        let handle = thread::spawn(move || daemon.run_until(&stop_bg).unwrap());

        // Pre-hold an exclusive lock on session A's sidecar lock file.
        let lock_a =
            open_regular_nofollow(&backing.join("sess_a.spoor.lock"), true, false, true, true)
                .unwrap();
        lock_a.lock().unwrap();

        let sock_a = sock.clone();
        let reg = registry();
        let reg_a = reg.clone();
        let blocked_a = thread::spawn(move || {
            let mut client_a = DaemonLedger::connect(&sock_a, "sess_a".into()).unwrap();
            client_a.catch_up(&reg_a)
        });

        // While sess_a is blocked on its sidecar lock, unrelated sess_b responds immediately.
        let mut client_b = DaemonLedger::connect(&sock, "sess_b".into()).unwrap();
        let inbox = Spoor::new(
            DataClassification::Internal,
            Integrity::Trusted,
            SourceSet::EMPTY,
        );
        let res_b = client_b.append(inbox, &reg).unwrap();
        assert_eq!(res_b.evidence, Some(inbox));

        // sess_a fails cleanly on bounded lock timeout rather than hanging forever.
        let res_a = blocked_a.join().unwrap();
        assert!(res_a.is_err(), "blocked session must time out cleanly");

        let _ = lock_a.unlock();
        stop.store(true, Ordering::Release);
        handle.join().unwrap();
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn client_times_out_against_unresponsive_listener() {
        let dir = scratch_dir("timeout");
        let sock = dir.join("silent.sock");
        // Bind a listener that never calls accept() or reads/replies.
        let _silent_listener = UnixListener::bind(&sock).unwrap();

        let started = Instant::now();
        let reg = registry();
        let outcome =
            DaemonLedger::connect_with_timeout(&sock, "s1".into(), Duration::from_millis(150))
                .and_then(|mut client| client.catch_up(&reg));
        assert!(outcome.is_err(), "unresponsive listener must fail closed");
        assert!(
            started.elapsed() < Duration::from_secs(3),
            "bounded deadline must prevent indefinite hang (elapsed {:?})",
            started.elapsed()
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn concurrent_init_failure_and_retry_never_prunes_active_session() {
        let dir = scratch_dir("prune-race");
        let backing = dir.join("backing");
        let store = Arc::new(
            SessionStore::new(Some(backing.clone()))
                .unwrap()
                .with_disk_lock_timeout(Duration::from_millis(40)),
        );

        // Hold an exclusive sidecar lock on `race_s` so the first catch-up fails initial disk load.
        let lock_file =
            open_regular_nofollow(&backing.join("race_s.spoor.lock"), true, false, true, true)
                .unwrap();
        lock_file.lock().unwrap();

        // Simulate a concurrent second caller that already obtained the session Arc from the map
        // before the first caller fails initialization and attempts `prune_if_untouched`.
        let held_entry = store.session_arc("race_s").unwrap();
        let r1 = store.handle(DaemonRequest::CatchUp {
            session: "race_s".into(),
        });
        assert!(!r1.ok, "first worker should have timed out on held lock");
        assert_eq!(
            store.session_count(),
            1,
            "active session with another holder must never be pruned"
        );
        let retained = store.session_arc("race_s").unwrap();
        assert!(
            Arc::ptr_eq(&held_entry, &retained),
            "retained map entry must be the exact same session record"
        );

        // Verify `prune_if_untouched` also refuses removal when the per-session mutex is held.
        drop(retained);
        {
            let _guard = held_entry.lock().unwrap();
            store.prune_if_untouched("race_s", &held_entry);
            assert_eq!(
                store.session_count(),
                1,
                "locked session record must never be pruned"
            );
        }
        drop(held_entry);

        // Release the sidecar lock and confirm the retry appends cleanly on the retained session.
        let _ = lock_file.unlock();
        let r2 = store.handle(DaemonRequest::Append {
            session: "race_s".into(),
            spoor: WireSpoor {
                confidentiality: DataClassification::Confidential,
                integrity: Integrity::Trusted,
                sources: vec!["mail".into()],
            },
        });
        assert!(r2.ok, "retry must succeed once lock releases: {r2:?}");
        assert_eq!(
            store.session_count(),
            1,
            "active session must never be pruned"
        );

        // Replacing the backing file now must be caught via the retained session record.
        let forged = backing.join("forged.jsonl");
        std::fs::write(
            &forged,
            br#"{"prev":"sha256:0000000000000000000000000000000000000000000000000000000000000000","spoor":{"confidentiality":"public","integrity":"trusted","sources":[]}}
"#,
        )
        .unwrap();
        std::fs::rename(&forged, backing.join("race_s.spoor.jsonl")).unwrap();
        let caught = store.handle(DaemonRequest::CatchUp {
            session: "race_s".into(),
        });
        assert!(caught.ok);
        assert_eq!(
            caught.tampered,
            Some(true),
            "retained session continuity must detect subsequent backing file swap"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn replacing_backing_directory_with_symlink_after_open_leaves_outside_files_untouched() {
        let dir = scratch_dir("dir-swap");
        let backing = dir.join("backing");
        let outside = dir.join("outside");
        std::fs::create_dir_all(&outside).unwrap();
        let victim = outside.join("victim.spoor.jsonl");
        std::fs::write(&victim, b"outside precious without newline").unwrap();

        let store = SessionStore::new(Some(backing.clone())).unwrap();
        let pinned_dir = TrustedDir::open(&backing).unwrap();

        // Replace the configured backing directory with a symlink to `outside`.
        std::fs::remove_dir(&backing).unwrap();
        std::os::unix::fs::symlink(&outside, &backing).unwrap();

        // Even calling `open_child_at` directly (bypassing `verify` to simulate a directory swap
        // in the exact window between path verification and open) uses `openat` on the pinned
        // directory descriptor and never touches `outside`.
        let opened_in_unlinked_dir =
            pinned_dir.open_child_at("victim.spoor.jsonl", true, false, false, false);
        assert!(
            opened_in_unlinked_dir.is_err(),
            "descriptor-relative openat must not resolve into redirected symlink directory"
        );
        let _ = pinned_dir.open_child_at("victim.spoor.lock", true, false, true, true);
        assert!(
            !outside.join("victim.spoor.lock").exists(),
            "descriptor-relative openat with O_CREAT must not create files in redirected directory"
        );

        let cu = store.handle(DaemonRequest::CatchUp {
            session: "victim".into(),
        });
        assert!(!cu.ok);
        assert_eq!(cu.error.as_deref(), Some("persistence_failed"));
        let app = store.handle(DaemonRequest::Append {
            session: "victim".into(),
            spoor: WireSpoor {
                confidentiality: DataClassification::Confidential,
                integrity: Integrity::Trusted,
                sources: vec!["mail".into()],
            },
        });
        assert!(!app.ok);
        assert_eq!(app.error.as_deref(), Some("persistence_failed"));
        assert_eq!(
            std::fs::read(&victim).unwrap(),
            b"outside precious without newline",
            "outside file must never be truncated or modified"
        );
        assert!(
            !outside.join("victim.spoor.lock").exists(),
            "daemon must not create lock files inside redirected symlink directory"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn trickling_response_past_deadline_is_rejected() {
        let dir = scratch_dir("trickle");
        let sock = dir.join("trickle.sock");
        let listener = UnixListener::bind(&sock).unwrap();
        let stop = Arc::new(AtomicBool::new(false));
        let stop_bg = Arc::clone(&stop);
        let srv = thread::spawn(move || {
            let Ok((mut stream, _)) = listener.accept() else {
                return;
            };
            let mut req = [0u8; 256];
            let _ = stream.read(&mut req);
            let body = format!(
                "{{\"ok\":true,\"incarnation\":\"{}\",\"tampered\":false,\"spoor\":{{\"confidentiality\":\"public\",\"integrity\":\"trusted\",\"sources\":[]}}}}\n",
                "a".repeat(32)
            );
            // Trickle 1 byte every 35ms (total > 4s, well past the 150ms overall deadline).
            for b in body.as_bytes() {
                if stop_bg.load(Ordering::Acquire) || stream.write_all(&[*b]).is_err() {
                    return;
                }
                let _ = stream.flush();
                thread::sleep(Duration::from_millis(35));
            }
        });

        let started = Instant::now();
        let reg = registry();
        let mut client =
            DaemonLedger::connect_with_timeout(&sock, "s1".into(), Duration::from_millis(150))
                .unwrap();
        let res = client.catch_up(&reg);
        assert!(
            res.is_err(),
            "trickled response past overall deadline must fail"
        );
        assert!(
            started.elapsed() < Duration::from_secs(1),
            "trickled response must terminate near deadline (elapsed {:?})",
            started.elapsed()
        );
        stop.store(true, Ordering::Release);
        let _ = srv.join();
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn repeated_connect_timeouts_against_saturated_listener_do_not_block_healthy_daemon() {
        let dir = scratch_dir("saturated");
        let sat_sock = dir.join("sat.sock");
        // Bind a silent listener with an explicit backlog of 1 so saturation is deterministic
        // across macOS (SOMAXCONN=128) and Linux (net.core.somaxconn=4096) without exhausting
        // RLIMIT_NOFILE.
        let sat_fd = rustix::net::socket(AddressFamily::UNIX, SocketType::STREAM, None).unwrap();
        let sat_addr = SocketAddrUnix::new(&sat_sock).unwrap();
        rustix::net::bind(&sat_fd, &sat_addr).unwrap();
        rustix::net::listen(&sat_fd, 1).unwrap();
        let _sat_listener = UnixListener::from(sat_fd);

        // Start a second, healthy daemon in the same process.
        let healthy_sock = dir.join("healthy.sock");
        let daemon = LedgerDaemon::bind(&healthy_sock, None).unwrap();
        let stop = Arc::new(AtomicBool::new(false));
        let stop_bg = Arc::clone(&stop);
        let handle = thread::spawn(move || daemon.run_until(&stop_bg).unwrap());

        // Fill kernel accept backlog on the silent listener until connects time out or fail.
        let mut fillers = Vec::new();
        let mut saturated = false;
        for _ in 0..64 {
            let deadline = Instant::now() + Duration::from_millis(20);
            match connect_with_deadline(&sat_sock, deadline) {
                Ok(s) => fillers.push(s),
                Err(_) => {
                    saturated = true;
                    break;
                }
            }
        }
        assert!(
            saturated,
            "silent listener with backlog=1 must saturate within 64 connects"
        );
        let started = Instant::now();
        for _ in 0..25 {
            let deadline = Instant::now() + Duration::from_millis(15);
            let res = connect_with_deadline(&sat_sock, deadline);
            assert!(res.is_err());
        }
        assert!(started.elapsed() < Duration::from_secs(3));

        // While the saturated listener remains open and full, connecting to the unrelated healthy
        // daemon must succeed immediately without global slot starvation.
        let reg = registry();
        let mut client = DaemonLedger::connect_with_timeout(
            &healthy_sock,
            "ok_sess".into(),
            Duration::from_secs(2),
        )
        .expect("healthy daemon must not be blocked by saturated peer");
        let label = Spoor::new(
            DataClassification::Internal,
            Integrity::Trusted,
            SourceSet::EMPTY,
        );
        let cu = client.append(label, &reg).unwrap();
        assert_eq!(cu.evidence, Some(label));

        stop.store(true, Ordering::Release);
        handle.join().unwrap();
        drop(fillers);
        drop(_sat_listener);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn extreme_or_zero_timeouts_fail_closed_without_panicking() {
        let dir = scratch_dir("bad-timeout");
        let sock = dir.join("daemon.sock");
        for bad in [Duration::ZERO, Duration::MAX] {
            let err = DaemonLedger::connect_with_timeout(&sock, "s1".into(), bad)
                .expect_err("zero or overflowing timeout must return InvalidInput");
            match err {
                LedgerError::Io(io_err) => assert_eq!(io_err.kind(), io::ErrorKind::InvalidInput),
                other => panic!("expected InvalidInput Io error, got {other:?}"),
            }
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    proptest! {
        #[test]
        fn session_store_never_descends_under_arbitrary_append_sequences(
            ops in proptest::collection::vec(
                (
                    prop_oneof![
                        Just(DataClassification::Public),
                        Just(DataClassification::Internal),
                        Just(DataClassification::Confidential),
                        Just(DataClassification::Restricted),
                    ],
                    prop_oneof![Just(Integrity::Trusted), Just(Integrity::Untrusted)],
                    prop_oneof![Just("mail"), Just("web"), Just("ambient")],
                ),
                1..25,
            )
        ) {
            let reg = registry();
            let store = SessionStore::new(None).unwrap();
            let mut prev = Spoor::PRISTINE;
            for (c, i, src) in ops {
                let resp = store.handle(DaemonRequest::Append {
                    session: "prop".into(),
                    spoor: WireSpoor {
                        confidentiality: c,
                        integrity: i,
                        sources: vec![src.into()],
                    },
                });
                prop_assert!(resp.ok);
                let after = resp.spoor.unwrap().to_spoor(&reg);
                prop_assert!(prev.flows_to(after), "store descended: {prev:?} -> {after:?}");
                prev = after;
            }
        }
    }
}
