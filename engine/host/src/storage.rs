//! Storage-agnostic async persistence seam, in-memory partitioned log, and
//! crash-safe SHA-256 framed write-ahead log (`FilePartitionStorage`).
//!
//! Both backends uphold the five storage axioms `(S1)-(S5)`:
//! - `(S1)` total durable prefix without holes;
//! - `(S2)` strictly sequential append monotonicity;
//! - `(S3')` durable monotonic epoch fencing surviving restart;
//! - `(S4)` atomic durable commit (`sync_data` + SHA-256 frame integrity + torn-tail truncation);
//! - `(S5)` immediate read-after-durable-write visibility.

use std::collections::{BTreeMap, VecDeque};
use std::fs::{self, File, OpenOptions};
use std::future::Future;
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::pin::Pin;
use std::sync::{Arc, RwLock};

use loup::extract::{LeaseVerifyRefusal, step_lease_verify};
use loup::{
    DedupWindow, DurableLogRecord, Epoch, LeaseGeneration, LeaseToken, Offset, PartitionId,
    PartitionStorage, RecordKind, RecoverySnapshot, RequestId, SessionId, StorageError, Tick,
    WorkspaceCasTransition, WorkspaceVersion,
};
use sha2::{Digest, Sha256};

const WAL_MAGIC: &[u8; 8] = b"LOUPWAL2";
const CHECKPOINT_MAGIC: &[u8; 8] = b"LOUPCKP1";
// magic(8) + partition(4) + offset(8) + epoch(8) + session(8) + request_id(8)
// + kind(1) + ws_cas_flag(1) + ws_expected(8) + ws_next(8) + payload_len(4) = 66 bytes
const WAL_HEADER_BYTES: usize = 8 + 4 + 8 + 8 + 8 + 8 + 1 + 1 + 8 + 8 + 4;
const META_BODY_BYTES: usize = 8 + 8 + 8 + 1 + 8; // 33 bytes
const SHA256_BYTES: usize = 32;
const EPOCH_FILE_NAME: &str = "epoch.meta";
const CHECKPOINT_FILE_NAME: &str = "checkpoint.meta";
const WAL_FILE_NAME: &str = "partition.wal";
const MAX_CHECKPOINT_BYTES: usize = 16 * 1024 * 1024;

const DEFAULT_DEDUP_WINDOW_CAPACITY: usize = 1_024;
const DEFAULT_MAX_DEDUP_SESSIONS: usize = 4_096;

/// Boxed future alias used by the object-safe [`AsyncPartitionStorage`] trait.
pub type StorageFuture<'a, T> = Pin<Box<dyn Future<Output = Result<T, StorageError>> + Send + 'a>>;

/// Pluggable async storage backend for a single `lupum` partition.
///
/// Swap in disk-backed WAL segments, Fluvio topics, SQLite, or tiered object storage
/// without modifying `loup`, `lupe`, `lupo`, or `loopem`.
pub trait AsyncPartitionStorage: Send + Sync {
    /// Current durable leader fencing epoch (`(S3')`).
    fn durable_epoch(&self) -> StorageFuture<'_, Epoch>;

    /// Lowest retained offset still readable on storage.
    fn retention_floor(&self) -> StorageFuture<'_, Offset>;

    /// Current committed tail offset (`(S1)`, `(S2)`).
    fn tail_offset(&self) -> StorageFuture<'_, Offset>;

    /// Current durable whole-workspace CAS version persisted alongside this partition.
    fn workspace_version(&self) -> StorageFuture<'_, WorkspaceVersion>;

    /// Latest durable [`RecoverySnapshot`] checkpoint persisted before segment compaction, if any.
    fn durable_checkpoint(&self) -> StorageFuture<'_, Option<RecoverySnapshot>>;

    /// Highest session identifier retired by compaction below `retention_floor`, if any.
    fn compacted_session_floor(&self) -> StorageFuture<'_, Option<SessionId>>;

    /// Currently active durable lease grant on storage, if any.
    fn active_lease(&self) -> StorageFuture<'_, Option<LeaseToken>>;

    /// Atomically installs a monotonic-generation lease grant under `expected_epoch`.
    fn install_lease(
        &self,
        expected_epoch: Epoch,
        lease: LeaseToken,
        now_tick: Tick,
    ) -> StorageFuture<'_, ()>;

    /// Atomically revokes `lease` under `expected_epoch` so delayed protected appends fail.
    fn revoke_lease(&self, expected_epoch: Epoch, lease: LeaseToken) -> StorageFuture<'_, ()>;

    /// Durably bumps the fencing epoch (`new_epoch > current`), clearing prior-epoch leases.
    fn fence_epoch(&self, new_epoch: Epoch) -> StorageFuture<'_, Epoch>;

    /// Atomically persists `record` under `expected_epoch` and optional `required_lease`
    /// validated against fresh trusted monotonic `commit_tick` (`(S2)-(S4)`).
    fn append(
        &self,
        expected_epoch: Epoch,
        required_lease: Option<LeaseToken>,
        commit_tick: Tick,
        record: DurableLogRecord,
    ) -> StorageFuture<'_, Offset>;

    /// Reads up to `max_records` owned record snapshots from `from_offset` with immediate
    /// read-after-write visibility (`(S5)`).
    fn read_range(
        &self,
        from_offset: Offset,
        max_records: usize,
    ) -> StorageFuture<'_, Vec<DurableLogRecord>>;

    /// Durably validates (via exact replay) and persists `checkpoint` before reclaiming records
    /// strictly below `up_to_offset`, iff `expected_epoch == durable_epoch()`.
    fn compact_below(
        &self,
        expected_epoch: Epoch,
        up_to_offset: Offset,
        checkpoint: RecoverySnapshot,
    ) -> StorageFuture<'_, usize>;
}

#[derive(Debug)]
struct MemoryInner {
    partition: PartitionId,
    epoch: Epoch,
    retention_floor: Offset,
    tail_offset: Offset,
    workspace_version: WorkspaceVersion,
    dedup_window_capacity: usize,
    max_dedup_sessions: usize,
    durable_checkpoint: Option<RecoverySnapshot>,
    compacted_session_floor: Option<SessionId>,
    active_lease: Option<LeaseToken>,
    highest_lease_generation: LeaseGeneration,
    lease_high_water_tick: Tick,
    max_record_bytes: usize,
    records: VecDeque<DurableLogRecord>,
}

/// Deterministic in-memory partitioned append-only log satisfying `(S1)-(S5)`.
#[derive(Clone, Debug)]
pub struct MemoryPartitionStorage {
    inner: Arc<RwLock<MemoryInner>>,
}

impl MemoryPartitionStorage {
    /// Creates an empty partition log initialized at `initial_epoch` with payload ceiling `max_record_bytes`.
    pub fn new(initial_epoch: Epoch, max_record_bytes: usize) -> Self {
        Self::for_partition(PartitionId(0), initial_epoch, max_record_bytes)
    }

    /// Creates an empty partition log for `partition` initialized at `initial_epoch`.
    pub fn for_partition(
        partition: PartitionId,
        initial_epoch: Epoch,
        max_record_bytes: usize,
    ) -> Self {
        Self {
            inner: Arc::new(RwLock::new(MemoryInner {
                partition,
                epoch: initial_epoch,
                retention_floor: Offset(0),
                tail_offset: Offset(0),
                workspace_version: WorkspaceVersion(0),
                dedup_window_capacity: DEFAULT_DEDUP_WINDOW_CAPACITY,
                max_dedup_sessions: DEFAULT_MAX_DEDUP_SESSIONS,
                durable_checkpoint: None,
                compacted_session_floor: None,
                active_lease: None,
                highest_lease_generation: LeaseGeneration(0),
                lease_high_water_tick: Tick(0),
                max_record_bytes,
                records: VecDeque::new(),
            })),
        }
    }

    /// Configures the dedup limits used for exact-replay compaction checkpoint validation.
    pub fn with_dedup_limits(
        self,
        dedup_window_capacity: usize,
        max_dedup_sessions: usize,
    ) -> Self {
        {
            let mut guard = self.inner.write().expect("storage lock");
            guard.dedup_window_capacity = dedup_window_capacity.max(1);
            guard.max_dedup_sessions = max_dedup_sessions.max(1);
        }
        self
    }
}

impl PartitionStorage for MemoryPartitionStorage {
    fn partition(&self) -> PartitionId {
        self.inner.read().expect("storage lock").partition
    }

    fn durable_epoch(&self) -> Epoch {
        self.inner.read().expect("storage lock").epoch
    }

    fn tail_offset(&self) -> Offset {
        self.inner.read().expect("storage lock").tail_offset
    }

    fn retention_floor(&self) -> Offset {
        self.inner.read().expect("storage lock").retention_floor
    }

    fn workspace_version(&self) -> WorkspaceVersion {
        self.inner.read().expect("storage lock").workspace_version
    }

    fn durable_checkpoint(&self) -> Option<RecoverySnapshot> {
        self.inner
            .read()
            .expect("storage lock")
            .durable_checkpoint
            .clone()
    }

    fn active_lease(&self) -> Option<LeaseToken> {
        self.inner.read().expect("storage lock").active_lease
    }

    fn lease_high_water_tick(&self) -> Tick {
        self.inner
            .read()
            .expect("storage lock")
            .lease_high_water_tick
    }

    fn install_lease(
        &mut self,
        expected_epoch: Epoch,
        lease: LeaseToken,
        now_tick: Tick,
    ) -> Result<(), StorageError> {
        let mut guard = self.inner.write().expect("storage lock");
        let inner = &mut *guard;
        apply_install_lease(
            inner.epoch,
            &mut inner.active_lease,
            &mut inner.highest_lease_generation,
            &mut inner.lease_high_water_tick,
            expected_epoch,
            lease,
            now_tick,
        )
    }

    fn revoke_lease(
        &mut self,
        expected_epoch: Epoch,
        lease: LeaseToken,
    ) -> Result<(), StorageError> {
        let mut guard = self.inner.write().expect("storage lock");
        let inner = &mut *guard;
        apply_revoke_lease(
            inner.epoch,
            &mut inner.active_lease,
            &mut inner.highest_lease_generation,
            expected_epoch,
            lease,
        )
    }

    fn fence_epoch(&mut self, new_epoch: Epoch) -> Result<Epoch, StorageError> {
        let mut guard = self.inner.write().expect("storage lock");
        if new_epoch.0 <= guard.epoch.0 {
            return Err(StorageError::StaleEpoch {
                presented: new_epoch,
                durable: guard.epoch,
            });
        }
        guard.epoch = new_epoch;
        guard.active_lease = None;
        guard.highest_lease_generation = LeaseGeneration(0);
        Ok(guard.epoch)
    }

    fn append(
        &mut self,
        expected_epoch: Epoch,
        required_lease: Option<LeaseToken>,
        commit_tick: Tick,
        record: DurableLogRecord,
    ) -> Result<Offset, StorageError> {
        let mut guard = self.inner.write().expect("storage lock");
        if expected_epoch != guard.epoch {
            return Err(StorageError::StaleEpoch {
                presented: expected_epoch,
                durable: guard.epoch,
            });
        }
        if record.epoch != expected_epoch {
            return Err(StorageError::StaleEpoch {
                presented: record.epoch,
                durable: guard.epoch,
            });
        }
        if record.partition != guard.partition {
            return Err(StorageError::PartitionMismatch {
                expected: guard.partition,
                observed: record.partition,
            });
        }
        let epoch = guard.epoch;
        let active_lease = guard.active_lease;
        check_append_lease(
            epoch,
            active_lease,
            &mut guard.lease_high_water_tick,
            required_lease,
            commit_tick,
            &record,
        )?;
        if record.payload.len() > guard.max_record_bytes {
            return Err(StorageError::PayloadTooLarge {
                len: record.payload.len(),
                max_bytes: guard.max_record_bytes,
            });
        }
        if record.offset != guard.tail_offset {
            return Err(StorageError::OffsetMismatch {
                requested: record.offset,
                expected: guard.tail_offset,
            });
        }
        let next_ws = check_workspace_cas(guard.workspace_version, record.workspace_cas)?;
        let assigned = guard.tail_offset;
        let next_tail = assigned
            .checked_next()
            .ok_or(StorageError::OffsetOverflow)?;
        guard.records.push_back(record);
        guard.tail_offset = next_tail;
        guard.workspace_version = next_ws;
        Ok(assigned)
    }

    fn read_range(
        &self,
        from_offset: Offset,
        max_records: usize,
    ) -> Result<Vec<DurableLogRecord>, StorageError> {
        let guard = self.inner.read().expect("storage lock");
        if from_offset.0 < guard.retention_floor.0 {
            return Err(StorageError::Compacted {
                requested: from_offset,
                floor: guard.retention_floor,
            });
        }
        if from_offset.0 >= guard.tail_offset.0 || max_records == 0 {
            return Ok(Vec::new());
        }
        let start_idx = (from_offset.0 - guard.retention_floor.0) as usize;
        Ok(guard
            .records
            .iter()
            .skip(start_idx)
            .take(max_records)
            .cloned()
            .collect())
    }

    fn compact_below(
        &mut self,
        expected_epoch: Epoch,
        up_to_offset: Offset,
        checkpoint: RecoverySnapshot,
    ) -> Result<usize, StorageError> {
        let mut guard = self.inner.write().expect("storage lock");
        let inner = &mut *guard;
        if expected_epoch != inner.epoch {
            return Err(StorageError::StaleEpoch {
                presented: expected_epoch,
                durable: inner.epoch,
            });
        }
        let retained_records: Vec<DurableLogRecord> = inner.records.iter().cloned().collect();
        checkpoint.validate_for_compaction(
            inner.partition,
            expected_epoch,
            up_to_offset,
            inner.retention_floor,
            inner.tail_offset,
            inner.workspace_version,
            inner.dedup_window_capacity,
            inner.max_dedup_sessions,
            inner.durable_checkpoint.as_ref(),
            &retained_records,
        )?;
        let capped = up_to_offset.0.min(inner.tail_offset.0);
        inner.durable_checkpoint = Some(checkpoint);
        if capped <= inner.retention_floor.0 {
            return Ok(0);
        }
        let drop_count = (capped - inner.retention_floor.0) as usize;
        for _ in 0..drop_count {
            if let Some(dropped) = inner.records.pop_front() {
                inner.compacted_session_floor = Some(match inner.compacted_session_floor {
                    Some(prev) if prev.0 > dropped.session.0 => prev,
                    _ => dropped.session,
                });
            }
        }
        inner.retention_floor = Offset(capped);
        Ok(drop_count)
    }
}

impl AsyncPartitionStorage for MemoryPartitionStorage {
    fn durable_epoch(&self) -> StorageFuture<'_, Epoch> {
        let epoch = PartitionStorage::durable_epoch(self);
        Box::pin(async move { Ok(epoch) })
    }

    fn retention_floor(&self) -> StorageFuture<'_, Offset> {
        let floor = PartitionStorage::retention_floor(self);
        Box::pin(async move { Ok(floor) })
    }

    fn tail_offset(&self) -> StorageFuture<'_, Offset> {
        let tail = PartitionStorage::tail_offset(self);
        Box::pin(async move { Ok(tail) })
    }

    fn workspace_version(&self) -> StorageFuture<'_, WorkspaceVersion> {
        let ws = PartitionStorage::workspace_version(self);
        Box::pin(async move { Ok(ws) })
    }

    fn durable_checkpoint(&self) -> StorageFuture<'_, Option<RecoverySnapshot>> {
        let ckpt = PartitionStorage::durable_checkpoint(self);
        Box::pin(async move { Ok(ckpt) })
    }

    fn compacted_session_floor(&self) -> StorageFuture<'_, Option<SessionId>> {
        let floor = self
            .inner
            .read()
            .expect("storage lock")
            .compacted_session_floor;
        Box::pin(async move { Ok(floor) })
    }

    fn active_lease(&self) -> StorageFuture<'_, Option<LeaseToken>> {
        let lease = PartitionStorage::active_lease(self);
        Box::pin(async move { Ok(lease) })
    }

    fn install_lease(
        &self,
        expected_epoch: Epoch,
        lease: LeaseToken,
        now_tick: Tick,
    ) -> StorageFuture<'_, ()> {
        let mut clone = self.clone();
        Box::pin(async move {
            PartitionStorage::install_lease(&mut clone, expected_epoch, lease, now_tick)
        })
    }

    fn revoke_lease(&self, expected_epoch: Epoch, lease: LeaseToken) -> StorageFuture<'_, ()> {
        let mut clone = self.clone();
        Box::pin(async move { PartitionStorage::revoke_lease(&mut clone, expected_epoch, lease) })
    }

    fn fence_epoch(&self, new_epoch: Epoch) -> StorageFuture<'_, Epoch> {
        let mut clone = self.clone();
        Box::pin(async move { PartitionStorage::fence_epoch(&mut clone, new_epoch) })
    }

    fn append(
        &self,
        expected_epoch: Epoch,
        required_lease: Option<LeaseToken>,
        commit_tick: Tick,
        record: DurableLogRecord,
    ) -> StorageFuture<'_, Offset> {
        let mut clone = self.clone();
        Box::pin(async move {
            PartitionStorage::append(
                &mut clone,
                expected_epoch,
                required_lease,
                commit_tick,
                record,
            )
        })
    }

    fn read_range(
        &self,
        from_offset: Offset,
        max_records: usize,
    ) -> StorageFuture<'_, Vec<DurableLogRecord>> {
        let result = PartitionStorage::read_range(self, from_offset, max_records);
        Box::pin(async move { result })
    }

    fn compact_below(
        &self,
        expected_epoch: Epoch,
        up_to_offset: Offset,
        checkpoint: RecoverySnapshot,
    ) -> StorageFuture<'_, usize> {
        let mut clone = self.clone();
        Box::pin(async move {
            PartitionStorage::compact_below(&mut clone, expected_epoch, up_to_offset, checkpoint)
        })
    }
}

/// Errors returned when opening or recovering a [`FilePartitionStorage`] directory.
#[derive(Debug)]
pub enum WalOpenError {
    /// Filesystem I/O error.
    Io(std::io::Error),
    /// Durable `epoch.meta` file failed integrity verification.
    CorruptEpochFile(String),
    /// An intact committed record exceeds the configured `max_record_bytes`.
    ///
    /// Opening refuses rather than truncating durable records as a torn tail; reopen with a
    /// bound at least `payload_bytes`.
    RecordExceedsLimit {
        /// Offset of the oversized committed record.
        offset: Offset,
        /// Payload length of that record.
        payload_bytes: usize,
        /// Configured payload ceiling.
        max_record_bytes: usize,
    },
}

impl std::fmt::Display for WalOpenError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Io(err) => write!(f, "WAL I/O error: {err}"),
            Self::CorruptEpochFile(msg) => write!(f, "corrupt epoch metadata: {msg}"),
            Self::RecordExceedsLimit {
                offset,
                payload_bytes,
                max_record_bytes,
            } => write!(
                f,
                "committed WAL record at offset {offset} has {payload_bytes} payload bytes, \
                 above max_record_bytes {max_record_bytes}; reopen with a larger bound"
            ),
        }
    }
}

impl std::error::Error for WalOpenError {}

impl From<std::io::Error> for WalOpenError {
    fn from(value: std::io::Error) -> Self {
        Self::Io(value)
    }
}

#[derive(Debug)]
struct FileWalInner {
    dir: PathBuf,
    partition: PartitionId,
    epoch: Epoch,
    retention_floor: Offset,
    tail_offset: Offset,
    /// Durable workspace CAS version immediately before `retention_floor`.
    floor_workspace_version: WorkspaceVersion,
    /// Live durable workspace CAS version after replaying all retained records.
    workspace_version: WorkspaceVersion,
    dedup_window_capacity: usize,
    max_dedup_sessions: usize,
    /// Latest durable compaction checkpoint covering records `< retention_floor`, if any.
    durable_checkpoint: Option<RecoverySnapshot>,
    compacted_session_floor: Option<SessionId>,
    active_lease: Option<LeaseToken>,
    highest_lease_generation: LeaseGeneration,
    lease_high_water_tick: Tick,
    max_record_bytes: usize,
    recovered_truncated_bytes: u64,
    wal_len: u64,
    wal_poisoned: bool,
    records: VecDeque<DurableLogRecord>,
}

/// Crash-safe, SHA-256 framed local WAL implementing `(S1)-(S5)` across restarts.
///
/// Durable `(epoch, retention_floor, floor_workspace_version, compacted_session_floor)` metadata
/// is persisted atomically in `epoch.meta` (temp + `sync_all` + rename + directory sync),
/// pre-compaction [`RecoverySnapshot`] checkpoints are persisted atomically in `checkpoint.meta`
/// before any segment reclamation, and committed records (including any durable
/// `WorkspaceCasTransition`) are appended to `partition.wal` with `sync_data` before commit
/// returns. Partial trailing frames from mid-write crashes are truncated cleanly on [`Self::open`].
#[derive(Clone, Debug)]
pub struct FilePartitionStorage {
    inner: Arc<RwLock<FileWalInner>>,
}

impl FilePartitionStorage {
    /// Opens or initializes a durable WAL partition inside `dir`.
    pub fn open(dir: impl AsRef<Path>, max_record_bytes: usize) -> Result<Self, WalOpenError> {
        let dir = dir.as_ref().to_path_buf();
        fs::create_dir_all(&dir)?;

        let epoch_path = dir.join(EPOCH_FILE_NAME);
        let (epoch, persisted_floor, floor_workspace_version, mut compacted_session_floor) =
            if epoch_path.exists() {
                read_durable_meta(&epoch_path)?
            } else {
                write_durable_meta(&dir, Epoch(0), Offset(0), WorkspaceVersion(0), None)?;
                (Epoch(0), Offset(0), WorkspaceVersion(0), None)
            };

        let checkpoint_path = dir.join(CHECKPOINT_FILE_NAME);
        let durable_checkpoint = if checkpoint_path.exists() {
            Some(read_durable_checkpoint(&checkpoint_path)?)
        } else {
            None
        };

        let wal_path = dir.join(WAL_FILE_NAME);
        let (
            records,
            retention_floor,
            tail_offset,
            workspace_version,
            recovered_truncated_bytes,
            dropped_session,
            wal_len,
        ) = if wal_path.exists() {
            recover_wal(
                &dir,
                &wal_path,
                max_record_bytes,
                epoch,
                persisted_floor,
                floor_workspace_version,
            )?
        } else {
            let f = OpenOptions::new()
                .create(true)
                .write(true)
                .truncate(false)
                .open(&wal_path)?;
            f.sync_all()?;
            sync_dir(&dir)?;
            (
                VecDeque::new(),
                persisted_floor,
                persisted_floor,
                floor_workspace_version,
                0,
                None,
                0,
            )
        };

        if let Some(dropped) = dropped_session {
            compacted_session_floor = Some(match compacted_session_floor {
                Some(prev) if prev.0 > dropped.0 => prev,
                _ => dropped,
            });
        }
        if retention_floor.0 > persisted_floor.0 || dropped_session.is_some() {
            write_durable_meta(
                &dir,
                epoch,
                retention_floor,
                floor_workspace_version,
                compacted_session_floor,
            )?;
        }

        Ok(Self {
            inner: Arc::new(RwLock::new(FileWalInner {
                dir,
                partition: PartitionId(0),
                epoch,
                retention_floor,
                tail_offset,
                floor_workspace_version,
                workspace_version,
                dedup_window_capacity: DEFAULT_DEDUP_WINDOW_CAPACITY,
                max_dedup_sessions: DEFAULT_MAX_DEDUP_SESSIONS,
                durable_checkpoint,
                compacted_session_floor,
                active_lease: None,
                highest_lease_generation: LeaseGeneration(0),
                lease_high_water_tick: Tick(0),
                max_record_bytes,
                recovered_truncated_bytes,
                wal_len,
                wal_poisoned: false,
                records,
            })),
        })
    }

    /// Configures the dedup limits used for exact-replay compaction checkpoint validation.
    pub fn with_dedup_limits(
        self,
        dedup_window_capacity: usize,
        max_dedup_sessions: usize,
    ) -> Self {
        {
            let mut guard = self.inner.write().expect("wal lock");
            guard.dedup_window_capacity = dedup_window_capacity.max(1);
            guard.max_dedup_sessions = max_dedup_sessions.max(1);
        }
        self
    }

    /// Highest session identifier retired by compaction below `retention_floor`, if any.
    pub fn compacted_session_floor(&self) -> Option<SessionId> {
        self.inner.read().expect("wal lock").compacted_session_floor
    }

    /// Number of torn trailing bytes truncated during the last crash recovery.
    pub fn recovered_truncated_bytes(&self) -> u64 {
        self.inner
            .read()
            .expect("wal lock")
            .recovered_truncated_bytes
    }

    /// Filesystem directory holding `epoch.meta` and `partition.wal`.
    pub fn dir(&self) -> PathBuf {
        self.inner.read().expect("wal lock").dir.clone()
    }
}

impl PartitionStorage for FilePartitionStorage {
    fn partition(&self) -> PartitionId {
        self.inner.read().expect("wal lock").partition
    }

    fn durable_epoch(&self) -> Epoch {
        self.inner.read().expect("wal lock").epoch
    }

    fn tail_offset(&self) -> Offset {
        self.inner.read().expect("wal lock").tail_offset
    }

    fn retention_floor(&self) -> Offset {
        self.inner.read().expect("wal lock").retention_floor
    }

    fn workspace_version(&self) -> WorkspaceVersion {
        self.inner.read().expect("wal lock").workspace_version
    }

    fn durable_checkpoint(&self) -> Option<RecoverySnapshot> {
        self.inner
            .read()
            .expect("wal lock")
            .durable_checkpoint
            .clone()
    }

    fn active_lease(&self) -> Option<LeaseToken> {
        self.inner.read().expect("wal lock").active_lease
    }

    fn lease_high_water_tick(&self) -> Tick {
        self.inner.read().expect("wal lock").lease_high_water_tick
    }

    fn install_lease(
        &mut self,
        expected_epoch: Epoch,
        lease: LeaseToken,
        now_tick: Tick,
    ) -> Result<(), StorageError> {
        let mut guard = self.inner.write().expect("wal lock");
        let inner = &mut *guard;
        apply_install_lease(
            inner.epoch,
            &mut inner.active_lease,
            &mut inner.highest_lease_generation,
            &mut inner.lease_high_water_tick,
            expected_epoch,
            lease,
            now_tick,
        )
    }

    fn revoke_lease(
        &mut self,
        expected_epoch: Epoch,
        lease: LeaseToken,
    ) -> Result<(), StorageError> {
        let mut guard = self.inner.write().expect("wal lock");
        let inner = &mut *guard;
        apply_revoke_lease(
            inner.epoch,
            &mut inner.active_lease,
            &mut inner.highest_lease_generation,
            expected_epoch,
            lease,
        )
    }

    fn fence_epoch(&mut self, new_epoch: Epoch) -> Result<Epoch, StorageError> {
        let mut guard = self.inner.write().expect("wal lock");
        if new_epoch.0 <= guard.epoch.0 {
            return Err(StorageError::StaleEpoch {
                presented: new_epoch,
                durable: guard.epoch,
            });
        }
        write_durable_meta(
            &guard.dir,
            new_epoch,
            guard.retention_floor,
            guard.floor_workspace_version,
            guard.compacted_session_floor,
        )
        .map_err(|_| StorageError::IoFailure)?;
        guard.epoch = new_epoch;
        guard.active_lease = None;
        guard.highest_lease_generation = LeaseGeneration(0);
        Ok(guard.epoch)
    }

    fn append(
        &mut self,
        expected_epoch: Epoch,
        required_lease: Option<LeaseToken>,
        commit_tick: Tick,
        record: DurableLogRecord,
    ) -> Result<Offset, StorageError> {
        let mut guard = self.inner.write().expect("wal lock");
        if expected_epoch != guard.epoch {
            return Err(StorageError::StaleEpoch {
                presented: expected_epoch,
                durable: guard.epoch,
            });
        }
        if record.epoch != expected_epoch {
            return Err(StorageError::StaleEpoch {
                presented: record.epoch,
                durable: guard.epoch,
            });
        }
        if record.partition != guard.partition {
            return Err(StorageError::PartitionMismatch {
                expected: guard.partition,
                observed: record.partition,
            });
        }
        let epoch = guard.epoch;
        let active_lease = guard.active_lease;
        check_append_lease(
            epoch,
            active_lease,
            &mut guard.lease_high_water_tick,
            required_lease,
            commit_tick,
            &record,
        )?;
        let max_allowed = guard.max_record_bytes.min(u32::MAX as usize);
        if record.payload.len() > max_allowed {
            return Err(StorageError::PayloadTooLarge {
                len: record.payload.len(),
                max_bytes: max_allowed,
            });
        }
        if record.offset != guard.tail_offset {
            return Err(StorageError::OffsetMismatch {
                requested: record.offset,
                expected: guard.tail_offset,
            });
        }
        let next_ws = check_workspace_cas(guard.workspace_version, record.workspace_cas)?;
        let assigned = guard.tail_offset;
        let next_tail = assigned
            .checked_next()
            .ok_or(StorageError::OffsetOverflow)?;

        if guard.wal_poisoned {
            return Err(StorageError::IoFailure);
        }
        let frame = encode_wal_frame(&record)?;
        let pre_len = guard.wal_len;
        let next_wal_len = pre_len
            .checked_add(frame.len() as u64)
            .ok_or(StorageError::IoFailure)?;
        let wal_path = guard.dir.join(WAL_FILE_NAME);
        let mut file = OpenOptions::new()
            .create(true)
            .write(true)
            .truncate(false)
            .open(&wal_path)
            .map_err(|_| StorageError::IoFailure)?;
        let actual_len = file.metadata().map_err(|_| StorageError::IoFailure)?.len();
        if actual_len != pre_len {
            guard.wal_poisoned = true;
            return Err(StorageError::IoFailure);
        }
        file.seek(SeekFrom::Start(pre_len))
            .map_err(|_| StorageError::IoFailure)?;
        if file
            .write_all(&frame)
            .and_then(|()| file.sync_data())
            .is_err()
        {
            if file
                .set_len(pre_len)
                .and_then(|()| file.sync_all())
                .is_err()
            {
                guard.wal_poisoned = true;
            }
            return Err(StorageError::IoFailure);
        }

        guard.wal_len = next_wal_len;
        guard.records.push_back(record);
        guard.tail_offset = next_tail;
        guard.workspace_version = next_ws;
        Ok(assigned)
    }

    fn read_range(
        &self,
        from_offset: Offset,
        max_records: usize,
    ) -> Result<Vec<DurableLogRecord>, StorageError> {
        let guard = self.inner.read().expect("wal lock");
        if from_offset.0 < guard.retention_floor.0 {
            return Err(StorageError::Compacted {
                requested: from_offset,
                floor: guard.retention_floor,
            });
        }
        if from_offset.0 >= guard.tail_offset.0 || max_records == 0 {
            return Ok(Vec::new());
        }
        let start_idx = (from_offset.0 - guard.retention_floor.0) as usize;
        Ok(guard
            .records
            .iter()
            .skip(start_idx)
            .take(max_records)
            .cloned()
            .collect())
    }

    fn compact_below(
        &mut self,
        expected_epoch: Epoch,
        up_to_offset: Offset,
        checkpoint: RecoverySnapshot,
    ) -> Result<usize, StorageError> {
        let mut guard = self.inner.write().expect("wal lock");
        let inner = &mut *guard;
        if expected_epoch != inner.epoch {
            return Err(StorageError::StaleEpoch {
                presented: expected_epoch,
                durable: inner.epoch,
            });
        }
        let retained_records: Vec<DurableLogRecord> = inner.records.iter().cloned().collect();
        checkpoint.validate_for_compaction(
            inner.partition,
            expected_epoch,
            up_to_offset,
            inner.retention_floor,
            inner.tail_offset,
            inner.workspace_version,
            inner.dedup_window_capacity,
            inner.max_dedup_sessions,
            inner.durable_checkpoint.as_ref(),
            &retained_records,
        )?;
        let capped = up_to_offset.0.min(inner.tail_offset.0);
        if capped <= inner.retention_floor.0 {
            write_durable_checkpoint(&inner.dir, &checkpoint)
                .map_err(|_| StorageError::IoFailure)?;
            inner.durable_checkpoint = Some(checkpoint);
            return Ok(0);
        }
        let drop_count = (capped - inner.retention_floor.0) as usize;
        let new_floor = Offset(capped);
        let mut next_session_floor = inner.compacted_session_floor;
        let mut next_floor_ws = inner.floor_workspace_version;
        for rec in inner.records.iter().take(drop_count) {
            next_session_floor = Some(match next_session_floor {
                Some(prev) if prev.0 > rec.session.0 => prev,
                _ => rec.session,
            });
            if let Some(cas) = rec.workspace_cas {
                next_floor_ws = cas.next;
            }
        }

        // Crash-safe commit order for both partial and full compaction:
        // 1. Atomically persist `checkpoint.meta` (dedup windows, retired session floor, CAS).
        // 2. Atomically persist `(epoch, new_floor, next_floor_ws, next_session_floor)` in `epoch.meta`.
        // 3. Atomically replace `partition.wal` with surviving records `[new_floor..)`.
        let mut surviving_frames = Vec::new();
        for rec in inner.records.iter().skip(drop_count) {
            surviving_frames.extend_from_slice(&encode_wal_frame(rec)?);
        }
        write_durable_checkpoint(&inner.dir, &checkpoint).map_err(|_| StorageError::IoFailure)?;
        write_durable_meta(
            &inner.dir,
            inner.epoch,
            new_floor,
            next_floor_ws,
            next_session_floor,
        )
        .map_err(|_| StorageError::IoFailure)?;
        rewrite_wal_atomic(&inner.dir, &surviving_frames)?;

        for _ in 0..drop_count {
            inner.records.pop_front();
        }
        inner.wal_len = surviving_frames.len() as u64;
        inner.wal_poisoned = false;
        inner.retention_floor = new_floor;
        inner.floor_workspace_version = next_floor_ws;
        inner.durable_checkpoint = Some(checkpoint);
        inner.compacted_session_floor = next_session_floor;
        Ok(drop_count)
    }
}

impl AsyncPartitionStorage for FilePartitionStorage {
    fn durable_epoch(&self) -> StorageFuture<'_, Epoch> {
        let epoch = PartitionStorage::durable_epoch(self);
        Box::pin(async move { Ok(epoch) })
    }

    fn retention_floor(&self) -> StorageFuture<'_, Offset> {
        let floor = PartitionStorage::retention_floor(self);
        Box::pin(async move { Ok(floor) })
    }

    fn tail_offset(&self) -> StorageFuture<'_, Offset> {
        let tail = PartitionStorage::tail_offset(self);
        Box::pin(async move { Ok(tail) })
    }

    fn workspace_version(&self) -> StorageFuture<'_, WorkspaceVersion> {
        let ws = PartitionStorage::workspace_version(self);
        Box::pin(async move { Ok(ws) })
    }

    fn durable_checkpoint(&self) -> StorageFuture<'_, Option<RecoverySnapshot>> {
        let ckpt = PartitionStorage::durable_checkpoint(self);
        Box::pin(async move { Ok(ckpt) })
    }

    fn compacted_session_floor(&self) -> StorageFuture<'_, Option<SessionId>> {
        let floor = FilePartitionStorage::compacted_session_floor(self);
        Box::pin(async move { Ok(floor) })
    }

    fn active_lease(&self) -> StorageFuture<'_, Option<LeaseToken>> {
        let lease = PartitionStorage::active_lease(self);
        Box::pin(async move { Ok(lease) })
    }

    fn install_lease(
        &self,
        expected_epoch: Epoch,
        lease: LeaseToken,
        now_tick: Tick,
    ) -> StorageFuture<'_, ()> {
        let mut clone = self.clone();
        Box::pin(async move {
            PartitionStorage::install_lease(&mut clone, expected_epoch, lease, now_tick)
        })
    }

    fn revoke_lease(&self, expected_epoch: Epoch, lease: LeaseToken) -> StorageFuture<'_, ()> {
        let mut clone = self.clone();
        Box::pin(async move { PartitionStorage::revoke_lease(&mut clone, expected_epoch, lease) })
    }

    fn fence_epoch(&self, new_epoch: Epoch) -> StorageFuture<'_, Epoch> {
        let mut clone = self.clone();
        Box::pin(async move {
            tokio::task::spawn_blocking(move || {
                PartitionStorage::fence_epoch(&mut clone, new_epoch)
            })
            .await
            .map_err(|_| StorageError::IoFailure)?
        })
    }

    fn append(
        &self,
        expected_epoch: Epoch,
        required_lease: Option<LeaseToken>,
        commit_tick: Tick,
        record: DurableLogRecord,
    ) -> StorageFuture<'_, Offset> {
        let mut clone = self.clone();
        Box::pin(async move {
            tokio::task::spawn_blocking(move || {
                PartitionStorage::append(
                    &mut clone,
                    expected_epoch,
                    required_lease,
                    commit_tick,
                    record,
                )
            })
            .await
            .map_err(|_| StorageError::IoFailure)?
        })
    }

    fn read_range(
        &self,
        from_offset: Offset,
        max_records: usize,
    ) -> StorageFuture<'_, Vec<DurableLogRecord>> {
        let result = PartitionStorage::read_range(self, from_offset, max_records);
        Box::pin(async move { result })
    }

    fn compact_below(
        &self,
        expected_epoch: Epoch,
        up_to_offset: Offset,
        checkpoint: RecoverySnapshot,
    ) -> StorageFuture<'_, usize> {
        let mut clone = self.clone();
        Box::pin(async move {
            tokio::task::spawn_blocking(move || {
                PartitionStorage::compact_below(
                    &mut clone,
                    expected_epoch,
                    up_to_offset,
                    checkpoint,
                )
            })
            .await
            .map_err(|_| StorageError::IoFailure)?
        })
    }
}

fn apply_install_lease(
    durable_epoch: Epoch,
    active_lease: &mut Option<LeaseToken>,
    highest_lease_generation: &mut LeaseGeneration,
    lease_high_water_tick: &mut Tick,
    expected_epoch: Epoch,
    lease: LeaseToken,
    now_tick: Tick,
) -> Result<(), StorageError> {
    if expected_epoch != durable_epoch || lease.epoch != expected_epoch {
        return Err(StorageError::StaleEpoch {
            presented: expected_epoch,
            durable: durable_epoch,
        });
    }
    if now_tick.get() < lease_high_water_tick.get() {
        return Err(StorageError::TickRegression {
            observed: now_tick,
            high_water: *lease_high_water_tick,
        });
    }
    *lease_high_water_tick = now_tick;
    if lease.expires_at.get() <= now_tick.get()
        || lease.generation.get() <= highest_lease_generation.get()
    {
        return Err(StorageError::LeaseRejected);
    }
    if let Some(existing) = *active_lease
        && existing.is_valid_at(durable_epoch, now_tick)
        && existing.holder != lease.holder
    {
        return Err(StorageError::LeaseRejected);
    }
    *highest_lease_generation = lease.generation;
    *active_lease = Some(lease);
    Ok(())
}

fn apply_revoke_lease(
    durable_epoch: Epoch,
    active_lease: &mut Option<LeaseToken>,
    highest_lease_generation: &mut LeaseGeneration,
    expected_epoch: Epoch,
    lease: LeaseToken,
) -> Result<(), StorageError> {
    if expected_epoch != durable_epoch || lease.epoch != expected_epoch {
        return Err(StorageError::StaleEpoch {
            presented: expected_epoch,
            durable: durable_epoch,
        });
    }
    if lease.generation.get() > highest_lease_generation.get() {
        *highest_lease_generation = lease.generation;
    }
    if *active_lease == Some(lease) {
        *active_lease = None;
    }
    Ok(())
}

fn check_append_lease(
    durable_epoch: Epoch,
    active_lease: Option<LeaseToken>,
    lease_high_water_tick: &mut Tick,
    required_lease: Option<LeaseToken>,
    commit_tick: Tick,
    record: &DurableLogRecord,
) -> Result<(), StorageError> {
    let needs_lease = record.kind.requires_lease() || record.workspace_cas.is_some();
    match required_lease {
        Some(presented) => {
            let (next_hw, outcome) = step_lease_verify(
                active_lease,
                *lease_high_water_tick,
                durable_epoch,
                record.session,
                presented,
                commit_tick,
            );
            *lease_high_water_tick = next_hw;
            match outcome {
                Ok(()) => Ok(()),
                Err(LeaseVerifyRefusal::TickRegression {
                    observed,
                    high_water,
                }) => Err(StorageError::TickRegression {
                    observed,
                    high_water,
                }),
                Err(LeaseVerifyRefusal::InvalidLease) => Err(StorageError::LeaseRejected),
            }
        }
        None if needs_lease => Err(StorageError::LeaseRejected),
        None => Ok(()),
    }
}

fn check_workspace_cas(
    current: WorkspaceVersion,
    cas: Option<WorkspaceCasTransition>,
) -> Result<WorkspaceVersion, StorageError> {
    let Some(cas) = cas else {
        return Ok(current);
    };
    let Some(expected_next) = current.checked_next() else {
        return Err(StorageError::OffsetOverflow);
    };
    if cas.expected != current || cas.next != expected_next {
        return Err(StorageError::WorkspaceVersionConflict {
            expected: cas.expected,
            actual: current,
        });
    }
    Ok(cas.next)
}

fn encode_record_kind(kind: RecordKind) -> u8 {
    match kind {
        RecordKind::ModelRequest => 1,
        RecordKind::ModelResponse => 2,
        RecordKind::ExecutionReceipt => 3,
        RecordKind::EpisodeRecord => 4,
        RecordKind::PolicyUpdate => 5,
        RecordKind::AutopilotEvent => 6,
    }
}

fn decode_record_kind(tag: u8) -> Option<RecordKind> {
    match tag {
        1 => Some(RecordKind::ModelRequest),
        2 => Some(RecordKind::ModelResponse),
        3 => Some(RecordKind::ExecutionReceipt),
        4 => Some(RecordKind::EpisodeRecord),
        5 => Some(RecordKind::PolicyUpdate),
        6 => Some(RecordKind::AutopilotEvent),
        _ => None,
    }
}

fn encode_wal_frame(record: &DurableLogRecord) -> Result<Vec<u8>, StorageError> {
    let payload_len =
        u32::try_from(record.payload.len()).map_err(|_| StorageError::PayloadTooLarge {
            len: record.payload.len(),
            max_bytes: u32::MAX as usize,
        })?;
    let mut buf = Vec::with_capacity(WAL_HEADER_BYTES + record.payload.len() + SHA256_BYTES);
    buf.extend_from_slice(WAL_MAGIC);
    buf.extend_from_slice(&record.partition.get().to_le_bytes());
    buf.extend_from_slice(&record.offset.get().to_le_bytes());
    buf.extend_from_slice(&record.epoch.get().to_le_bytes());
    buf.extend_from_slice(&record.session.get().to_le_bytes());
    buf.extend_from_slice(&record.request_id.get().to_le_bytes());
    buf.push(encode_record_kind(record.kind));
    match record.workspace_cas {
        Some(cas) => {
            buf.push(1);
            buf.extend_from_slice(&cas.expected.get().to_le_bytes());
            buf.extend_from_slice(&cas.next.get().to_le_bytes());
        }
        None => {
            buf.push(0);
            buf.extend_from_slice(&0u64.to_le_bytes());
            buf.extend_from_slice(&0u64.to_le_bytes());
        }
    }
    buf.extend_from_slice(&payload_len.to_le_bytes());
    buf.extend_from_slice(&record.payload);
    let digest = Sha256::digest(&buf);
    buf.extend_from_slice(&digest);
    Ok(buf)
}

fn sync_dir(dir: &Path) -> std::io::Result<()> {
    let dir_file = File::open(dir)?;
    dir_file.sync_all()
}

fn rewrite_wal_atomic(dir: &Path, raw_frames: &[u8]) -> Result<(), StorageError> {
    let tmp_path = dir.join("partition.wal.compact.tmp");
    let wal_path = dir.join(WAL_FILE_NAME);
    let res = (|| -> std::io::Result<()> {
        let mut tmp = File::create(&tmp_path)?;
        tmp.write_all(raw_frames)?;
        tmp.sync_all()?;
        fs::rename(&tmp_path, &wal_path)?;
        sync_dir(dir)?;
        Ok(())
    })();
    if res.is_err() {
        let _ = fs::remove_file(&tmp_path);
        return Err(StorageError::IoFailure);
    }
    Ok(())
}

fn write_durable_meta(
    dir: &Path,
    epoch: Epoch,
    floor: Offset,
    floor_workspace_version: WorkspaceVersion,
    compacted_session_floor: Option<SessionId>,
) -> Result<(), WalOpenError> {
    let tmp_path = dir.join("epoch.meta.tmp");
    let final_path = dir.join(EPOCH_FILE_NAME);
    let mut body = [0u8; META_BODY_BYTES];
    body[0..8].copy_from_slice(&epoch.get().to_le_bytes());
    body[8..16].copy_from_slice(&floor.get().to_le_bytes());
    body[16..24].copy_from_slice(&floor_workspace_version.get().to_le_bytes());
    match compacted_session_floor {
        Some(sess) => {
            body[24] = 1;
            body[25..33].copy_from_slice(&sess.get().to_le_bytes());
        }
        None => {
            body[24] = 0;
        }
    }
    let digest = Sha256::digest(body);
    let write_res = (|| -> std::io::Result<()> {
        let mut tmp = File::create(&tmp_path)?;
        tmp.write_all(&body)?;
        tmp.write_all(&digest)?;
        tmp.sync_all()?;
        fs::rename(&tmp_path, &final_path)?;
        sync_dir(dir)?;
        Ok(())
    })();
    if let Err(err) = write_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(WalOpenError::Io(err));
    }
    Ok(())
}

fn read_bounded_file(path: &Path, max_bytes: usize) -> std::io::Result<(Vec<u8>, bool)> {
    let file = File::open(path)?;
    let cap = (max_bytes as u64).saturating_add(1);
    let mut bytes = Vec::new();
    file.take(cap).read_to_end(&mut bytes)?;
    let exceeded = bytes.len() > max_bytes;
    Ok((bytes, exceeded))
}

fn read_u32_le(slice: &[u8]) -> u32 {
    u32::from_le_bytes(slice.try_into().expect("4-byte u32 slice"))
}

fn read_u64_le(slice: &[u8]) -> u64 {
    u64::from_le_bytes(slice.try_into().expect("8-byte u64 slice"))
}

fn read_durable_meta(
    path: &Path,
) -> Result<(Epoch, Offset, WorkspaceVersion, Option<SessionId>), WalOpenError> {
    let expected_len = META_BODY_BYTES + SHA256_BYTES;
    let (bytes, exceeded) = read_bounded_file(path, expected_len)?;
    if exceeded || bytes.len() != expected_len {
        return Err(WalOpenError::CorruptEpochFile(format!(
            "unexpected metadata length {}",
            bytes.len()
        )));
    }
    let expected = Sha256::digest(&bytes[..META_BODY_BYTES]);
    if expected.as_slice() != &bytes[META_BODY_BYTES..] {
        return Err(WalOpenError::CorruptEpochFile("SHA-256 mismatch".into()));
    }
    let epoch = Epoch(u64::from_le_bytes(
        bytes[0..8].try_into().expect("8-byte epoch"),
    ));
    let floor = Offset(u64::from_le_bytes(
        bytes[8..16].try_into().expect("8-byte floor"),
    ));
    let floor_workspace_version = WorkspaceVersion(u64::from_le_bytes(
        bytes[16..24].try_into().expect("8-byte workspace version"),
    ));
    let compacted_session_floor = match bytes[24] {
        0 => None,
        1 => Some(SessionId(u64::from_le_bytes(
            bytes[25..33].try_into().expect("8-byte session floor"),
        ))),
        tag => {
            return Err(WalOpenError::CorruptEpochFile(format!(
                "invalid session floor tag {tag}"
            )));
        }
    };
    Ok((
        epoch,
        floor,
        floor_workspace_version,
        compacted_session_floor,
    ))
}

fn write_durable_checkpoint(dir: &Path, snapshot: &RecoverySnapshot) -> Result<(), WalOpenError> {
    let mut body = Vec::with_capacity(64 + snapshot.dedup_sessions.len() * 32);
    body.extend_from_slice(CHECKPOINT_MAGIC);
    body.extend_from_slice(&snapshot.partition.get().to_le_bytes());
    body.extend_from_slice(&snapshot.epoch.get().to_le_bytes());
    body.extend_from_slice(&snapshot.retention_floor.get().to_le_bytes());
    body.extend_from_slice(&snapshot.committed_offset.get().to_le_bytes());
    body.extend_from_slice(&snapshot.workspace_version.get().to_le_bytes());
    match snapshot.retired_session_floor {
        Some(sess) => {
            body.push(1);
            body.extend_from_slice(&sess.get().to_le_bytes());
        }
        None => {
            body.push(0);
            body.extend_from_slice(&0u64.to_le_bytes());
        }
    }
    let session_count = u32::try_from(snapshot.dedup_sessions.len())
        .map_err(|_| WalOpenError::CorruptEpochFile("too many dedup sessions".into()))?;
    body.extend_from_slice(&session_count.to_le_bytes());
    for (&session, window) in &snapshot.dedup_sessions {
        body.extend_from_slice(&session.get().to_le_bytes());
        let cap = u32::try_from(window.capacity())
            .map_err(|_| WalOpenError::CorruptEpochFile("dedup capacity overflow".into()))?;
        body.extend_from_slice(&cap.to_le_bytes());
        match window.max_evicted() {
            Some(ev) => {
                body.push(1);
                body.extend_from_slice(&ev.get().to_le_bytes());
            }
            None => {
                body.push(0);
                body.extend_from_slice(&0u64.to_le_bytes());
            }
        }
        let entry_count = u32::try_from(window.entries().len())
            .map_err(|_| WalOpenError::CorruptEpochFile("dedup entry count overflow".into()))?;
        body.extend_from_slice(&entry_count.to_le_bytes());
        for (&req_id, &off) in window.entries() {
            body.extend_from_slice(&req_id.get().to_le_bytes());
            body.extend_from_slice(&off.get().to_le_bytes());
        }
    }
    if body.len() > MAX_CHECKPOINT_BYTES {
        return Err(WalOpenError::CorruptEpochFile(
            "checkpoint exceeds maximum size".into(),
        ));
    }
    let digest = Sha256::digest(&body);
    let tmp_path = dir.join("checkpoint.meta.tmp");
    let final_path = dir.join(CHECKPOINT_FILE_NAME);
    let write_res = (|| -> std::io::Result<()> {
        let mut tmp = File::create(&tmp_path)?;
        tmp.write_all(&body)?;
        tmp.write_all(&digest)?;
        tmp.sync_all()?;
        fs::rename(&tmp_path, &final_path)?;
        sync_dir(dir)?;
        Ok(())
    })();
    if let Err(err) = write_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(WalOpenError::Io(err));
    }
    Ok(())
}

fn read_durable_checkpoint(path: &Path) -> Result<RecoverySnapshot, WalOpenError> {
    let max_len = MAX_CHECKPOINT_BYTES + SHA256_BYTES;
    let (bytes, exceeded) = read_bounded_file(path, max_len)?;
    if exceeded || bytes.len() < 8 + 4 + 8 * 4 + 1 + 8 + 4 + SHA256_BYTES {
        return Err(WalOpenError::CorruptEpochFile(format!(
            "unexpected checkpoint length {}",
            bytes.len()
        )));
    }
    let body_len = bytes.len() - SHA256_BYTES;
    let body = &bytes[..body_len];
    if Sha256::digest(body).as_slice() != &bytes[body_len..] {
        return Err(WalOpenError::CorruptEpochFile(
            "checkpoint SHA-256 mismatch".into(),
        ));
    }
    let mut pos = 0usize;
    let take = |pos: &mut usize, n: usize| -> Result<&[u8], WalOpenError> {
        let end = pos
            .checked_add(n)
            .ok_or_else(|| WalOpenError::CorruptEpochFile("checkpoint offset overflow".into()))?;
        if end > body.len() {
            return Err(WalOpenError::CorruptEpochFile(
                "truncated checkpoint body".into(),
            ));
        }
        let slice = &body[*pos..end];
        *pos = end;
        Ok(slice)
    };
    if take(&mut pos, 8)? != CHECKPOINT_MAGIC {
        return Err(WalOpenError::CorruptEpochFile(
            "invalid checkpoint magic".into(),
        ));
    }
    let partition = PartitionId(read_u32_le(take(&mut pos, 4)?));
    let epoch = Epoch(read_u64_le(take(&mut pos, 8)?));
    let retention_floor = Offset(read_u64_le(take(&mut pos, 8)?));
    let committed_offset = Offset(read_u64_le(take(&mut pos, 8)?));
    let workspace_version = WorkspaceVersion(read_u64_le(take(&mut pos, 8)?));
    let retired_flag = take(&mut pos, 1)?[0];
    let retired_raw = read_u64_le(take(&mut pos, 8)?);
    let retired_session_floor = match retired_flag {
        0 if retired_raw == 0 => None,
        1 => Some(SessionId(retired_raw)),
        _ => {
            return Err(WalOpenError::CorruptEpochFile(
                "invalid checkpoint retired session floor".into(),
            ));
        }
    };
    let session_count = read_u32_le(take(&mut pos, 4)?) as usize;
    let mut dedup_sessions = BTreeMap::new();
    for _ in 0..session_count {
        let session = SessionId(read_u64_le(take(&mut pos, 8)?));
        let capacity = read_u32_le(take(&mut pos, 4)?) as usize;
        let ev_flag = take(&mut pos, 1)?[0];
        let ev_raw = read_u64_le(take(&mut pos, 8)?);
        let max_evicted = match ev_flag {
            0 if ev_raw == 0 => None,
            1 => Some(RequestId(ev_raw)),
            _ => {
                return Err(WalOpenError::CorruptEpochFile(
                    "invalid checkpoint dedup floor".into(),
                ));
            }
        };
        let entry_count = read_u32_le(take(&mut pos, 4)?) as usize;
        let mut entries = BTreeMap::new();
        for _ in 0..entry_count {
            let req = RequestId(read_u64_le(take(&mut pos, 8)?));
            let off = Offset(read_u64_le(take(&mut pos, 8)?));
            if entries.insert(req, off).is_some() {
                return Err(WalOpenError::CorruptEpochFile(format!(
                    "duplicate request {req} in checkpoint session {session}"
                )));
            }
        }
        let window = DedupWindow::from_parts(capacity, max_evicted, entries)
            .map_err(|e| WalOpenError::CorruptEpochFile(e.to_string()))?;
        if dedup_sessions.insert(session, window).is_some() {
            return Err(WalOpenError::CorruptEpochFile(format!(
                "duplicate session {session} in checkpoint"
            )));
        }
    }
    if pos != body.len() {
        return Err(WalOpenError::CorruptEpochFile(
            "trailing bytes in checkpoint body".into(),
        ));
    }
    Ok(RecoverySnapshot {
        partition,
        epoch,
        retention_floor,
        committed_offset,
        workspace_version,
        dedup_sessions,
        retired_session_floor,
    })
}

#[allow(clippy::type_complexity)]
fn recover_wal(
    dir: &Path,
    wal_path: &Path,
    max_record_bytes: usize,
    durable_epoch: Epoch,
    persisted_floor: Offset,
    floor_workspace_version: WorkspaceVersion,
) -> Result<
    (
        VecDeque<DurableLogRecord>,
        Offset,
        Offset,
        WorkspaceVersion,
        u64,
        Option<SessionId>,
        u64,
    ),
    WalOpenError,
> {
    let mut file = OpenOptions::new().read(true).write(true).open(wal_path)?;
    let total_len = file.metadata()?.len();
    let mut bytes = Vec::with_capacity(total_len.min(64 * 1024 * 1024) as usize);
    file.read_to_end(&mut bytes)?;

    let mut records = VecDeque::new();
    let mut file_expected_offset: Option<u64> = None;
    let mut skipped_below_floor = false;
    let mut dropped_session_floor: Option<SessionId> = None;
    let mut running_ws = floor_workspace_version;
    let mut cursor = 0usize;

    while cursor < bytes.len() {
        let Some(min_frame_end) = cursor
            .checked_add(WAL_HEADER_BYTES)
            .and_then(|n| n.checked_add(SHA256_BYTES))
        else {
            break;
        };
        if min_frame_end > bytes.len() {
            break;
        }
        let header = &bytes[cursor..cursor + WAL_HEADER_BYTES];
        if &header[0..8] != WAL_MAGIC {
            break;
        }
        let partition = PartitionId(read_u32_le(&header[8..12]));
        if partition != PartitionId(0) {
            break;
        }
        let offset = Offset(read_u64_le(&header[12..20]));
        let epoch = Epoch(read_u64_le(&header[20..28]));
        let session = SessionId(read_u64_le(&header[28..36]));
        let request_id = RequestId(read_u64_le(&header[36..44]));
        let Some(kind) = decode_record_kind(header[44]) else {
            break;
        };
        let ws_expected_raw = read_u64_le(&header[46..54]);
        let ws_next_raw = read_u64_le(&header[54..62]);
        let workspace_cas = match header[45] {
            0 if ws_expected_raw == 0 && ws_next_raw == 0 => None,
            1 => Some(WorkspaceCasTransition {
                expected: WorkspaceVersion(ws_expected_raw),
                next: WorkspaceVersion(ws_next_raw),
            }),
            _ => break,
        };
        let payload_len = read_u32_le(&header[62..66]) as usize;
        let Some(body_end) = cursor
            .checked_add(WAL_HEADER_BYTES)
            .and_then(|n| n.checked_add(payload_len))
        else {
            break;
        };
        let Some(frame_end) = body_end.checked_add(SHA256_BYTES) else {
            break;
        };
        if frame_end > bytes.len() {
            break;
        }
        let body = &bytes[cursor..body_end];
        let trailer = &bytes[body_end..frame_end];
        if Sha256::digest(body).as_slice() != trailer {
            break;
        }
        if epoch.0 > durable_epoch.0 {
            break;
        }
        let Some(next_exp) = offset.0.checked_add(1) else {
            break;
        };
        match file_expected_offset {
            None => {
                file_expected_offset = Some(next_exp);
            }
            Some(exp) if offset.0 == exp => {
                file_expected_offset = Some(next_exp);
            }
            Some(_) => break,
        }
        if offset.0 < persisted_floor.0 {
            skipped_below_floor = true;
            dropped_session_floor = Some(match dropped_session_floor {
                Some(prev) if prev.0 > session.0 => prev,
                _ => session,
            });
        } else {
            if records.is_empty() && offset != persisted_floor {
                return Err(WalOpenError::CorruptEpochFile(format!(
                    "WAL offset hole: persisted floor is {persisted_floor}, first retained frame is {offset}"
                )));
            }
            let Ok(next_ws) = check_workspace_cas(running_ws, workspace_cas) else {
                break;
            };
            // Only now is the frame known to be a retained committed record: refuse to open
            // rather than truncate it as a torn tail when it exceeds the configured bound.
            if payload_len > max_record_bytes {
                return Err(WalOpenError::RecordExceedsLimit {
                    offset,
                    payload_bytes: payload_len,
                    max_record_bytes,
                });
            }
            running_ws = next_ws;
            let payload = bytes[cursor + WAL_HEADER_BYTES..body_end].to_vec();
            records.push_back(DurableLogRecord {
                partition,
                offset,
                epoch,
                session,
                request_id,
                kind,
                workspace_cas,
                payload,
            });
        }
        cursor = frame_end;
    }

    let truncated = (bytes.len() - cursor) as u64;
    if truncated > 0 {
        file.set_len(cursor as u64)?;
        file.seek(SeekFrom::End(0))?;
        file.sync_all()?;
    }

    if skipped_below_floor
        && records.is_empty()
        && file_expected_offset.unwrap_or(0) < persisted_floor.0
    {
        return Err(WalOpenError::CorruptEpochFile(format!(
            "WAL prefix hole before persisted floor {persisted_floor}: recovered through offset {}",
            file_expected_offset.unwrap_or(0)
        )));
    }

    let wal_len = if skipped_below_floor {
        let mut surviving = Vec::new();
        for rec in &records {
            let encoded = encode_wal_frame(rec).map_err(|_| {
                WalOpenError::Io(std::io::Error::other(
                    "failed to re-encode surviving WAL frame during recovery",
                ))
            })?;
            surviving.extend_from_slice(&encoded);
        }
        rewrite_wal_atomic(dir, &surviving).map_err(|_| {
            WalOpenError::Io(std::io::Error::other(
                "failed to clean up compacted WAL prefix during recovery",
            ))
        })?;
        surviving.len() as u64
    } else {
        cursor as u64
    };

    let (retention_floor, tail_offset) = if let Some(first) = records.front() {
        let last_next = records
            .back()
            .and_then(|r| r.offset.checked_next())
            .unwrap_or(persisted_floor);
        (first.offset, last_next)
    } else {
        let tail = Offset(file_expected_offset.unwrap_or(0).max(persisted_floor.0));
        (persisted_floor, tail)
    };

    Ok((
        records,
        retention_floor,
        tail_offset,
        running_ws,
        truncated,
        dropped_session_floor,
        wal_len,
    ))
}
