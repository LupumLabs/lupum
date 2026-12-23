//! Storage-agnostic async persistence seam, in-memory partitioned log, and
//! crash-safe SHA-256 framed write-ahead log (`FilePartitionStorage`).
//!
//! Both backends uphold the five storage axioms `(S1)-(S5)`:
//! - `(S1)` total durable prefix without holes;
//! - `(S2)` strictly sequential append monotonicity;
//! - `(S3')` durable monotonic epoch fencing surviving restart;
//! - `(S4)` atomic durable commit (`sync_data` + SHA-256 frame integrity + torn-tail truncation);
//! - `(S5)` immediate read-after-durable-write visibility.
//!
//! Internal submodule layout:
//! - `dir_lock`: reclaimable per-canonical-directory in-process mutex paired with OS file locking;
//! - `lease_logic`: deterministic lease verification and workspace CAS state transitions;
//! - `codec`: SHA-256 framed binary codecs, atomic metadata writers, and crash-recovery scanning;
//! - `memory`: deterministic in-memory [`MemoryPartitionStorage`];
//! - `file_wal`: durable on-disk [`FilePartitionStorage`].

mod codec;
mod dir_lock;
mod file_wal;
mod lease_logic;
mod memory;
#[cfg(test)]
mod tests;

use std::future::Future;
use std::pin::Pin;

use loup::{
    DurableLogRecord, Epoch, LeaseToken, Offset, RecoverySnapshot, SessionId, StorageError, Tick,
    WorkspaceVersion,
};

pub use file_wal::FilePartitionStorage;
pub use memory::MemoryPartitionStorage;

pub(super) const DEFAULT_DEDUP_WINDOW_CAPACITY: usize = 1_024;
pub(super) const DEFAULT_MAX_DEDUP_SESSIONS: usize = 4_096;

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

    /// Durable monotonic lease tick high-water mark persisted by this backend.
    fn lease_high_water_tick(&self) -> StorageFuture<'_, Tick> {
        Box::pin(async { Ok(Tick(0)) })
    }

    /// Reads the durable active lease token and monotonic lease tick high-water mark together so
    /// lease admission validates expiry against durable time across independent handles.
    fn active_lease_and_high_water(&self) -> StorageFuture<'_, (Option<LeaseToken>, Tick)> {
        Box::pin(async move {
            let active = self.active_lease().await?;
            let hw = self.lease_high_water_tick().await?;
            Ok((active, hw))
        })
    }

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

    /// Returns a cloned [`FilePartitionStorage`] handle when this backend is backed by a durable
    /// on-disk WAL directory so type-erased constructors preserve cross-open epoch fencing and
    /// fenced sidecar policy publication.
    fn file_wal(&self) -> Option<FilePartitionStorage> {
        None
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
