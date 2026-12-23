//! Crash-safe SHA-256 framed on-disk write-ahead log (`FilePartitionStorage`).

use std::collections::VecDeque;
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
#[cfg(test)]
use std::sync::OnceLock;
use std::sync::{Arc, Mutex, RwLock};

use loup::{
    DurableLogRecord, Epoch, LeaseGeneration, LeaseToken, Offset, PartitionId, PartitionStorage,
    RecoverySnapshot, SessionId, StorageError, Tick, WorkspaceVersion,
};

use super::codec::{
    CHECKPOINT_FILE_NAME, DurableLeaseState, DurableMeta, EPOCH_FILE_NAME, LEASE_META_FILE_NAME,
    POLICY_HISTORY_FILE_NAME, WAL_FILE_NAME, encode_wal_frame,
    list_existing_durable_partition_artifacts, load_disk_wal_state,
    load_durable_lease_state_checked, read_durable_checkpoint, read_durable_lease_state_file,
    read_durable_meta, recover_wal, rewrite_wal_atomic, scan_wal_bytes, sync_dir,
    write_durable_checkpoint, write_durable_lease_state, write_durable_meta,
};
use super::dir_lock::acquire_wal_dir_lock;
use super::lease_logic::{
    apply_install_lease, apply_revoke_lease, check_append_lease, check_workspace_cas,
};
use super::{
    AsyncPartitionStorage, DEFAULT_DEDUP_WINDOW_CAPACITY, DEFAULT_MAX_DEDUP_SESSIONS,
    StorageFuture, WalOpenError,
};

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
    /// True once `lease.meta` has been observed or written for this directory so unexpected
    /// same-epoch metadata removal fails closed instead of resetting generation state to 0.
    lease_meta_established: bool,
    max_record_bytes: usize,
    recovered_truncated_bytes: u64,
    wal_len: u64,
    wal_poisoned: bool,
    records: VecDeque<DurableLogRecord>,
}

/// Read-only inspection result returned by [`FilePartitionStorage::inspect_readonly`].
#[derive(Clone, Debug)]
pub(crate) struct WalInspectionSnapshot {
    pub(crate) partition: PartitionId,
    pub(crate) durable_epoch: Epoch,
    pub(crate) retention_floor: Offset,
    pub(crate) tail_offset: Offset,
    pub(crate) records: Vec<DurableLogRecord>,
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
    /// Serializes lease state transitions (`install_lease`, `revoke_lease`, `fence_epoch`
    /// publication) with lease-guarded `append` operations from validation through durable
    /// publication. Lock order is strictly `_dir_lock -> lease_op_lock -> inner`.
    lease_op_lock: Arc<Mutex<()>>,
}

impl FilePartitionStorage {
    /// Opens or initializes a durable WAL partition inside `dir`.
    pub fn open(dir: impl AsRef<Path>, max_record_bytes: usize) -> Result<Self, WalOpenError> {
        let dir = dir.as_ref().to_path_buf();
        fs::create_dir_all(&dir)?;
        let _dir_lock = acquire_wal_dir_lock(&dir)
            .map_err(|_| std::io::Error::other("failed to acquire WAL directory lock"))?;

        let epoch_path = dir.join(EPOCH_FILE_NAME);
        let meta = match fs::metadata(&epoch_path) {
            Ok(_) => read_durable_meta(&epoch_path)?,
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
                let existing = list_existing_durable_partition_artifacts(&dir)?;
                let interrupted_pristine_bootstrap = existing.len() == 1
                    && existing[0] == LEASE_META_FILE_NAME
                    && read_durable_lease_state_file(&dir.join(LEASE_META_FILE_NAME))
                        .is_ok_and(|s| s == DurableLeaseState::empty_for_epoch(Epoch(0), Tick(0)));
                if !existing.is_empty() && !interrupted_pristine_bootstrap {
                    return Err(WalOpenError::CorruptEpochFile(format!(
                        "missing {EPOCH_FILE_NAME} in partition directory with existing durable state ({})",
                        existing.join(", ")
                    )));
                }
                // Crash-recoverable 4-step fresh bootstrap:
                // 1. Persist pristine epoch-0 `lease.meta` (unless already present from step 1).
                // 2. Persist v2 `epoch.meta` (`lease_meta_required=true`, `wal_initialized=false`).
                // 3. Create synced empty `partition.wal` (below).
                // 4. Finalize `epoch.meta` (`wal_initialized=true`) so missing WAL later fails closed.
                if !interrupted_pristine_bootstrap {
                    write_durable_lease_state(
                        &dir,
                        &DurableLeaseState::empty_for_epoch(Epoch(0), Tick(0)),
                    )
                    .map_err(|_| {
                        WalOpenError::Io(std::io::Error::other(
                            "failed to initialize durable lease.meta",
                        ))
                    })?;
                }
                write_durable_meta(
                    &dir,
                    Epoch(0),
                    Offset(0),
                    WorkspaceVersion(0),
                    None,
                    true,
                    false,
                )?;
                DurableMeta {
                    epoch: Epoch(0),
                    floor: Offset(0),
                    floor_workspace_version: WorkspaceVersion(0),
                    compacted_session_floor: None,
                    lease_meta_required: true,
                    wal_initialized: false,
                }
            }
            Err(err) => return Err(err.into()),
        };
        let epoch = meta.epoch;
        let persisted_floor = meta.floor;
        let floor_workspace_version = meta.floor_workspace_version;
        let mut compacted_session_floor = meta.compacted_session_floor;

        let checkpoint_path = dir.join(CHECKPOINT_FILE_NAME);
        let durable_checkpoint = match fs::metadata(&checkpoint_path) {
            Ok(_) => Some(read_durable_checkpoint(&checkpoint_path)?),
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => None,
            Err(err) => return Err(err.into()),
        };

        let (lease_state, lease_file_present) =
            load_durable_lease_state_checked(&dir, epoch, meta.lease_meta_required)?;
        let lease_meta_established = lease_file_present || meta.lease_meta_required;
        let min_required_tail = durable_checkpoint
            .as_ref()
            .map_or(Offset(0), |c| c.committed_offset);
        let is_pristine_uninitialized_bootstrap = !meta.wal_initialized
            && epoch == Epoch(0)
            && persisted_floor == Offset(0)
            && floor_workspace_version == WorkspaceVersion(0)
            && compacted_session_floor.is_none()
            && durable_checkpoint.is_none()
            && lease_state == DurableLeaseState::empty_for_epoch(Epoch(0), Tick(0))
            && !dir.join(POLICY_HISTORY_FILE_NAME).exists();

        let wal_path = dir.join(WAL_FILE_NAME);
        let (
            records,
            retention_floor,
            tail_offset,
            workspace_version,
            recovered_truncated_bytes,
            dropped_session,
            wal_len,
        ) = match fs::metadata(&wal_path) {
            Ok(_) => recover_wal(
                &dir,
                &wal_path,
                max_record_bytes,
                epoch,
                persisted_floor,
                floor_workspace_version,
                min_required_tail,
            )?,
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
                if !is_pristine_uninitialized_bootstrap {
                    return Err(WalOpenError::CorruptEpochFile(format!(
                        "missing {WAL_FILE_NAME} in established partition directory (epoch={epoch}, floor={persisted_floor}, required_tail={min_required_tail})"
                    )));
                }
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
            }
            Err(err) => return Err(err.into()),
        };

        if let Some(dropped) = dropped_session {
            compacted_session_floor = Some(match compacted_session_floor {
                Some(prev) if prev.0 > dropped.0 => prev,
                _ => dropped,
            });
        }
        if !meta.wal_initialized
            || retention_floor.0 > persisted_floor.0
            || dropped_session.is_some()
        {
            write_durable_meta(
                &dir,
                epoch,
                retention_floor,
                floor_workspace_version,
                compacted_session_floor,
                lease_meta_established,
                true,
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
                active_lease: lease_state.active_lease,
                highest_lease_generation: lease_state.highest_lease_generation,
                lease_high_water_tick: lease_state.lease_high_water_tick,
                lease_meta_established,
                max_record_bytes,
                recovered_truncated_bytes,
                wal_len,
                wal_poisoned: false,
                records,
            })),
            lease_op_lock: Arc::new(Mutex::new(())),
        })
    }

    /// Inspects and verifies an existing WAL directory strictly read-only without creating
    /// `wal.lock`, modifying `epoch.meta`, truncating torn tails, or rewriting `partition.wal`.
    ///
    /// Suitable for offline replay and forensics against pre-upgrade or read-only WAL snapshots.
    pub(crate) fn inspect_readonly(
        dir: impl AsRef<Path>,
        max_record_bytes: usize,
    ) -> Result<WalInspectionSnapshot, WalOpenError> {
        let dir = dir.as_ref();
        let epoch_path = dir.join(EPOCH_FILE_NAME);
        let meta = read_durable_meta(&epoch_path)?;
        let epoch = meta.epoch;
        let persisted_floor = meta.floor;
        let floor_workspace_version = meta.floor_workspace_version;

        let checkpoint_path = dir.join(CHECKPOINT_FILE_NAME);
        let durable_checkpoint = match fs::metadata(&checkpoint_path) {
            Ok(_) => Some(read_durable_checkpoint(&checkpoint_path)?),
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => None,
            Err(err) => return Err(err.into()),
        };

        let wal_path = dir.join(WAL_FILE_NAME);
        let mut file = File::open(&wal_path)?;
        let total_len = file.metadata()?.len();
        let mut bytes = Vec::with_capacity(total_len.min(64 * 1024 * 1024) as usize);
        file.read_to_end(&mut bytes)?;

        let scanned = scan_wal_bytes(
            &bytes,
            max_record_bytes,
            epoch,
            persisted_floor,
            floor_workspace_version,
        )?;
        // Fail closed if any bytes remain unverified (e.g. a corrupted frame, invalid magic,
        // checksum mismatch, or torn trailing record) instead of returning a green verification
        // report for only the valid prefix.
        if scanned.cursor != bytes.len() {
            let unverified_bytes = bytes.len() - scanned.cursor;
            return Err(WalOpenError::CorruptEpochFile(format!(
                "WAL read-only verification incomplete: {unverified_bytes} unverified corrupt or torn byte(s) starting at byte offset {}",
                scanned.cursor
            )));
        }
        let (retention_floor, tail_offset) = if let Some(first) = scanned.records.front() {
            let last_next = scanned
                .records
                .back()
                .and_then(|r| r.offset.checked_next())
                .unwrap_or(persisted_floor);
            (first.offset, last_next)
        } else {
            let tail = Offset(
                scanned
                    .file_expected_offset
                    .unwrap_or(0)
                    .max(persisted_floor.0),
            );
            (persisted_floor, tail)
        };
        if let Some(ref ckpt) = durable_checkpoint
            && tail_offset.0 < ckpt.committed_offset.0
        {
            return Err(WalOpenError::CorruptEpochFile(format!(
                "WAL read-only verification failed: reconstructed tail offset {} is behind durable checkpoint committed_offset {} (missing committed trailing frames)",
                tail_offset.0, ckpt.committed_offset.0
            )));
        }

        Ok(WalInspectionSnapshot {
            partition: PartitionId(0),
            durable_epoch: epoch,
            retention_floor,
            tail_offset,
            records: scanned.records.into_iter().collect(),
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

    /// Atomically verifies `expected_epoch` against both the shared in-memory WAL epoch and
    /// on-disk `epoch.meta` under the directory lock so stale independent gateways never admit
    /// fresh billable provider dispatches after another handle fences the WAL.
    pub(crate) fn verify_active_epoch(&self, expected_epoch: Epoch) -> Result<(), StorageError> {
        let dir = self.dir();
        let _dir_lock = acquire_wal_dir_lock(&dir)?;
        {
            let guard = self.inner.read().expect("wal lock");
            if guard.epoch != expected_epoch {
                return Err(StorageError::StaleEpoch {
                    presented: expected_epoch,
                    durable: guard.epoch,
                });
            }
        }
        let epoch_path = dir.join(EPOCH_FILE_NAME);
        let disk_epoch = read_durable_meta(&epoch_path)
            .map_err(|_| StorageError::IoFailure)?
            .epoch;
        if disk_epoch != expected_epoch {
            return Err(StorageError::StaleEpoch {
                presented: expected_epoch,
                durable: disk_epoch,
            });
        }
        Ok(())
    }

    /// Atomically verifies `expected_epoch` against both the shared in-memory WAL epoch and
    /// on-disk `epoch.meta` under a directory-scoped interprocess + cross-open lock, then runs
    /// `op` on the WAL directory while holding ONLY the directory lock (never holding the inner
    /// in-memory WAL lock across filesystem I/O so concurrent log reads and lease checks on Tokio
    /// workers cannot stall during policy-history persistence).
    ///
    /// Strictly serializes durable sidecar mutations (such as `policy.history.jsonl`) against
    /// concurrent `fence_epoch`, `append`, and `compact_below` transitions across both cloned
    /// handles and independent opens of the same WAL directory.
    pub(crate) fn with_fenced_dir<T, E>(
        &self,
        expected_epoch: Epoch,
        op: impl FnOnce(&Path) -> Result<T, E>,
    ) -> Result<Result<T, E>, StorageError> {
        let dir = self.dir();
        let _dir_lock = acquire_wal_dir_lock(&dir)?;
        {
            let guard = self.inner.read().expect("wal lock");
            if guard.epoch != expected_epoch {
                return Err(StorageError::StaleEpoch {
                    presented: expected_epoch,
                    durable: guard.epoch,
                });
            }
        }
        let epoch_path = dir.join(EPOCH_FILE_NAME);
        let disk_epoch = read_durable_meta(&epoch_path)
            .map_err(|_| StorageError::IoFailure)?
            .epoch;
        if disk_epoch != expected_epoch {
            return Err(StorageError::StaleEpoch {
                presented: expected_epoch,
                durable: disk_epoch,
            });
        }
        Ok(op(&dir))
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
        let dir = self.dir();
        if let Ok(meta) = read_durable_meta(&dir.join(EPOCH_FILE_NAME))
            && let Ok((state, _)) =
                load_durable_lease_state_checked(&dir, meta.epoch, meta.lease_meta_required)
        {
            return state.active_lease;
        }
        self.inner.read().expect("wal lock").active_lease
    }

    fn lease_high_water_tick(&self) -> Tick {
        let dir = self.dir();
        let local = self.inner.read().expect("wal lock").lease_high_water_tick;
        if let Ok(meta) = read_durable_meta(&dir.join(EPOCH_FILE_NAME))
            && let Ok((state, _)) =
                load_durable_lease_state_checked(&dir, meta.epoch, meta.lease_meta_required)
        {
            return Tick(local.0.max(state.lease_high_water_tick.0));
        }
        local
    }

    fn install_lease(
        &mut self,
        expected_epoch: Epoch,
        lease: LeaseToken,
        now_tick: Tick,
    ) -> Result<(), StorageError> {
        let dir = self.dir();
        let _dir_lock = acquire_wal_dir_lock(&dir)?;
        let _lease_guard = self.lease_op_lock.lock().expect("wal lease op lock");
        let (local_epoch, local_hw, local_highest_gen, local_has_lease, local_lease_established) = {
            let guard = self.inner.read().expect("wal lock");
            (
                guard.epoch,
                guard.lease_high_water_tick,
                guard.highest_lease_generation,
                guard.active_lease.is_some(),
                guard.lease_meta_established,
            )
        };
        let meta =
            read_durable_meta(&dir.join(EPOCH_FILE_NAME)).map_err(|_| StorageError::IoFailure)?;
        let disk_epoch = meta.epoch;
        if disk_epoch.0 < local_epoch.0 {
            return Err(StorageError::IoFailure);
        }
        if disk_epoch != expected_epoch {
            return Err(StorageError::StaleEpoch {
                presented: expected_epoch,
                durable: disk_epoch,
            });
        }
        let require_present = meta.lease_meta_required
            || (disk_epoch == local_epoch
                && (local_lease_established || local_highest_gen.0 > 0 || local_has_lease));
        let (mut lease_state, _) =
            load_durable_lease_state_checked(&dir, disk_epoch, require_present)
                .map_err(|_| StorageError::IoFailure)?;
        lease_state.lease_high_water_tick =
            Tick(lease_state.lease_high_water_tick.0.max(local_hw.0));
        if disk_epoch == local_epoch {
            lease_state.highest_lease_generation = LeaseGeneration(
                lease_state
                    .highest_lease_generation
                    .0
                    .max(local_highest_gen.0),
            );
        }
        let prev_hw = lease_state.lease_high_water_tick;
        let install_res = apply_install_lease(
            disk_epoch,
            &mut lease_state.active_lease,
            &mut lease_state.highest_lease_generation,
            &mut lease_state.lease_high_water_tick,
            expected_epoch,
            lease,
            now_tick,
        );
        // Persist and publish every advancement of `lease_high_water_tick`, including rejected
        // installations (e.g. expired or low-generation lease), so delayed retries at lower ticks
        // fail with TickRegression on both this handle and reopened handles.
        if install_res.is_ok() || lease_state.lease_high_water_tick != prev_hw {
            write_durable_lease_state(&dir, &lease_state)?;
            if !meta.lease_meta_required {
                write_durable_meta(
                    &dir,
                    meta.epoch,
                    meta.floor,
                    meta.floor_workspace_version,
                    meta.compacted_session_floor,
                    true,
                    true,
                )
                .map_err(|_| StorageError::IoFailure)?;
            }
            let mut guard = self.inner.write().expect("wal lock");
            guard.active_lease = lease_state.active_lease;
            guard.highest_lease_generation = lease_state.highest_lease_generation;
            guard.lease_high_water_tick = lease_state.lease_high_water_tick;
            guard.lease_meta_established = true;
        }
        install_res
    }

    fn revoke_lease(
        &mut self,
        expected_epoch: Epoch,
        lease: LeaseToken,
    ) -> Result<(), StorageError> {
        let dir = self.dir();
        let _dir_lock = acquire_wal_dir_lock(&dir)?;
        let _lease_guard = self.lease_op_lock.lock().expect("wal lease op lock");
        let (local_epoch, local_hw, local_highest_gen, local_has_lease, local_lease_established) = {
            let guard = self.inner.read().expect("wal lock");
            (
                guard.epoch,
                guard.lease_high_water_tick,
                guard.highest_lease_generation,
                guard.active_lease.is_some(),
                guard.lease_meta_established,
            )
        };
        let meta =
            read_durable_meta(&dir.join(EPOCH_FILE_NAME)).map_err(|_| StorageError::IoFailure)?;
        let disk_epoch = meta.epoch;
        if disk_epoch.0 < local_epoch.0 {
            return Err(StorageError::IoFailure);
        }
        if disk_epoch != expected_epoch {
            return Err(StorageError::StaleEpoch {
                presented: expected_epoch,
                durable: disk_epoch,
            });
        }
        let require_present = meta.lease_meta_required
            || (disk_epoch == local_epoch
                && (local_lease_established || local_highest_gen.0 > 0 || local_has_lease));
        let (mut lease_state, _) =
            load_durable_lease_state_checked(&dir, disk_epoch, require_present)
                .map_err(|_| StorageError::IoFailure)?;
        lease_state.lease_high_water_tick =
            Tick(lease_state.lease_high_water_tick.0.max(local_hw.0));
        if disk_epoch == local_epoch {
            lease_state.highest_lease_generation = LeaseGeneration(
                lease_state
                    .highest_lease_generation
                    .0
                    .max(local_highest_gen.0),
            );
        }
        apply_revoke_lease(
            disk_epoch,
            &mut lease_state.active_lease,
            &mut lease_state.highest_lease_generation,
            expected_epoch,
            lease,
        )?;
        write_durable_lease_state(&dir, &lease_state)?;
        if !meta.lease_meta_required {
            write_durable_meta(
                &dir,
                meta.epoch,
                meta.floor,
                meta.floor_workspace_version,
                meta.compacted_session_floor,
                true,
                true,
            )
            .map_err(|_| StorageError::IoFailure)?;
        }
        let mut guard = self.inner.write().expect("wal lock");
        guard.active_lease = lease_state.active_lease;
        guard.highest_lease_generation = lease_state.highest_lease_generation;
        guard.lease_high_water_tick = lease_state.lease_high_water_tick;
        guard.lease_meta_established = true;
        Ok(())
    }

    fn fence_epoch(&mut self, new_epoch: Epoch) -> Result<Epoch, StorageError> {
        let dir = self.dir();
        let _dir_lock = acquire_wal_dir_lock(&dir)?;
        let (current_epoch, current_tail, local_hw, max_record_bytes, local_lease_established) = {
            let guard = self.inner.read().expect("wal lock");
            (
                guard.epoch,
                guard.tail_offset,
                guard.lease_high_water_tick,
                guard.max_record_bytes,
                guard.lease_meta_established,
            )
        };
        let epoch_path = dir.join(EPOCH_FILE_NAME);
        let meta = read_durable_meta(&epoch_path).map_err(|_| StorageError::IoFailure)?;
        let disk_epoch = meta.epoch;
        // Reject regressed durable epoch metadata fail-closed BEFORE calling `load_disk_wal_state`
        // so stale or rolled-back `epoch.meta` can never cause WAL recovery to discard newer
        // committed records.
        if disk_epoch.0 < current_epoch.0 {
            return Err(StorageError::IoFailure);
        }
        let effective_epoch = disk_epoch;
        // Validate strict monotonicity BEFORE staging or mutating any in-memory state so
        // rejected fencing never clears active lease authority, revoked generations, or
        // the monotonic lease tick high-water mark.
        if new_epoch.0 <= effective_epoch.0 {
            return Err(StorageError::StaleEpoch {
                presented: new_epoch,
                durable: effective_epoch,
            });
        }
        let require_lease_present = meta.lease_meta_required
            || (effective_epoch == current_epoch && local_lease_established);
        let (prior_lease, lease_file_present) =
            load_durable_lease_state_checked(&dir, effective_epoch, require_lease_present)
                .map_err(|_| StorageError::IoFailure)?;
        let preserved_hw = Tick(prior_lease.lease_high_water_tick.0.max(local_hw.0));
        // Stage non-mutating WAL validation and repair under `_dir_lock` outside `self.inner`
        // so concurrent `read_range` (`/v1/log`) and lease readers on Tokio workers never stall
        // during a large WAL scan or fsync, and corruption inside already-acknowledged commits
        // fails closed without truncating `partition.wal` or publishing `new_epoch`.
        #[cfg(test)]
        maybe_pause_fence_recovery_for_test(&dir);
        let disk = load_disk_wal_state(&dir, max_record_bytes, current_tail)?;
        // When migrating a legacy v1 partition with no `lease.meta` yet, persist `lease.meta` at
        // `effective_epoch` BEFORE writing v2 `epoch.meta` (`lease_meta_required = true`) so a
        // crash between `epoch.meta` and the final `lease.meta` write always finds a valid
        // prior-epoch `lease.meta` on reopen.
        if !lease_file_present {
            write_durable_lease_state(
                &dir,
                &DurableLeaseState::empty_for_epoch(effective_epoch, preserved_hw),
            )?;
        }
        write_durable_meta(
            &dir,
            new_epoch,
            disk.retention_floor,
            disk.floor_workspace_version,
            disk.compacted_session_floor,
            true,
            true,
        )
        .map_err(|_| StorageError::IoFailure)?;
        let next_lease = DurableLeaseState::empty_for_epoch(new_epoch, preserved_hw);
        write_durable_lease_state(&dir, &next_lease)?;
        let _lease_guard = self.lease_op_lock.lock().expect("wal lease op lock");
        let mut guard = self.inner.write().expect("wal lock");
        guard.retention_floor = disk.retention_floor;
        guard.tail_offset = disk.tail_offset;
        guard.floor_workspace_version = disk.floor_workspace_version;
        guard.workspace_version = disk.workspace_version;
        guard.durable_checkpoint = disk.durable_checkpoint;
        guard.compacted_session_floor = disk.compacted_session_floor;
        guard.recovered_truncated_bytes = disk.recovered_truncated_bytes;
        guard.wal_len = disk.wal_len;
        guard.wal_poisoned = false;
        guard.records = disk.records;
        guard.epoch = new_epoch;
        guard.active_lease = None;
        guard.highest_lease_generation = LeaseGeneration(0);
        guard.lease_high_water_tick = preserved_hw;
        guard.lease_meta_established = true;
        Ok(guard.epoch)
    }

    fn append(
        &mut self,
        expected_epoch: Epoch,
        required_lease: Option<LeaseToken>,
        commit_tick: Tick,
        record: DurableLogRecord,
    ) -> Result<Offset, StorageError> {
        let dir = self.dir();
        let _dir_lock = acquire_wal_dir_lock(&dir)?;
        let _lease_guard = self.lease_op_lock.lock().expect("wal lease op lock");
        let epoch_path = dir.join(EPOCH_FILE_NAME);
        let meta = read_durable_meta(&epoch_path).map_err(|_| StorageError::IoFailure)?;
        let disk_epoch = meta.epoch;
        let disk_floor = meta.floor;
        let disk_floor_ws = meta.floor_workspace_version;
        let disk_session_floor = meta.compacted_session_floor;
        if disk_epoch != expected_epoch {
            return Err(StorageError::StaleEpoch {
                presented: expected_epoch,
                durable: disk_epoch,
            });
        }
        let (local_epoch, local_hw, local_highest_gen, local_has_lease, local_lease_established) = {
            let mut guard = self.inner.write().expect("wal lock");
            if expected_epoch != guard.epoch {
                return Err(StorageError::StaleEpoch {
                    presented: expected_epoch,
                    durable: guard.epoch,
                });
            }
            if disk_floor != guard.retention_floor
                || disk_floor_ws != guard.floor_workspace_version
                || disk_session_floor != guard.compacted_session_floor
            {
                guard.wal_poisoned = true;
                return Err(StorageError::IoFailure);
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
            (
                guard.epoch,
                guard.lease_high_water_tick,
                guard.highest_lease_generation,
                guard.active_lease.is_some(),
                guard.lease_meta_established,
            )
        };
        let needs_lease_check = required_lease.is_some()
            || record.kind.requires_lease()
            || record.workspace_cas.is_some();
        if needs_lease_check {
            let require_present = meta.lease_meta_required
                || (disk_epoch == local_epoch
                    && (local_lease_established || local_highest_gen.0 > 0 || local_has_lease));
            let (mut lease_state, _) =
                load_durable_lease_state_checked(&dir, disk_epoch, require_present)
                    .map_err(|_| StorageError::IoFailure)?;
            let prev_hw = lease_state.lease_high_water_tick;
            lease_state.lease_high_water_tick =
                Tick(lease_state.lease_high_water_tick.0.max(local_hw.0));
            let lease_res = check_append_lease(
                disk_epoch,
                lease_state.active_lease,
                &mut lease_state.lease_high_water_tick,
                required_lease,
                commit_tick,
                &record,
            );
            // Always persist and publish high-water tick advancement (even on rejected lease
            // checks such as expiry or token mismatch) so delayed retries at lower ticks fail
            // with TickRegression on both the active handle and reopened handles.
            if lease_state.lease_high_water_tick != prev_hw {
                write_durable_lease_state(&dir, &lease_state)?;
                if !meta.lease_meta_required {
                    write_durable_meta(
                        &dir,
                        meta.epoch,
                        meta.floor,
                        meta.floor_workspace_version,
                        meta.compacted_session_floor,
                        true,
                        true,
                    )
                    .map_err(|_| StorageError::IoFailure)?;
                }
            }
            {
                let mut guard = self.inner.write().expect("wal lock");
                guard.active_lease = lease_state.active_lease;
                guard.highest_lease_generation = lease_state.highest_lease_generation;
                guard.lease_high_water_tick = lease_state.lease_high_water_tick;
                if lease_state.lease_high_water_tick != prev_hw {
                    guard.lease_meta_established = true;
                }
            }
            lease_res?;
        }
        let (frame, pre_len, next_wal_len, assigned, next_tail, next_ws) = {
            let guard = self.inner.write().expect("wal lock");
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
            (frame, pre_len, next_wal_len, assigned, next_tail, next_ws)
        };

        #[cfg(test)]
        maybe_pause_append_after_lease_check_for_test(&dir);

        let wal_path = dir.join(WAL_FILE_NAME);
        let mut file = OpenOptions::new()
            .write(true)
            .truncate(false)
            .open(&wal_path)
            .map_err(|_| StorageError::IoFailure)?;
        let actual_len = file.metadata().map_err(|_| StorageError::IoFailure)?.len();
        if actual_len != pre_len {
            self.inner.write().expect("wal lock").wal_poisoned = true;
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
                self.inner.write().expect("wal lock").wal_poisoned = true;
            }
            return Err(StorageError::IoFailure);
        }

        let mut guard = self.inner.write().expect("wal lock");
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
        let dir = self.dir();
        let _dir_lock = acquire_wal_dir_lock(&dir)?;
        let epoch_path = dir.join(EPOCH_FILE_NAME);
        let meta = read_durable_meta(&epoch_path).map_err(|_| StorageError::IoFailure)?;
        let disk_epoch = meta.epoch;
        let disk_floor = meta.floor;
        let disk_floor_ws = meta.floor_workspace_version;
        let disk_session_floor = meta.compacted_session_floor;
        let preserve_lease_required =
            meta.lease_meta_required || self.inner.read().expect("wal lock").lease_meta_established;
        if disk_epoch != expected_epoch {
            return Err(StorageError::StaleEpoch {
                presented: expected_epoch,
                durable: disk_epoch,
            });
        }
        // Validate on-disk WAL length and durable checkpoint under the directory lock outside
        // `self.inner` before publishing compaction files so a stale same-epoch handle can never
        // overwrite newer records or checkpoints, and concurrent Tokio readers never block on I/O.
        let wal_path = dir.join(WAL_FILE_NAME);
        let actual_wal_len = fs::metadata(&wal_path)
            .map_err(|_| StorageError::IoFailure)?
            .len();
        let checkpoint_path = dir.join(CHECKPOINT_FILE_NAME);
        let disk_checkpoint = match fs::metadata(&checkpoint_path) {
            Ok(_) => Some(
                read_durable_checkpoint(&checkpoint_path).map_err(|_| StorageError::IoFailure)?,
            ),
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => None,
            Err(_) => return Err(StorageError::IoFailure),
        };

        enum CompactionPlan {
            CheckpointOnly,
            Truncate {
                epoch: Epoch,
                drop_count: usize,
                new_floor: Offset,
                next_floor_ws: WorkspaceVersion,
                next_session_floor: Option<SessionId>,
                surviving_frames: Vec<u8>,
            },
        }

        let plan = {
            let mut guard = self.inner.write().expect("wal lock");
            let inner = &mut *guard;
            if inner.wal_poisoned {
                return Err(StorageError::IoFailure);
            }
            if disk_floor != inner.retention_floor
                || disk_floor_ws != inner.floor_workspace_version
                || disk_session_floor != inner.compacted_session_floor
            {
                inner.wal_poisoned = true;
                return Err(StorageError::IoFailure);
            }
            if expected_epoch != inner.epoch {
                return Err(StorageError::StaleEpoch {
                    presented: expected_epoch,
                    durable: inner.epoch,
                });
            }
            if actual_wal_len != inner.wal_len {
                inner.wal_poisoned = true;
                return Err(StorageError::IoFailure);
            }
            if disk_checkpoint != inner.durable_checkpoint {
                inner.wal_poisoned = true;
                return Err(StorageError::IoFailure);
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
                CompactionPlan::CheckpointOnly
            } else {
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
                let mut surviving_frames = Vec::new();
                for rec in inner.records.iter().skip(drop_count) {
                    surviving_frames.extend_from_slice(&encode_wal_frame(rec)?);
                }
                CompactionPlan::Truncate {
                    epoch: inner.epoch,
                    drop_count,
                    new_floor,
                    next_floor_ws,
                    next_session_floor,
                    surviving_frames,
                }
            }
        };

        match plan {
            CompactionPlan::CheckpointOnly => {
                write_durable_checkpoint(&dir, &checkpoint).map_err(|_| StorageError::IoFailure)?;
                let mut guard = self.inner.write().expect("wal lock");
                guard.durable_checkpoint = Some(checkpoint);
                Ok(0)
            }
            CompactionPlan::Truncate {
                epoch,
                drop_count,
                new_floor,
                next_floor_ws,
                next_session_floor,
                surviving_frames,
            } => {
                // Crash-safe commit order for both partial and full compaction:
                // 1. Atomically persist `checkpoint.meta` (dedup windows, retired session floor, CAS).
                // 2. Atomically persist `(epoch, new_floor, next_floor_ws, next_session_floor)` in `epoch.meta`.
                // 3. Atomically replace `partition.wal` with surviving records `[new_floor..)`.
                write_durable_checkpoint(&dir, &checkpoint).map_err(|_| StorageError::IoFailure)?;
                write_durable_meta(
                    &dir,
                    epoch,
                    new_floor,
                    next_floor_ws,
                    next_session_floor,
                    preserve_lease_required,
                    true,
                )
                .map_err(|_| StorageError::IoFailure)?;
                rewrite_wal_atomic(&dir, &surviving_frames)?;

                let mut guard = self.inner.write().expect("wal lock");
                for _ in 0..drop_count {
                    guard.records.pop_front();
                }
                guard.wal_len = surviving_frames.len() as u64;
                guard.wal_poisoned = false;
                guard.retention_floor = new_floor;
                guard.floor_workspace_version = next_floor_ws;
                guard.durable_checkpoint = Some(checkpoint);
                guard.compacted_session_floor = next_session_floor;
                Ok(drop_count)
            }
        }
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
        let dir = self.dir();
        Box::pin(async move {
            tokio::task::spawn_blocking(move || {
                let meta = read_durable_meta(&dir.join(EPOCH_FILE_NAME))
                    .map_err(|_| StorageError::IoFailure)?;
                let (state, _) =
                    load_durable_lease_state_checked(&dir, meta.epoch, meta.lease_meta_required)
                        .map_err(|_| StorageError::IoFailure)?;
                Ok(state.active_lease)
            })
            .await
            .map_err(|_| StorageError::IoFailure)?
        })
    }

    fn lease_high_water_tick(&self) -> StorageFuture<'_, Tick> {
        let dir = self.dir();
        let local_hw = self.inner.read().expect("wal lock").lease_high_water_tick;
        Box::pin(async move {
            tokio::task::spawn_blocking(move || {
                let meta = read_durable_meta(&dir.join(EPOCH_FILE_NAME))
                    .map_err(|_| StorageError::IoFailure)?;
                let (state, _) =
                    load_durable_lease_state_checked(&dir, meta.epoch, meta.lease_meta_required)
                        .map_err(|_| StorageError::IoFailure)?;
                Ok(Tick(local_hw.0.max(state.lease_high_water_tick.0)))
            })
            .await
            .map_err(|_| StorageError::IoFailure)?
        })
    }

    fn active_lease_and_high_water(&self) -> StorageFuture<'_, (Option<LeaseToken>, Tick)> {
        let dir = self.dir();
        let local_hw = self.inner.read().expect("wal lock").lease_high_water_tick;
        Box::pin(async move {
            tokio::task::spawn_blocking(move || {
                let meta = read_durable_meta(&dir.join(EPOCH_FILE_NAME))
                    .map_err(|_| StorageError::IoFailure)?;
                let (state, _) =
                    load_durable_lease_state_checked(&dir, meta.epoch, meta.lease_meta_required)
                        .map_err(|_| StorageError::IoFailure)?;
                Ok((
                    state.active_lease,
                    Tick(local_hw.0.max(state.lease_high_water_tick.0)),
                ))
            })
            .await
            .map_err(|_| StorageError::IoFailure)?
        })
    }

    fn install_lease(
        &self,
        expected_epoch: Epoch,
        lease: LeaseToken,
        now_tick: Tick,
    ) -> StorageFuture<'_, ()> {
        let mut clone = self.clone();
        Box::pin(async move {
            tokio::task::spawn_blocking(move || {
                PartitionStorage::install_lease(&mut clone, expected_epoch, lease, now_tick)
            })
            .await
            .map_err(|_| StorageError::IoFailure)?
        })
    }

    fn revoke_lease(&self, expected_epoch: Epoch, lease: LeaseToken) -> StorageFuture<'_, ()> {
        let mut clone = self.clone();
        Box::pin(async move {
            tokio::task::spawn_blocking(move || {
                PartitionStorage::revoke_lease(&mut clone, expected_epoch, lease)
            })
            .await
            .map_err(|_| StorageError::IoFailure)?
        })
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

    fn file_wal(&self) -> Option<FilePartitionStorage> {
        Some(self.clone())
    }
}

#[cfg(test)]
pub(super) struct FenceRecoveryPauseHook {
    pub(super) target_dir: PathBuf,
    pub(super) entered_tx: std::sync::mpsc::Sender<()>,
    pub(super) release_rx: std::sync::mpsc::Receiver<()>,
}

#[cfg(test)]
pub(super) fn fence_recovery_pause_hook() -> &'static Mutex<Option<FenceRecoveryPauseHook>> {
    static HOOK: OnceLock<Mutex<Option<FenceRecoveryPauseHook>>> = OnceLock::new();
    HOOK.get_or_init(|| Mutex::new(None))
}

#[cfg(test)]
fn maybe_pause_fence_recovery_for_test(dir: &Path) {
    let maybe_hook = {
        let mut slot = fence_recovery_pause_hook().lock().expect("pause hook lock");
        if slot.as_ref().is_some_and(|h| h.target_dir == dir) {
            slot.take()
        } else {
            None
        }
    };
    if let Some(hook) = maybe_hook {
        let _ = hook.entered_tx.send(());
        let _ = hook.release_rx.recv();
    }
}

#[cfg(test)]
pub(super) fn append_after_lease_pause_hook() -> &'static Mutex<Option<FenceRecoveryPauseHook>> {
    static HOOK: OnceLock<Mutex<Option<FenceRecoveryPauseHook>>> = OnceLock::new();
    HOOK.get_or_init(|| Mutex::new(None))
}

#[cfg(test)]
fn maybe_pause_append_after_lease_check_for_test(dir: &Path) {
    let maybe_hook = {
        let mut slot = append_after_lease_pause_hook()
            .lock()
            .expect("append pause hook lock");
        if slot.as_ref().is_some_and(|h| h.target_dir == dir) {
            slot.take()
        } else {
            None
        }
    };
    if let Some(hook) = maybe_hook {
        let _ = hook.entered_tx.send(());
        let _ = hook.release_rx.recv();
    }
}
