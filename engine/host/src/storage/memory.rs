//! Deterministic in-memory partitioned append-only log satisfying `(S1)-(S5)`.

use std::collections::VecDeque;
use std::sync::{Arc, RwLock};

use loup::{
    DurableLogRecord, Epoch, LeaseGeneration, LeaseToken, Offset, PartitionId, PartitionStorage,
    RecoverySnapshot, SessionId, StorageError, Tick, WorkspaceVersion,
};

use super::lease_logic::{
    apply_install_lease, apply_revoke_lease, check_append_lease, check_workspace_cas,
};
use super::{
    AsyncPartitionStorage, DEFAULT_DEDUP_WINDOW_CAPACITY, DEFAULT_MAX_DEDUP_SESSIONS, StorageFuture,
};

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

    fn lease_high_water_tick(&self) -> StorageFuture<'_, Tick> {
        let hw = PartitionStorage::lease_high_water_tick(self);
        Box::pin(async move { Ok(hw) })
    }

    fn active_lease_and_high_water(&self) -> StorageFuture<'_, (Option<LeaseToken>, Tick)> {
        let guard = self.inner.read().expect("storage lock");
        let res = (guard.active_lease, guard.lease_high_water_tick);
        Box::pin(async move { Ok(res) })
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
