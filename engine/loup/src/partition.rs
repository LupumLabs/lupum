//! Deterministic partition state machine: bounded per-session & cross-session
//! idempotency dedup with monotonic eviction floors, two-phase durable epoch fencing
//! with record or snapshot reconciliation, generation-tagged session-bound leases,
//! durable append-bound workspace CAS, command-correlated append completions with
//! indeterminate-timeout recovery, and epoch-fenced two-phase checkpointed compaction.
//!
//! Single-partition sans-I/O state machine designed for deterministic testing and extraction.

use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::fmt;

use crate::credit::{
    CreditError, DeliveryMode, DualLaneCredits, HysteresisWatermarks, Lane, SubscriberState,
};
use crate::extract::{LeaseVerifyRefusal, step_lease_verify};
use crate::ids::{
    CommandId, CoreIncarnation, Epoch, LeaseGeneration, LeaseToken, Offset, PartitionId, RequestId,
    SessionId, SubscriberId, Tick, WorkspaceVersion,
};
use crate::storage::{
    CompactionCompletion, DurableLogRecord, FenceCompletion, LeaseCompletion, RecordKind,
    StorageCommand, StorageCompletion, StorageError, WorkspaceCasTransition,
};

/// Outcome of checking an incoming `(session, request_id)` against bounded dedup state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DedupDecision {
    /// Request is fresh and may proceed to staged append.
    Fresh,
    /// Request already committed at `offset` (safe idempotent replay return).
    Duplicate {
        /// Original committed offset.
        offset: Offset,
    },
    /// Request ID was evicted (`request_id <= max_evicted`) and MUST be rejected rather than
    /// silently re-applied.
    EvictedWindowTooOld {
        /// Highest evicted request ID for this session (all IDs `<= max_evicted` are rejected).
        max_evicted: RequestId,
    },
    /// Session was retired (`session <= max_retired_session`) when the partition's bounded
    /// session table evicted older sessions, and MUST be rejected rather than silently re-admitted.
    SessionRetired {
        /// Highest retired session identifier (all sessions `<= max_retired_session` are rejected).
        max_retired_session: SessionId,
    },
}

/// Per-session bounded min-evicting idempotency tracker with an exact monotonic eviction barrier.
///
/// Invariant:
/// - Every retained entry in `entries` is strictly greater than `max_evicted` (when `Some`).
/// - Every evicted ID is `<= max_evicted`, including `RequestId(u64::MAX)` without overflow.
/// - No ID `<= max_evicted` is ever admitted as [`DedupDecision::Fresh`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DedupWindow {
    capacity: usize,
    max_evicted: Option<RequestId>,
    entries: BTreeMap<RequestId, Offset>,
}

impl DedupWindow {
    /// Creates a bounded dedup window with `capacity >= 1`.
    pub fn new(capacity: usize) -> Result<Self, PartitionError> {
        if capacity == 0 {
            return Err(PartitionError::ZeroDedupCapacity);
        }
        Ok(Self {
            capacity,
            max_evicted: None,
            entries: BTreeMap::new(),
        })
    }

    /// Reconstructs a validated dedup window from durable state during recovery.
    pub fn from_parts(
        capacity: usize,
        max_evicted: Option<RequestId>,
        entries: BTreeMap<RequestId, Offset>,
    ) -> Result<Self, PartitionError> {
        if capacity == 0 {
            return Err(PartitionError::ZeroDedupCapacity);
        }
        if entries.len() > capacity {
            return Err(PartitionError::InvalidRecoverySnapshot);
        }
        if let Some(floor) = max_evicted
            && entries.keys().any(|id| id.0 <= floor.0)
        {
            return Err(PartitionError::InvalidRecoverySnapshot);
        }
        Ok(Self {
            capacity,
            max_evicted,
            entries,
        })
    }

    /// Configured entry capacity (`>= 1`).
    pub const fn capacity(&self) -> usize {
        self.capacity
    }

    /// Highest evicted request ID (all IDs `<= max_evicted` are rejected), if any eviction occurred.
    pub const fn max_evicted(&self) -> Option<RequestId> {
        self.max_evicted
    }

    /// Retained `(RequestId, Offset)` entries.
    pub fn entries(&self) -> &BTreeMap<RequestId, Offset> {
        &self.entries
    }

    /// Number of tracked request IDs currently retained.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` iff no request IDs are currently recorded.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Classifies `request_id` without mutating the window.
    pub fn check(&self, request_id: RequestId) -> DedupDecision {
        if let Some(&offset) = self.entries.get(&request_id) {
            return DedupDecision::Duplicate { offset };
        }
        if let Some(max_evicted) = self.max_evicted
            && request_id.0 <= max_evicted.0
        {
            return DedupDecision::EvictedWindowTooOld { max_evicted };
        }
        DedupDecision::Fresh
    }

    /// Records a committed `(request_id, offset)` pair, evicting the smallest key whenever
    /// capacity is exceeded and advancing `max_evicted` monotonically.
    pub fn record(&mut self, request_id: RequestId, offset: Offset) {
        if self.entries.contains_key(&request_id) {
            return;
        }
        if let Some(max_evicted) = self.max_evicted
            && request_id.0 <= max_evicted.0
        {
            return;
        }
        self.entries.insert(request_id, offset);
        while self.entries.len() > self.capacity {
            if let Some((evicted, _)) = self.entries.pop_first() {
                self.max_evicted = Some(match self.max_evicted {
                    Some(prev) if prev.0 > evicted.0 => prev,
                    _ => evicted,
                });
            }
        }
    }
}

/// Whole-workspace compare-and-swap version guard preventing cross-file write skew.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct WorkspaceCas {
    version: WorkspaceVersion,
}

impl WorkspaceCas {
    /// Initializes workspace CAS at `version`.
    pub const fn new(version: WorkspaceVersion) -> Self {
        Self { version }
    }

    /// Current committed workspace version.
    pub const fn version(self) -> WorkspaceVersion {
        self.version
    }

    /// Atomically verifies `expected == current` and advances to `current + 1`.
    pub fn compare_and_advance(
        &mut self,
        expected: WorkspaceVersion,
    ) -> Result<WorkspaceVersion, PartitionError> {
        if expected != self.version {
            return Err(PartitionError::WorkspaceVersionConflict {
                expected,
                actual: self.version,
            });
        }
        let next = self
            .version
            .checked_next()
            .ok_or(PartitionError::CounterOverflow)?;
        self.version = next;
        Ok(next)
    }
}

/// Monotonic-tick fenced lease tracker with per-grant generation identity and high-water clock.
///
/// The outer asynchronous shell supplies trusted monotonic [`Tick`] samples. Every successful
/// grant mints a strictly increasing [`LeaseGeneration`] that is never reused within the same
/// epoch, and `high_water_tick` records the greatest tick observed across both `acquire` and
/// `verify` (including rejected expired checks) so out-of-order delayed requests carrying earlier
/// tick samples can never bypass an observed expiry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LeaseState {
    active: Option<LeaseToken>,
    next_generation: LeaseGeneration,
    high_water_tick: Tick,
}

impl Default for LeaseState {
    fn default() -> Self {
        Self {
            active: None,
            next_generation: LeaseGeneration(1),
            high_water_tick: Tick(0),
        }
    }
}

impl LeaseState {
    /// Currently active lease token, if any.
    pub const fn active(self) -> Option<LeaseToken> {
        self.active
    }

    /// Greatest monotonic tick observed across all lease acquisitions and verifications.
    pub const fn high_water_tick(self) -> Tick {
        self.high_water_tick
    }

    /// Prepares a new generation-tagged lease grant at trusted monotonic `now_tick` for
    /// `duration_ticks > 0` under `current_epoch` WITHOUT activating it locally yet.
    ///
    /// Rejects regressing tick samples (`now_tick < high_water_tick`) and advances
    /// `high_water_tick` BEFORE rejecting zero duration or active foreign holders.
    /// Call [`Self::confirm_active`] once storage confirms [`StorageCommand::InstallLease`].
    pub fn prepare_acquire(
        &mut self,
        current_epoch: Epoch,
        holder: SessionId,
        now_tick: Tick,
        duration_ticks: u64,
    ) -> Result<LeaseToken, PartitionError> {
        if now_tick.0 < self.high_water_tick.0 {
            return Err(PartitionError::TickRegression {
                observed: now_tick,
                high_water: self.high_water_tick,
            });
        }
        self.high_water_tick = now_tick;
        if duration_ticks == 0 {
            return Err(PartitionError::ZeroLeaseDuration);
        }
        if let Some(existing) = self.active
            && existing.is_valid_at(current_epoch, now_tick)
            && existing.holder != holder
        {
            return Err(PartitionError::LeaseHeldByOther {
                holder: existing.holder,
                expires_at: existing.expires_at,
            });
        }
        let expires_at = Tick(
            now_tick
                .0
                .checked_add(duration_ticks)
                .ok_or(PartitionError::CounterOverflow)?,
        );
        let generation = self.next_generation;
        self.next_generation = generation
            .checked_next()
            .ok_or(PartitionError::CounterOverflow)?;
        Ok(LeaseToken {
            epoch: current_epoch,
            generation,
            holder,
            expires_at,
        })
    }

    /// Installs `token` as the confirmed active lease once storage has durably accepted it.
    pub fn confirm_active(&mut self, token: LeaseToken) {
        self.active = Some(token);
    }

    /// Acquires and immediately activates a lease (for standalone [`LeaseState`] tests).
    pub fn acquire(
        &mut self,
        current_epoch: Epoch,
        holder: SessionId,
        now_tick: Tick,
        duration_ticks: u64,
    ) -> Result<LeaseToken, PartitionError> {
        let token = self.prepare_acquire(current_epoch, holder, now_tick, duration_ticks)?;
        self.confirm_active(token);
        Ok(token)
    }

    /// Verifies that `presented` matches the active lease (including epoch and generation),
    /// belongs to `expected_holder`, and is unfenced at trusted monotonic `now_tick`.
    ///
    /// Advances `high_water_tick` even when rejecting an expired lease, and rejects any
    /// subsequent out-of-order request carrying `now_tick < high_water_tick`.
    pub fn verify(
        &mut self,
        current_epoch: Epoch,
        expected_holder: SessionId,
        presented: LeaseToken,
        now_tick: Tick,
    ) -> Result<(), PartitionError> {
        let (next_high_water, outcome) = step_lease_verify(
            self.active,
            self.high_water_tick,
            current_epoch,
            expected_holder,
            presented,
            now_tick,
        );
        self.high_water_tick = next_high_water;
        match outcome {
            Ok(()) => Ok(()),
            Err(LeaseVerifyRefusal::TickRegression {
                observed,
                high_water,
            }) => Err(PartitionError::TickRegression {
                observed,
                high_water,
            }),
            Err(LeaseVerifyRefusal::InvalidLease) => Err(PartitionError::InvalidLease {
                presented,
                current_epoch,
                now_tick,
            }),
        }
    }

    /// Explicitly revokes `token` iff it is the exact currently active lease (same generation).
    pub fn release(&mut self, token: LeaseToken) -> bool {
        if self.active == Some(token) {
            self.active = None;
            true
        } else {
            false
        }
    }

    /// Revokes any active lease without resetting generation or high-water tick monotonicity.
    pub fn clear(&mut self) {
        self.active = None;
    }

    /// Resets generation numbering only after a strictly greater durable epoch is installed
    /// (preserving `high_water_tick` monotonically across epochs).
    pub fn reset_for_new_epoch(&mut self) {
        self.active = None;
        self.next_generation = LeaseGeneration(1);
    }
}

/// Durable leader-authority lifecycle state for [`PartitionCore`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EpochOwnership {
    /// Core holds active authority at `PartitionCore::epoch()` and may stage appends, leases,
    /// and compactions.
    Active,
    /// A [`StorageCommand::FenceEpoch`] has been emitted and awaits [`FenceCompletion`].
    /// Writes, leases, and compactions are suspended until storage confirms the new epoch and tail.
    FencingPending {
        /// Correlating command identifier.
        command_id: CommandId,
        /// Target epoch being durably installed.
        target_epoch: Epoch,
    },
    /// Core recovered from durable state or observed a higher epoch on storage; all writes,
    /// leases, and compactions are disabled until the caller fences to a strictly greater epoch
    /// and reconciles durable state.
    Fenced {
        /// Highest epoch observed on durable storage.
        observed_epoch: Epoch,
    },
}

/// Configuration parameters for a [`PartitionCore`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PartitionConfig {
    /// Partition identifier.
    pub partition: PartitionId,
    /// Maximum payload bytes accepted per record.
    pub max_record_bytes: usize,
    /// Per-session idempotency dedup window capacity (`>= 1`).
    pub dedup_window_capacity: usize,
    /// Hard upper bound on distinct sessions tracked in memory (`>= 1`).
    pub max_dedup_sessions: usize,
    /// Hysteresis band governing `LivePush <-> ColdReplay`.
    pub watermarks: HysteresisWatermarks,
    /// Default dual-lane credits assigned to new subscribers.
    pub default_credits: DualLaneCredits,
    /// Hard upper bound on concurrent registered stream subscribers.
    pub max_subscribers: usize,
}

/// Partition-bound durable recovery state required to reconstruct a [`PartitionCore`] after
/// restart or to reconcile a fence across a compacted retention gap.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecoverySnapshot {
    /// Partition identifier that this snapshot belongs to.
    pub partition: PartitionId,
    /// Durable fencing epoch read from storage.
    pub epoch: Epoch,
    /// Lowest retained offset still readable on storage.
    pub retention_floor: Offset,
    /// Durable committed tail offset (`>= retention_floor`).
    pub committed_offset: Offset,
    /// Durable whole-workspace CAS version recovered alongside the partition.
    pub workspace_version: WorkspaceVersion,
    /// Recovered per-session idempotency windows.
    pub dedup_sessions: BTreeMap<SessionId, DedupWindow>,
    /// Monotonic retired-session eviction floor, if any sessions were retired prior to restart.
    pub retired_session_floor: Option<SessionId>,
}

impl RecoverySnapshot {
    /// Reconstructs a validated [`RecoverySnapshot`] by replaying contiguous committed records
    /// from `[0, records.len())` belonging to `partition`, deriving `workspace_version` directly
    /// from each record's durable [`WorkspaceCasTransition`].
    pub fn from_uncompacted_log(
        partition: PartitionId,
        epoch: Epoch,
        records: &[DurableLogRecord],
        dedup_window_capacity: usize,
        max_dedup_sessions: usize,
    ) -> Result<Self, PartitionError> {
        if dedup_window_capacity == 0 {
            return Err(PartitionError::ZeroDedupCapacity);
        }
        if max_dedup_sessions == 0 {
            return Err(PartitionError::ZeroDedupSessionCapacity);
        }
        let mut dedup_sessions: BTreeMap<SessionId, DedupWindow> = BTreeMap::new();
        let mut retired_session_floor: Option<SessionId> = None;
        let mut workspace_version = WorkspaceVersion(0);
        for (idx, rec) in records.iter().enumerate() {
            if rec.partition != partition {
                return Err(PartitionError::PartitionMismatch {
                    expected: partition,
                    observed: rec.partition,
                });
            }
            if rec.offset.0 != idx as u64 || rec.epoch.0 > epoch.0 {
                return Err(PartitionError::InvalidRecoverySnapshot);
            }
            if let Some(cas) = rec.workspace_cas {
                let expected_next = workspace_version
                    .checked_next()
                    .ok_or(PartitionError::CounterOverflow)?;
                if cas.expected != workspace_version || cas.next != expected_next {
                    return Err(PartitionError::InvalidRecoverySnapshot);
                }
                workspace_version = cas.next;
            }
            record_dedup_bounded(
                &mut dedup_sessions,
                &mut retired_session_floor,
                dedup_window_capacity,
                max_dedup_sessions,
                rec.session,
                rec.request_id,
                rec.offset,
            )?;
        }
        Ok(Self {
            partition,
            epoch,
            retention_floor: Offset(0),
            committed_offset: Offset(records.len() as u64),
            workspace_version,
            dedup_sessions,
            retired_session_floor,
        })
    }

    /// Checks `(session, request_id)` against this snapshot's bounded dedup and retirement state.
    pub fn check_dedup(&self, session: SessionId, request_id: RequestId) -> DedupDecision {
        if let Some(max_retired_session) = self.retired_session_floor
            && session.0 <= max_retired_session.0
        {
            return DedupDecision::SessionRetired {
                max_retired_session,
            };
        }
        match self.dedup_sessions.get(&session) {
            Some(window) => window.check(request_id),
            None => DedupDecision::Fresh,
        }
    }

    /// Validates that this checkpoint is safe for storage to persist prior to reclaiming
    /// records strictly below `up_to_offset` by replaying exact dedup and workspace-CAS state
    /// from `previous_checkpoint` (or the empty log at `Offset(0)`) using configured
    /// `(dedup_window_capacity, max_dedup_sessions)` and requiring an exact match before
    /// reclaiming records.
    ///
    /// Rejects fabricated retirement/eviction floors, omitted covered records, extra phantom
    /// dedup entries, wrong window capacities, and unexplained CAS jumps in either the covered
    /// prefix or the uncheckpointed suffix `[self.committed_offset, storage_tail)`.
    #[allow(clippy::too_many_arguments)]
    pub fn validate_for_compaction(
        &self,
        expected_partition: PartitionId,
        expected_epoch: Epoch,
        up_to_offset: Offset,
        storage_retention_floor: Offset,
        storage_tail: Offset,
        storage_workspace_version: WorkspaceVersion,
        dedup_window_capacity: usize,
        max_dedup_sessions: usize,
        previous_checkpoint: Option<&RecoverySnapshot>,
        retained_records: &[DurableLogRecord],
    ) -> Result<(), StorageError> {
        if dedup_window_capacity == 0
            || max_dedup_sessions == 0
            || self.partition != expected_partition
            || self.epoch != expected_epoch
            || self.retention_floor.0 > storage_retention_floor.0
            || up_to_offset.0 < storage_retention_floor.0
            || up_to_offset.0 > self.committed_offset.0
            || self.committed_offset.0 > storage_tail.0
            || self.workspace_version.0 > storage_workspace_version.0
        {
            return Err(StorageError::InvalidCheckpoint);
        }
        let expected_retained_len = storage_tail.0 - storage_retention_floor.0;
        if retained_records.len() as u64 != expected_retained_len {
            return Err(StorageError::InvalidCheckpoint);
        }
        let mut expected_off = storage_retention_floor;
        for rec in retained_records {
            if rec.partition != expected_partition
                || rec.offset != expected_off
                || rec.epoch.0 > expected_epoch.0
            {
                return Err(StorageError::InvalidCheckpoint);
            }
            expected_off = expected_off
                .checked_next()
                .ok_or(StorageError::OffsetOverflow)?;
        }

        let covered_end_idx = (self.committed_offset.0 - storage_retention_floor.0) as usize;
        let (base_idx, mut expected_ws, mut expected_dedup, mut expected_retired) =
            match previous_checkpoint {
                Some(prev) => {
                    if prev.partition != expected_partition
                        || prev.epoch.0 > expected_epoch.0
                        || prev.committed_offset.0 < storage_retention_floor.0
                        || prev.committed_offset.0 > self.committed_offset.0
                        || prev.dedup_sessions.len() > max_dedup_sessions
                        || prev
                            .dedup_sessions
                            .values()
                            .any(|w| w.capacity() != dedup_window_capacity)
                    {
                        return Err(StorageError::InvalidCheckpoint);
                    }
                    (
                        (prev.committed_offset.0 - storage_retention_floor.0) as usize,
                        prev.workspace_version,
                        prev.dedup_sessions.clone(),
                        prev.retired_session_floor,
                    )
                }
                None => {
                    if storage_retention_floor != Offset(0) {
                        return Err(StorageError::InvalidCheckpoint);
                    }
                    (0usize, WorkspaceVersion(0), BTreeMap::new(), None)
                }
            };

        // Replay exact workspace CAS and bounded dedup state from trusted base through
        // `self.committed_offset`, then require exact equality against `self`.
        for rec in &retained_records[base_idx..covered_end_idx] {
            if let Some(cas) = rec.workspace_cas {
                let next_ws = expected_ws
                    .checked_next()
                    .ok_or(StorageError::OffsetOverflow)?;
                if cas.expected != expected_ws || cas.next != next_ws {
                    return Err(StorageError::InvalidCheckpoint);
                }
                expected_ws = cas.next;
            }
            record_dedup_bounded(
                &mut expected_dedup,
                &mut expected_retired,
                dedup_window_capacity,
                max_dedup_sessions,
                rec.session,
                rec.request_id,
                rec.offset,
            )
            .map_err(|_| StorageError::InvalidCheckpoint)?;
        }
        if self.workspace_version != expected_ws
            || self.retired_session_floor != expected_retired
            || self.dedup_sessions != expected_dedup
        {
            return Err(StorageError::InvalidCheckpoint);
        }

        // Verify CAS replay across uncheckpointed suffix `[self.committed_offset, storage_tail)`
        // reaches `storage_workspace_version` exactly.
        let mut replayed_suffix_ws = self.workspace_version;
        for rec in &retained_records[covered_end_idx..] {
            if let Some(cas) = rec.workspace_cas {
                let next_ws = replayed_suffix_ws
                    .checked_next()
                    .ok_or(StorageError::OffsetOverflow)?;
                if cas.expected != replayed_suffix_ws || cas.next != next_ws {
                    return Err(StorageError::InvalidCheckpoint);
                }
                replayed_suffix_ws = cas.next;
            }
        }
        if replayed_suffix_ws != storage_workspace_version {
            return Err(StorageError::InvalidCheckpoint);
        }
        Ok(())
    }

    /// Advances a durable compaction checkpoint using storage's authoritative
    /// `(durable_epoch, durable_retention_floor)` and contiguous committed records in
    /// `[self.committed_offset, self.committed_offset + tail_records.len())`.
    ///
    /// Requires `self.retention_floor <= durable_retention_floor <= self.committed_offset` so
    /// the checkpoint covers every record reclaimed below `durable_retention_floor` while
    /// preserving the exact authoritative floor across mid-compaction crashes or partial
    /// compactions.
    pub fn replay_tail(
        &self,
        durable_epoch: Epoch,
        durable_retention_floor: Offset,
        tail_records: &[DurableLogRecord],
        dedup_window_capacity: usize,
        max_dedup_sessions: usize,
    ) -> Result<Self, PartitionError> {
        if dedup_window_capacity == 0 {
            return Err(PartitionError::ZeroDedupCapacity);
        }
        if max_dedup_sessions == 0 {
            return Err(PartitionError::ZeroDedupSessionCapacity);
        }
        if self.epoch.0 > durable_epoch.0
            || self.retention_floor.0 > self.committed_offset.0
            || durable_retention_floor.0 < self.retention_floor.0
            || durable_retention_floor.0 > self.committed_offset.0
            || self.dedup_sessions.len() > max_dedup_sessions
            || (self.committed_offset.0 > 0
                && self.dedup_sessions.is_empty()
                && self.retired_session_floor.is_none())
        {
            return Err(PartitionError::InvalidRecoverySnapshot);
        }
        for (&session, window) in &self.dedup_sessions {
            if window.capacity() != dedup_window_capacity
                || (window.entries().is_empty() && window.max_evicted().is_none())
            {
                return Err(PartitionError::InvalidRecoverySnapshot);
            }
            if let Some(floor) = self.retired_session_floor
                && session.0 <= floor.0
            {
                return Err(PartitionError::InvalidRecoverySnapshot);
            }
            if window
                .entries()
                .values()
                .any(|off| off.0 >= self.committed_offset.0)
            {
                return Err(PartitionError::InvalidRecoverySnapshot);
            }
        }
        let mut dedup_sessions = self.dedup_sessions.clone();
        let mut retired_session_floor = self.retired_session_floor;
        let mut workspace_version = self.workspace_version;
        let mut next_offset = self.committed_offset;
        for rec in tail_records {
            if rec.partition != self.partition {
                return Err(PartitionError::PartitionMismatch {
                    expected: self.partition,
                    observed: rec.partition,
                });
            }
            if rec.offset != next_offset || rec.epoch.0 > durable_epoch.0 {
                return Err(PartitionError::InvalidRecoverySnapshot);
            }
            if let Some(cas) = rec.workspace_cas {
                let expected_next = workspace_version
                    .checked_next()
                    .ok_or(PartitionError::CounterOverflow)?;
                if cas.expected != workspace_version || cas.next != expected_next {
                    return Err(PartitionError::InvalidRecoverySnapshot);
                }
                workspace_version = cas.next;
            }
            record_dedup_bounded(
                &mut dedup_sessions,
                &mut retired_session_floor,
                dedup_window_capacity,
                max_dedup_sessions,
                rec.session,
                rec.request_id,
                rec.offset,
            )?;
            next_offset = next_offset
                .checked_next()
                .ok_or(PartitionError::CounterOverflow)?;
        }
        Ok(Self {
            partition: self.partition,
            epoch: durable_epoch,
            retention_floor: durable_retention_floor,
            committed_offset: next_offset,
            workspace_version,
            dedup_sessions,
            retired_session_floor,
        })
    }
}

/// Reconciliation payload supplied to [`PartitionCore::complete_epoch_fence`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FenceReconciliation<'a> {
    /// Contiguous durable log records `[local_committed_offset, reconciled_tail)` for this partition.
    Records(&'a [DurableLogRecord]),
    /// Durable partition-bound snapshot used when another leader compacted past `local_committed_offset`.
    Snapshot(RecoverySnapshot),
}

/// Staged in-flight append awaiting its correlated [`StorageCompletion`] token.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InflightAppend {
    /// Unique identifier that must match the incoming [`StorageCompletion`].
    pub command_id: CommandId,
    /// Expected offset assigned when staged.
    pub offset: Offset,
    /// Fencing epoch bound to this append.
    pub epoch: Epoch,
    /// Originating session.
    pub session: SessionId,
    /// Idempotency request ID.
    pub request_id: RequestId,
    /// Prechecked durable workspace CAS transition attached to the record.
    pub workspace_cas: Option<WorkspaceCasTransition>,
    /// Lease authority bound to this append (prevents release/takeover while pending).
    pub required_lease: Option<LeaseToken>,
}

/// Lifecycle state of an active append slot on [`PartitionCore`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InflightAppendState {
    /// Append is actively executing against storage and awaits a completion token.
    Pending(InflightAppend),
    /// Append timed out or lost its acknowledgement; further appends are blocked until a
    /// durable epoch fence reconciles whether this record committed.
    Indeterminate(InflightAppend),
}

impl InflightAppendState {
    /// Returns the underlying staged append descriptor.
    pub const fn append(self) -> InflightAppend {
        match self {
            Self::Pending(a) | Self::Indeterminate(a) => a,
        }
    }
}

/// Staged in-flight compaction reservation preventing concurrent read pins below `up_to_offset`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InflightCompaction {
    /// Unique identifier that must match the incoming [`CompactionCompletion`].
    pub command_id: CommandId,
    /// Fencing epoch bound to this compaction command.
    pub expected_epoch: Epoch,
    /// Reserved exclusive compaction upper bound.
    pub up_to_offset: Offset,
}

/// Lifecycle state of an active compaction reservation on [`PartitionCore`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InflightCompactionState {
    /// Compaction is actively executing against storage and awaits a completion token.
    Pending(InflightCompaction),
    /// Compaction acknowledgement was lost; the read barrier remains raised at `up_to_offset`
    /// and further compactions are blocked until a durable epoch fence reconciles the
    /// authoritative retention floor.
    Indeterminate(InflightCompaction),
}

impl InflightCompactionState {
    /// Returns the underlying staged compaction descriptor.
    pub const fn compaction(self) -> InflightCompaction {
        match self {
            Self::Pending(c) | Self::Indeterminate(c) => c,
        }
    }
}

/// Snapshot of partition health and flow-control metrics for live monitoring.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PartitionMetrics {
    /// Partition identifier.
    pub partition: PartitionId,
    /// Current durable leader fencing epoch.
    pub epoch: Epoch,
    /// Current leader ownership state (`Active`, `FencingPending`, or `Fenced`).
    pub ownership: EpochOwnership,
    /// Lowest retained offset still readable on storage.
    pub retention_floor: Offset,
    /// Committed tail offset (total records committed).
    pub committed_offset: Offset,
    /// Workspace-wide CAS version.
    pub workspace_version: WorkspaceVersion,
    /// Whether an append command is currently pending or indeterminate.
    pub has_inflight_append: bool,
    /// Whether a compaction command is currently reserving a cutoff range.
    pub has_inflight_compaction: bool,
    /// Number of tracked sessions in the bounded dedup table.
    pub dedup_session_count: usize,
    /// Number of registered subscribers.
    pub subscriber_count: usize,
    /// Count of subscribers currently in [`DeliveryMode::LivePush`].
    pub live_push_subscribers: usize,
    /// Count of subscribers currently in [`DeliveryMode::ColdReplay`].
    pub cold_replay_subscribers: usize,
}

/// Typed domain errors returned by [`PartitionCore`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PartitionError {
    /// Dedup window capacity must be at least 1.
    ZeroDedupCapacity,
    /// Bounded dedup session table capacity must be at least 1.
    ZeroDedupSessionCapacity,
    /// Core incarnation identifier must be non-zero so distinct cores never share command IDs.
    ZeroCoreIncarnation,
    /// Lease duration must be at least 1 monotonic tick.
    ZeroLeaseDuration,
    /// Integer counter overflowed `u64::MAX`.
    CounterOverflow,
    /// Snapshot or reconciled record belonged to a different partition.
    PartitionMismatch {
        /// Partition owned by this core.
        expected: PartitionId,
        /// Partition found in snapshot or record.
        observed: PartitionId,
    },
    /// Recovery snapshot violated offset, epoch, capacity, CAS, or dedup invariants.
    InvalidRecoverySnapshot,
    /// Core was recovered or fenced by a durable epoch and must fence + reconcile before mutating.
    LeaderFenced {
        /// Highest durable epoch observed on storage.
        observed_epoch: Epoch,
    },
    /// An epoch fence is currently in flight awaiting [`FenceCompletion`].
    FencePending {
        /// Correlating fence command identifier.
        command_id: CommandId,
        /// Target epoch being installed.
        target_epoch: Epoch,
    },
    /// Received a [`FenceCompletion`] when no fence was in flight.
    NoInflightFence,
    /// Payload exceeded `max_record_bytes`.
    PayloadTooLarge {
        /// Supplied payload byte count.
        len: usize,
        /// Configured ceiling.
        max_bytes: usize,
    },
    /// Another append is already pending and awaiting its [`StorageCompletion`].
    AppendAlreadyInflight {
        /// Offset of the currently staged append.
        inflight_offset: Offset,
    },
    /// Prior append timed out with unknown commit outcome; run `begin_epoch_fence` to reconcile.
    AppendOutcomeUnknown {
        /// Identifier of the indeterminate append command.
        command_id: CommandId,
        /// Offset whose commit status is unknown.
        offset: Offset,
    },
    /// Received a [`StorageCompletion`] when no append was staged.
    NoInflightAppend,
    /// Completion command ID, offset, or epoch did not match the staged operation.
    CompletionMismatch {
        /// Expected command identifier.
        expected_command_id: CommandId,
        /// Observed command identifier.
        observed_command_id: CommandId,
    },
    /// Fence reconciliation records or snapshot did not match the reported durable tail/CAS state.
    ReconciliationMismatch {
        /// Expected durable tail offset.
        expected_tail: Offset,
        /// Reconciled tail offset reported by storage.
        reconciled_tail: Offset,
    },
    /// Request ID fell at or below the session's dedup eviction barrier.
    RequestIdBelowDedupFloor {
        /// Rejected request ID.
        request_id: RequestId,
        /// Highest evicted request ID for this session.
        max_evicted: RequestId,
    },
    /// Session fell at or below the partition's retired-session barrier.
    SessionBelowDedupFloor {
        /// Rejected session identifier.
        session: SessionId,
        /// Highest retired session identifier.
        max_retired_session: SessionId,
    },
    /// Subscriber table reached `max_subscribers` capacity.
    TooManySubscribers {
        /// Configured ceiling on concurrent subscribers.
        max_subscribers: usize,
    },
    /// Protected mutation (`PolicyUpdate`, `AutopilotEvent`, or CAS-checked append) omitted a lease.
    LeaseRequired,
    /// A durable lease installation is currently in flight awaiting [`LeaseCompletion`].
    LeaseInstallPending {
        /// Correlating lease install command identifier.
        command_id: CommandId,
    },
    /// Prior lease installation lost its acknowledgement; settle via definitive reply or epoch fence.
    LeaseOutcomeUnknown {
        /// Correlating indeterminate lease command identifier.
        command_id: CommandId,
    },
    /// Received a [`LeaseCompletion`] when no lease installation was in flight.
    NoPendingLease,
    /// Attempted to release or replace a lease while a protected append bound to it is pending.
    LeaseInUseByInflightAppend {
        /// Offset of the pending append bound to the active lease.
        inflight_offset: Offset,
    },
    /// Lease acquisition blocked because another session holds a valid lease.
    LeaseHeldByOther {
        /// Current holder session.
        holder: SessionId,
        /// Tick at which the existing lease expires.
        expires_at: Tick,
    },
    /// Presented lease token is expired, unfenced, superseded, or belongs to a different session.
    InvalidLease {
        /// Rejected token.
        presented: LeaseToken,
        /// Current durable epoch.
        current_epoch: Epoch,
        /// Current monotonic tick.
        now_tick: Tick,
    },
    /// Supplied lease tick regressed below the greatest tick previously observed by lease checks.
    TickRegression {
        /// Regressing tick sample supplied by the caller.
        observed: Tick,
        /// Greatest monotonic tick already observed.
        high_water: Tick,
    },
    /// Workspace CAS rejected a stale version (prevents cross-file write skew).
    WorkspaceVersionConflict {
        /// Version expected by caller.
        expected: WorkspaceVersion,
        /// Actual committed version.
        actual: WorkspaceVersion,
    },
    /// Subscriber identifier already registered.
    DuplicateSubscriber(SubscriberId),
    /// Subscriber identifier not found.
    UnknownSubscriber(SubscriberId),
    /// Flow-control credit or hysteresis error.
    Credit(CreditError),
    /// Compaction target exceeds `committed_offset`.
    CompactionPastTail {
        /// Requested exclusive compaction cutoff.
        requested: Offset,
        /// Current committed tail offset.
        committed_offset: Offset,
    },
    /// Another compaction command is already reserving a cutoff range.
    CompactionAlreadyInflight {
        /// Correlating command identifier of the active compaction.
        command_id: CommandId,
        /// Reserved exclusive cutoff.
        up_to_offset: Offset,
    },
    /// Prior compaction lost its acknowledgement; fence and reconcile the durable floor first.
    CompactionOutcomeUnknown {
        /// Identifier of the indeterminate compaction command.
        command_id: CommandId,
        /// Barrier cutoff still held against new subscribers and data deliveries.
        up_to_offset: Offset,
    },
    /// Received a [`CompactionCompletion`] when no compaction was in flight.
    NoInflightCompaction,
    /// Offset fell below the retention or active compaction barrier.
    OffsetCompactedOrCompacting {
        /// Requested offset.
        requested: Offset,
        /// Current durable retention floor or reserved compaction cutoff.
        floor: Offset,
    },
}

impl From<CreditError> for PartitionError {
    fn from(value: CreditError) -> Self {
        Self::Credit(value)
    }
}

impl fmt::Display for PartitionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroDedupCapacity => f.write_str("dedup window capacity must be >= 1"),
            Self::ZeroDedupSessionCapacity => {
                f.write_str("bounded dedup session capacity must be >= 1")
            }
            Self::ZeroCoreIncarnation => {
                f.write_str("core incarnation identifier must be non-zero")
            }
            Self::ZeroLeaseDuration => f.write_str("lease duration must be >= 1 tick"),
            Self::CounterOverflow => f.write_str("monotonic counter overflowed u64::MAX"),
            Self::PartitionMismatch { expected, observed } => write!(
                f,
                "partition mismatch: core owns {expected}, input belongs to {observed}"
            ),
            Self::InvalidRecoverySnapshot => f.write_str(
                "recovery snapshot violated partition offset, epoch, CAS, or dedup invariants",
            ),
            Self::LeaderFenced { observed_epoch } => write!(
                f,
                "partition leader fenced at observed epoch {observed_epoch}; fence and reconcile before mutating"
            ),
            Self::FencePending {
                command_id,
                target_epoch,
            } => write!(
                f,
                "epoch fence {command_id} to {target_epoch} is pending completion"
            ),
            Self::NoInflightFence => {
                f.write_str("received fence completion with no pending epoch fence")
            }
            Self::PayloadTooLarge { len, max_bytes } => {
                write!(f, "record payload {len} bytes exceeds limit {max_bytes}")
            }
            Self::AppendAlreadyInflight { inflight_offset } => write!(
                f,
                "append already staged at offset {inflight_offset}; await completion first"
            ),
            Self::AppendOutcomeUnknown { command_id, offset } => write!(
                f,
                "append {command_id} at offset {offset} has indeterminate outcome; fence and reconcile before writing"
            ),
            Self::NoInflightAppend => {
                f.write_str("received storage completion with no staged append")
            }
            Self::CompletionMismatch {
                expected_command_id,
                observed_command_id,
            } => write!(
                f,
                "completion command {observed_command_id} does not match pending {expected_command_id}"
            ),
            Self::ReconciliationMismatch {
                expected_tail,
                reconciled_tail,
            } => write!(
                f,
                "fence reconciliation mismatch: expected tail {expected_tail}, storage reported {reconciled_tail}"
            ),
            Self::RequestIdBelowDedupFloor {
                request_id,
                max_evicted,
            } => write!(
                f,
                "request id {request_id} is at or below dedup eviction barrier {max_evicted}"
            ),
            Self::SessionBelowDedupFloor {
                session,
                max_retired_session,
            } => write!(
                f,
                "session {session} is at or below retired-session barrier {max_retired_session}"
            ),
            Self::TooManySubscribers { max_subscribers } => {
                write!(f, "subscriber limit {max_subscribers} reached")
            }
            Self::LeaseRequired => {
                f.write_str("protected mutation requires an active session-bound lease token")
            }
            Self::LeaseInstallPending { command_id } => {
                write!(f, "lease installation {command_id} is pending completion")
            }
            Self::LeaseOutcomeUnknown { command_id } => write!(
                f,
                "lease installation {command_id} has indeterminate outcome; await reply or fence epoch"
            ),
            Self::NoPendingLease => {
                f.write_str("received lease completion with no pending lease installation")
            }
            Self::LeaseInUseByInflightAppend { inflight_offset } => write!(
                f,
                "cannot release or replace lease while protected append at offset {inflight_offset} is pending"
            ),
            Self::LeaseHeldByOther { holder, expires_at } => {
                write!(f, "lease held by session {holder} until tick {expires_at}")
            }
            Self::InvalidLease {
                presented,
                current_epoch,
                now_tick,
            } => write!(
                f,
                "lease token (epoch {}, gen {}, holder {}, expires {}) invalid at epoch {current_epoch}, tick {now_tick}",
                presented.epoch, presented.generation, presented.holder, presented.expires_at
            ),
            Self::TickRegression {
                observed,
                high_water,
            } => write!(
                f,
                "monotonic lease tick regressed: observed {observed} < high-water {high_water}"
            ),
            Self::WorkspaceVersionConflict { expected, actual } => write!(
                f,
                "workspace CAS conflict: expected version {expected}, actual {actual}"
            ),
            Self::DuplicateSubscriber(id) => write!(f, "subscriber {id} already registered"),
            Self::UnknownSubscriber(id) => write!(f, "subscriber {id} not registered"),
            Self::Credit(err) => err.fmt(f),
            Self::CompactionPastTail {
                requested,
                committed_offset,
            } => write!(
                f,
                "compaction cutoff {requested} exceeds committed tail {committed_offset}"
            ),
            Self::CompactionAlreadyInflight {
                command_id,
                up_to_offset,
            } => write!(
                f,
                "compaction {command_id} up to {up_to_offset} is already in flight"
            ),
            Self::CompactionOutcomeUnknown {
                command_id,
                up_to_offset,
            } => write!(
                f,
                "compaction {command_id} up to {up_to_offset} has unknown outcome; fence and reconcile durable retention floor before continuing"
            ),
            Self::NoInflightCompaction => {
                f.write_str("received compaction completion with no pending compaction")
            }
            Self::OffsetCompactedOrCompacting { requested, floor } => write!(
                f,
                "offset {requested} is below retention/compaction barrier {floor}"
            ),
        }
    }
}

impl core::error::Error for PartitionError {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PendingLeaseState {
    Pending {
        command_id: CommandId,
        lease: LeaseToken,
    },
    Indeterminate {
        command_id: CommandId,
        lease: LeaseToken,
    },
}

impl PendingLeaseState {
    const fn command_id(self) -> CommandId {
        match self {
            Self::Pending { command_id, .. } | Self::Indeterminate { command_id, .. } => command_id,
        }
    }

    const fn lease(self) -> LeaseToken {
        match self {
            Self::Pending { lease, .. } | Self::Indeterminate { lease, .. } => lease,
        }
    }
}

/// Storage-agnostic deterministic state machine for a single gateway partition.
///
/// Intentionally does NOT implement `Clone`: duplicating an active core would split
/// lease revocation and active leadership authority. Every core instance (both fresh and
/// recovered) starts [`EpochOwnership::Fenced`] and MUST complete a durable two-phase fence
/// ([`Self::begin_epoch_fence`] -> [`Self::complete_epoch_fence`]) under a unique non-zero
/// [`CoreIncarnation`] before acquiring exclusive [`EpochOwnership::Active`] leadership.
#[derive(Debug)]
pub struct PartitionCore {
    config: PartitionConfig,
    /// Unique non-zero incarnation identifier separating concurrent failover contenders.
    incarnation: CoreIncarnation,
    epoch: Epoch,
    ownership: EpochOwnership,
    /// Monotonic highest durable epoch ever proven by storage (preserved across fence retries
    /// and late completion reports so stale epochs are never re-targeted or re-activated).
    highest_observed_epoch: Epoch,
    retention_floor: Offset,
    committed_offset: Offset,
    next_command_seq: u64,
    inflight: Option<InflightAppendState>,
    inflight_compaction: Option<InflightCompactionState>,
    pending_lease: Option<PendingLeaseState>,
    dedup: BTreeMap<SessionId, DedupWindow>,
    retired_session_floor: Option<SessionId>,
    lease: LeaseState,
    workspace_cas: WorkspaceCas,
    subscribers: BTreeMap<SubscriberId, SubscriberState>,
}

impl PartitionCore {
    /// Creates a brand-new empty partition core at `(initial_observed_epoch, Offset(0), WorkspaceVersion(0))`
    /// under a unique non-zero `incarnation`.
    ///
    /// Starts [`EpochOwnership::Fenced`] at `initial_observed_epoch` (for example `Epoch(0)` on an
    /// uninitialized partition) so two contenders starting on the same empty partition CANNOT both
    /// grant leases or stage writes without first winning a durable two-phase fence
    /// ([`Self::begin_epoch_fence`] -> [`Self::complete_epoch_fence`]) on storage.
    ///
    /// To open a non-empty partition after restart, use [`Self::recover`].
    pub fn new_fresh(
        config: PartitionConfig,
        incarnation: CoreIncarnation,
        initial_observed_epoch: Epoch,
    ) -> Result<Self, PartitionError> {
        if config.dedup_window_capacity == 0 {
            return Err(PartitionError::ZeroDedupCapacity);
        }
        if config.max_dedup_sessions == 0 {
            return Err(PartitionError::ZeroDedupSessionCapacity);
        }
        if incarnation.0 == 0 {
            return Err(PartitionError::ZeroCoreIncarnation);
        }
        Ok(Self {
            config,
            incarnation,
            epoch: initial_observed_epoch,
            ownership: EpochOwnership::Fenced {
                observed_epoch: initial_observed_epoch,
            },
            highest_observed_epoch: initial_observed_epoch,
            retention_floor: Offset(0),
            committed_offset: Offset(0),
            next_command_seq: 1,
            inflight: None,
            inflight_compaction: None,
            pending_lease: None,
            dedup: BTreeMap::new(),
            retired_session_floor: None,
            lease: LeaseState::default(),
            workspace_cas: WorkspaceCas::default(),
            subscribers: BTreeMap::new(),
        })
    }

    /// Reconstructs a partition core from a validated partition-bound [`RecoverySnapshot`]
    /// under a unique non-zero `incarnation`.
    ///
    /// Restores ownership as [`EpochOwnership::Fenced`] at `snapshot.epoch` so a recovering
    /// instance can NEVER issue competing leases or writes alongside a surviving leader at
    /// `snapshot.epoch`; callers must supply a distinct non-zero [`CoreIncarnation`] per
    /// contender and complete [`Self::begin_epoch_fence`] -> [`Self::complete_epoch_fence`]
    /// to acquire exclusive leadership at `epoch + 1`.
    pub fn recover(
        config: PartitionConfig,
        incarnation: CoreIncarnation,
        snapshot: RecoverySnapshot,
    ) -> Result<Self, PartitionError> {
        if config.dedup_window_capacity == 0 {
            return Err(PartitionError::ZeroDedupCapacity);
        }
        if config.max_dedup_sessions == 0 {
            return Err(PartitionError::ZeroDedupSessionCapacity);
        }
        if incarnation.0 == 0 {
            return Err(PartitionError::ZeroCoreIncarnation);
        }
        validate_recovery_snapshot(&config, &snapshot)?;

        Ok(Self {
            config,
            incarnation,
            epoch: snapshot.epoch,
            ownership: EpochOwnership::Fenced {
                observed_epoch: snapshot.epoch,
            },
            highest_observed_epoch: snapshot.epoch,
            retention_floor: snapshot.retention_floor,
            committed_offset: snapshot.committed_offset,
            next_command_seq: 1,
            inflight: None,
            inflight_compaction: None,
            pending_lease: None,
            dedup: snapshot.dedup_sessions,
            retired_session_floor: snapshot.retired_session_floor,
            lease: LeaseState::default(),
            workspace_cas: WorkspaceCas::new(snapshot.workspace_version),
            subscribers: BTreeMap::new(),
        })
    }

    /// Unique non-zero incarnation identifier of this partition core instance.
    pub const fn incarnation(&self) -> CoreIncarnation {
        self.incarnation
    }

    /// Exports a durable [`RecoverySnapshot`] capturing partition identity, epoch, retention
    /// floor, committed tail, workspace CAS version, and bounded dedup state.
    pub fn recovery_snapshot(&self) -> RecoverySnapshot {
        RecoverySnapshot {
            partition: self.config.partition,
            epoch: self.epoch,
            retention_floor: self.retention_floor,
            committed_offset: self.committed_offset,
            workspace_version: self.workspace_cas.version(),
            dedup_sessions: self.dedup.clone(),
            retired_session_floor: self.retired_session_floor,
        }
    }

    /// Current durable leader fencing epoch.
    pub const fn epoch(&self) -> Epoch {
        self.epoch
    }

    /// Current epoch ownership state (`Active`, `FencingPending`, or `Fenced`).
    pub const fn ownership(&self) -> EpochOwnership {
        self.ownership
    }

    /// Lowest retained offset still readable on storage.
    pub const fn retention_floor(&self) -> Offset {
        self.retention_floor
    }

    /// Active lower barrier below which new read pins, subscribers, or cold deliveries are refused
    /// (`max(retention_floor, inflight_compaction.up_to_offset)`).
    pub const fn compaction_barrier(&self) -> Offset {
        match self.inflight_compaction {
            Some(state) if state.compaction().up_to_offset.0 > self.retention_floor.0 => {
                state.compaction().up_to_offset
            }
            _ => self.retention_floor,
        }
    }

    /// Current committed tail offset.
    pub const fn committed_offset(&self) -> Offset {
        self.committed_offset
    }

    /// Current whole-workspace CAS version.
    pub const fn workspace_version(&self) -> WorkspaceVersion {
        self.workspace_cas.version()
    }

    /// Currently staged append state (`Pending` or `Indeterminate`), if any.
    pub const fn inflight(&self) -> Option<InflightAppendState> {
        self.inflight
    }

    /// Currently reserved compaction state (`Pending` or `Indeterminate`), if any.
    pub const fn inflight_compaction(&self) -> Option<InflightCompactionState> {
        self.inflight_compaction
    }

    /// Highest retired session ID evicted from the bounded session table, if any.
    pub const fn retired_session_floor(&self) -> Option<SessionId> {
        self.retired_session_floor
    }

    fn alloc_command_id(&mut self, epoch: Epoch) -> Result<CommandId, PartitionError> {
        let seq = self.next_command_seq;
        self.next_command_seq = seq.checked_add(1).ok_or(PartitionError::CounterOverflow)?;
        Ok(CommandId::new(self.incarnation, epoch, seq))
    }

    fn require_active_ownership(&self) -> Result<(), PartitionError> {
        match self.ownership {
            EpochOwnership::Active => Ok(()),
            EpochOwnership::FencingPending {
                command_id,
                target_epoch,
            } => Err(PartitionError::FencePending {
                command_id,
                target_epoch,
            }),
            EpochOwnership::Fenced { observed_epoch } => {
                Err(PartitionError::LeaderFenced { observed_epoch })
            }
        }
    }

    /// Records a durable epoch proven by storage (for example from a late completion or out-of-band
    /// storage response).
    ///
    /// Advances `highest_observed_epoch` monotonically and immediately revokes active ownership
    /// and leases whenever `observed_epoch > self.epoch`, without disturbing unrelated in-flight
    /// command slots.
    pub fn observe_durable_epoch(&mut self, observed_epoch: Epoch) {
        if observed_epoch.0 > self.highest_observed_epoch.0 {
            self.highest_observed_epoch = observed_epoch;
        }
        match self.ownership {
            EpochOwnership::Active if observed_epoch.0 > self.epoch.0 => {
                self.lease.clear();
                self.ownership = EpochOwnership::Fenced {
                    observed_epoch: self.highest_observed_epoch,
                };
            }
            EpochOwnership::FencingPending { target_epoch, .. }
                if observed_epoch.0 > target_epoch.0 =>
            {
                self.lease.clear();
            }
            EpochOwnership::Fenced { .. } => {
                self.ownership = EpochOwnership::Fenced {
                    observed_epoch: self.highest_observed_epoch,
                };
            }
            _ => {}
        }
    }

    /// Highest durable epoch ever observed on storage by this core.
    pub const fn highest_observed_epoch(&self) -> Epoch {
        self.highest_observed_epoch
    }

    /// Begins a two-phase durable leader epoch fence.
    ///
    /// Refuses while a normal `Pending` append or `Pending` compaction is unresolved, but
    /// explicitly PERMITS fencing when an append is [`InflightAppendState::Indeterminate`] or a
    /// compaction is [`InflightCompactionState::Indeterminate`] so timed-out operations can be
    /// fenced and reconciled against durable storage. Immediately revokes active leases and
    /// suspends writes until [`Self::complete_epoch_fence`] settles, while preserving
    /// `highest_observed_epoch` across retries.
    pub fn begin_epoch_fence(&mut self) -> Result<StorageCommand, PartitionError> {
        if let Some(InflightAppendState::Pending(existing)) = self.inflight {
            return Err(PartitionError::AppendAlreadyInflight {
                inflight_offset: existing.offset,
            });
        }
        if let Some(InflightCompactionState::Pending(active)) = self.inflight_compaction {
            return Err(PartitionError::CompactionAlreadyInflight {
                command_id: active.command_id,
                up_to_offset: active.up_to_offset,
            });
        }
        if let Some(PendingLeaseState::Pending { command_id, .. }) = self.pending_lease {
            return Err(PartitionError::LeaseInstallPending { command_id });
        }
        let base = match self.ownership {
            EpochOwnership::Active => Epoch(self.epoch.0.max(self.highest_observed_epoch.0)),
            EpochOwnership::Fenced { observed_epoch } => Epoch(
                self.epoch
                    .0
                    .max(self.highest_observed_epoch.0)
                    .max(observed_epoch.0),
            ),
            EpochOwnership::FencingPending {
                command_id,
                target_epoch,
            } => {
                return Err(PartitionError::FencePending {
                    command_id,
                    target_epoch,
                });
            }
        };
        let target_epoch = base.checked_next().ok_or(PartitionError::CounterOverflow)?;
        let command_id = self.alloc_command_id(target_epoch)?;
        self.lease.clear();
        self.ownership = EpochOwnership::FencingPending {
            command_id,
            target_epoch,
        };
        Ok(StorageCommand::FenceEpoch {
            command_id,
            new_epoch: target_epoch,
        })
    }

    /// Completes a pending epoch fence after storage responds.
    ///
    /// Validates `command_id` before altering ownership state (while still recording higher
    /// durable epochs reported by `FenceCompletion::Rejected`). Installs storage's authoritative
    /// `reconciled_retention_floor` on BOTH reconciliation paths (`Records` and `Snapshot`),
    /// requiring `FenceReconciliation::Snapshot` whenever storage compacted past the local replay
    /// start (`reconciled_retention_floor > local committed_offset`). Refuses activation if an
    /// intervening completion already proved a higher durable epoch (`> target_epoch`). Clears
    /// any indeterminate append or compaction once reconciled.
    pub fn complete_epoch_fence(
        &mut self,
        completion: FenceCompletion,
        reconciliation: FenceReconciliation<'_>,
    ) -> Result<Epoch, PartitionError> {
        if let FenceCompletion::Rejected { observed_epoch, .. } = completion {
            self.observe_durable_epoch(observed_epoch);
        }
        let EpochOwnership::FencingPending {
            command_id: expected_id,
            target_epoch,
        } = self.ownership
        else {
            return Err(PartitionError::NoInflightFence);
        };
        if completion.command_id() != expected_id {
            return Err(PartitionError::CompletionMismatch {
                expected_command_id: expected_id,
                observed_command_id: completion.command_id(),
            });
        }
        match completion {
            FenceCompletion::Installed {
                epoch,
                reconciled_retention_floor,
                reconciled_tail,
                reconciled_workspace_version,
                ..
            } => {
                if epoch != target_epoch {
                    return Err(PartitionError::CompletionMismatch {
                        expected_command_id: expected_id,
                        observed_command_id: completion.command_id(),
                    });
                }
                if self.highest_observed_epoch.0 > target_epoch.0 {
                    let highest = self.highest_observed_epoch;
                    self.ownership = EpochOwnership::Fenced {
                        observed_epoch: highest,
                    };
                    return Err(PartitionError::LeaderFenced {
                        observed_epoch: highest,
                    });
                }
                if reconciled_retention_floor.0 < self.retention_floor.0
                    || reconciled_retention_floor.0 > reconciled_tail.0
                {
                    return Err(PartitionError::ReconciliationMismatch {
                        expected_tail: self.retention_floor,
                        reconciled_tail: reconciled_retention_floor,
                    });
                }
                if reconciled_workspace_version.0 < self.workspace_cas.version().0 {
                    return Err(PartitionError::WorkspaceVersionConflict {
                        expected: self.workspace_cas.version(),
                        actual: reconciled_workspace_version,
                    });
                }
                if reconciled_tail.0 < self.committed_offset.0 {
                    return Err(PartitionError::ReconciliationMismatch {
                        expected_tail: self.committed_offset,
                        reconciled_tail,
                    });
                }
                match reconciliation {
                    FenceReconciliation::Records(records) => {
                        if reconciled_retention_floor.0 > self.committed_offset.0 {
                            return Err(PartitionError::ReconciliationMismatch {
                                expected_tail: reconciled_retention_floor,
                                reconciled_tail: self.committed_offset,
                            });
                        }
                        let gap = reconciled_tail.0 - self.committed_offset.0;
                        if records.len() as u64 != gap {
                            return Err(PartitionError::ReconciliationMismatch {
                                expected_tail: Offset(
                                    self.committed_offset.0.saturating_add(records.len() as u64),
                                ),
                                reconciled_tail,
                            });
                        }
                        let mut replayed_ws = self.workspace_cas.version();
                        for (i, rec) in records.iter().enumerate() {
                            if rec.partition != self.config.partition {
                                return Err(PartitionError::PartitionMismatch {
                                    expected: self.config.partition,
                                    observed: rec.partition,
                                });
                            }
                            let expected_off = Offset(self.committed_offset.0 + i as u64);
                            if rec.offset != expected_off || rec.epoch.0 > epoch.0 {
                                return Err(PartitionError::ReconciliationMismatch {
                                    expected_tail: expected_off,
                                    reconciled_tail: rec.offset,
                                });
                            }
                            if let Some(cas) = rec.workspace_cas {
                                let expected_next = replayed_ws
                                    .checked_next()
                                    .ok_or(PartitionError::CounterOverflow)?;
                                if cas.expected != replayed_ws || cas.next != expected_next {
                                    return Err(PartitionError::WorkspaceVersionConflict {
                                        expected: replayed_ws,
                                        actual: cas.expected,
                                    });
                                }
                                replayed_ws = cas.next;
                            }
                        }
                        if replayed_ws != reconciled_workspace_version {
                            return Err(PartitionError::WorkspaceVersionConflict {
                                expected: replayed_ws,
                                actual: reconciled_workspace_version,
                            });
                        }
                        for rec in records {
                            record_dedup_bounded(
                                &mut self.dedup,
                                &mut self.retired_session_floor,
                                self.config.dedup_window_capacity,
                                self.config.max_dedup_sessions,
                                rec.session,
                                rec.request_id,
                                rec.offset,
                            )?;
                        }
                        self.retention_floor = reconciled_retention_floor;
                        self.committed_offset = reconciled_tail;
                        self.workspace_cas = WorkspaceCas::new(reconciled_workspace_version);
                    }
                    FenceReconciliation::Snapshot(snapshot) => {
                        validate_recovery_snapshot(&self.config, &snapshot)?;
                        if snapshot.epoch.0 > epoch.0
                            || snapshot.committed_offset != reconciled_tail
                            || snapshot.retention_floor != reconciled_retention_floor
                        {
                            return Err(PartitionError::ReconciliationMismatch {
                                expected_tail: reconciled_tail,
                                reconciled_tail: snapshot.committed_offset,
                            });
                        }
                        if snapshot.workspace_version != reconciled_workspace_version {
                            return Err(PartitionError::WorkspaceVersionConflict {
                                expected: reconciled_workspace_version,
                                actual: snapshot.workspace_version,
                            });
                        }
                        validate_snapshot_preserves_dedup_history(
                            self.retired_session_floor,
                            &self.dedup,
                            &snapshot,
                        )?;
                        self.retention_floor = snapshot.retention_floor;
                        self.committed_offset = snapshot.committed_offset;
                        self.workspace_cas = WorkspaceCas::new(snapshot.workspace_version);
                        self.dedup = snapshot.dedup_sessions;
                        self.retired_session_floor = snapshot.retired_session_floor;
                    }
                }
                self.inflight = None;
                self.inflight_compaction = None;
                self.pending_lease = None;
                self.epoch = epoch;
                if epoch.0 > self.highest_observed_epoch.0 {
                    self.highest_observed_epoch = epoch;
                }
                self.lease.reset_for_new_epoch();
                self.ownership = EpochOwnership::Active;
                self.refresh_all_subscribers();
                Ok(epoch)
            }
            FenceCompletion::Rejected { .. } => {
                let highest = Epoch(self.epoch.0.max(self.highest_observed_epoch.0));
                self.ownership = EpochOwnership::Fenced {
                    observed_epoch: highest,
                };
                Err(PartitionError::LeaderFenced {
                    observed_epoch: highest,
                })
            }
            FenceCompletion::Failed { .. } => {
                let observed = Epoch(self.epoch.0.max(self.highest_observed_epoch.0));
                self.ownership = EpochOwnership::Fenced {
                    observed_epoch: observed,
                };
                Err(PartitionError::LeaderFenced {
                    observed_epoch: observed,
                })
            }
        }
    }

    /// Begins two-phase durable lease acquisition for `holder` at trusted monotonic `now_tick`
    /// for `duration_ticks > 0` while ownership is active.
    ///
    /// Refuses while a protected append is pending or another lease install is unsettled,
    /// advances `high_water_tick` BEFORE rejecting zero duration, and emits
    /// [`StorageCommand::InstallLease`]. The lease is NOT activated locally until
    /// [`Self::complete_lease_acquire`] receives [`LeaseCompletion::Installed`].
    pub fn begin_acquire_lease(
        &mut self,
        holder: SessionId,
        now_tick: Tick,
        duration_ticks: u64,
    ) -> Result<(LeaseToken, StorageCommand), PartitionError> {
        self.require_active_ownership()?;
        if let Some(InflightAppendState::Pending(existing)) = self.inflight
            && existing.required_lease.is_some()
        {
            return Err(PartitionError::LeaseInUseByInflightAppend {
                inflight_offset: existing.offset,
            });
        }
        if let Some(InflightAppendState::Indeterminate(existing)) = self.inflight
            && existing.required_lease.is_some()
        {
            return Err(PartitionError::AppendOutcomeUnknown {
                command_id: existing.command_id,
                offset: existing.offset,
            });
        }
        match self.pending_lease {
            Some(PendingLeaseState::Pending { command_id, .. }) => {
                return Err(PartitionError::LeaseInstallPending { command_id });
            }
            Some(PendingLeaseState::Indeterminate { command_id, .. }) => {
                return Err(PartitionError::LeaseOutcomeUnknown { command_id });
            }
            None => {}
        }
        if let Some(max_retired_session) = self.retired_session_floor
            && holder.0 <= max_retired_session.0
        {
            return Err(PartitionError::SessionBelowDedupFloor {
                session: holder,
                max_retired_session,
            });
        }
        let lease = self
            .lease
            .prepare_acquire(self.epoch, holder, now_tick, duration_ticks)?;
        let command_id = self.alloc_command_id(self.epoch)?;
        self.pending_lease = Some(PendingLeaseState::Pending { command_id, lease });
        Ok((
            lease,
            StorageCommand::InstallLease {
                command_id,
                expected_epoch: self.epoch,
                lease,
                now_tick,
            },
        ))
    }

    /// Completes a pending [`StorageCommand::InstallLease`] after storage responds.
    ///
    /// Inspects `LeaseCompletion::Fenced` via [`Self::observe_durable_epoch`] first so delayed
    /// higher-epoch proofs revoke stale ownership immediately. Refuses `Failed` once marked
    /// `Indeterminate` so uncertain lease installations require a definitive reply or epoch fence.
    pub fn complete_lease_acquire(
        &mut self,
        completion: LeaseCompletion,
    ) -> Result<Option<LeaseToken>, PartitionError> {
        if let LeaseCompletion::Fenced { observed_epoch, .. } = completion {
            self.observe_durable_epoch(observed_epoch);
        }
        let pending_state = self.pending_lease.ok_or(PartitionError::NoPendingLease)?;
        let expected_cmd = pending_state.command_id();
        let expected_lease = pending_state.lease();
        if completion.command_id() != expected_cmd {
            return Err(PartitionError::CompletionMismatch {
                expected_command_id: expected_cmd,
                observed_command_id: completion.command_id(),
            });
        }
        match completion {
            LeaseCompletion::Installed { lease, .. } => {
                if lease != expected_lease {
                    return Err(PartitionError::CompletionMismatch {
                        expected_command_id: expected_cmd,
                        observed_command_id: completion.command_id(),
                    });
                }
                self.pending_lease = None;
                if !matches!(self.ownership, EpochOwnership::Active) || lease.epoch != self.epoch {
                    return Err(PartitionError::LeaderFenced {
                        observed_epoch: Epoch(self.epoch.0.max(self.highest_observed_epoch.0)),
                    });
                }
                if let Some(max_retired_session) = self.retired_session_floor
                    && lease.holder.0 <= max_retired_session.0
                {
                    return Err(PartitionError::SessionBelowDedupFloor {
                        session: lease.holder,
                        max_retired_session,
                    });
                }
                self.lease.confirm_active(lease);
                Ok(Some(lease))
            }
            LeaseCompletion::Fenced { .. } => {
                self.pending_lease = None;
                if expected_lease.epoch == self.epoch
                    && matches!(self.ownership, EpochOwnership::Active)
                {
                    self.lease.clear();
                    self.ownership = EpochOwnership::Fenced {
                        observed_epoch: Epoch(self.epoch.0.max(self.highest_observed_epoch.0)),
                    };
                }
                Ok(None)
            }
            LeaseCompletion::Failed { .. } => {
                if matches!(pending_state, PendingLeaseState::Indeterminate { .. }) {
                    return Err(PartitionError::LeaseOutcomeUnknown {
                        command_id: expected_cmd,
                    });
                }
                self.pending_lease = None;
                Ok(None)
            }
            LeaseCompletion::Indeterminate { .. } => {
                self.pending_lease = Some(PendingLeaseState::Indeterminate {
                    command_id: expected_cmd,
                    lease: expected_lease,
                });
                Ok(None)
            }
        }
    }

    /// Releases `token` iff it is the exact currently active lease (including generation) and
    /// no pending protected append is bound to it, emitting [`StorageCommand::RevokeLease`] so
    /// storage atomically rejects any delayed protected appends carrying `token`.
    pub fn release_lease(
        &mut self,
        token: LeaseToken,
    ) -> Result<Option<StorageCommand>, PartitionError> {
        if let Some(InflightAppendState::Pending(existing)) = self.inflight
            && existing.required_lease == Some(token)
        {
            return Err(PartitionError::LeaseInUseByInflightAppend {
                inflight_offset: existing.offset,
            });
        }
        if let Some(InflightAppendState::Indeterminate(existing)) = self.inflight
            && existing.required_lease == Some(token)
        {
            return Err(PartitionError::AppendOutcomeUnknown {
                command_id: existing.command_id,
                offset: existing.offset,
            });
        }
        if self.lease.active() == Some(token) {
            match self.pending_lease {
                Some(PendingLeaseState::Pending { command_id, .. }) => {
                    return Err(PartitionError::LeaseInstallPending { command_id });
                }
                Some(PendingLeaseState::Indeterminate { command_id, .. }) => {
                    return Err(PartitionError::LeaseOutcomeUnknown { command_id });
                }
                None => {}
            }
        }
        if self.lease.release(token) {
            Ok(Some(StorageCommand::RevokeLease {
                expected_epoch: token.epoch,
                lease: token,
            }))
        } else {
            Ok(None)
        }
    }

    /// Checks a session's idempotency request ID without mutating state.
    pub fn check_dedup(&self, session: SessionId, request_id: RequestId) -> DedupDecision {
        if let Some(max_retired_session) = self.retired_session_floor
            && session.0 <= max_retired_session.0
        {
            return DedupDecision::SessionRetired {
                max_retired_session,
            };
        }
        match self.dedup.get(&session) {
            Some(window) => window.check(request_id),
            None => DedupDecision::Fresh,
        }
    }

    /// Stages a deterministic append command after validating active epoch ownership, payload size,
    /// dedup floor, session-bound lease authority, and optional workspace CAS expectation.
    ///
    /// Protected record kinds (`RecordKind::PolicyUpdate`, `RecordKind::AutopilotEvent`) and any
    /// append supplying `expected_workspace_version` MUST present a valid lease belonging to
    /// `session`. When `expected_workspace_version` is `Some(v)`, the durable
    /// [`WorkspaceCasTransition`] `{ expected: v, next: v + 1 }` is persisted inside the
    /// [`DurableLogRecord`] itself so crash recovery replays the exact CAS transition atomically.
    #[allow(clippy::too_many_arguments)]
    pub fn stage_append(
        &mut self,
        session: SessionId,
        request_id: RequestId,
        kind: RecordKind,
        payload: Vec<u8>,
        lease: Option<(LeaseToken, Tick)>,
        expected_workspace_version: Option<WorkspaceVersion>,
    ) -> Result<Option<(Offset, StorageCommand)>, PartitionError> {
        self.require_active_ownership()?;
        if payload.len() > self.config.max_record_bytes {
            return Err(PartitionError::PayloadTooLarge {
                len: payload.len(),
                max_bytes: self.config.max_record_bytes,
            });
        }
        let requires_lease = kind.requires_lease() || expected_workspace_version.is_some();
        if requires_lease || lease.is_some() {
            match self.pending_lease {
                Some(PendingLeaseState::Pending { command_id, .. }) => {
                    return Err(PartitionError::LeaseInstallPending { command_id });
                }
                Some(PendingLeaseState::Indeterminate { command_id, .. }) => {
                    return Err(PartitionError::LeaseOutcomeUnknown { command_id });
                }
                None => {}
            }
        }
        match lease {
            Some((token, now_tick)) => {
                self.lease.verify(self.epoch, session, token, now_tick)?;
            }
            None if requires_lease => {
                return Err(PartitionError::LeaseRequired);
            }
            None => {}
        }
        match self.check_dedup(session, request_id) {
            DedupDecision::Duplicate { .. } => return Ok(None),
            DedupDecision::EvictedWindowTooOld { max_evicted } => {
                return Err(PartitionError::RequestIdBelowDedupFloor {
                    request_id,
                    max_evicted,
                });
            }
            DedupDecision::SessionRetired {
                max_retired_session,
            } => {
                return Err(PartitionError::SessionBelowDedupFloor {
                    session,
                    max_retired_session,
                });
            }
            DedupDecision::Fresh => {}
        }
        match self.inflight {
            Some(InflightAppendState::Pending(existing)) => {
                return Err(PartitionError::AppendAlreadyInflight {
                    inflight_offset: existing.offset,
                });
            }
            Some(InflightAppendState::Indeterminate(existing)) => {
                return Err(PartitionError::AppendOutcomeUnknown {
                    command_id: existing.command_id,
                    offset: existing.offset,
                });
            }
            None => {}
        }
        let workspace_cas = match expected_workspace_version {
            Some(expected) => {
                if expected != self.workspace_cas.version() {
                    return Err(PartitionError::WorkspaceVersionConflict {
                        expected,
                        actual: self.workspace_cas.version(),
                    });
                }
                let next = expected
                    .checked_next()
                    .ok_or(PartitionError::CounterOverflow)?;
                Some(WorkspaceCasTransition { expected, next })
            }
            None => None,
        };

        let offset = self.committed_offset;
        offset
            .checked_next()
            .ok_or(PartitionError::CounterOverflow)?;
        let command_id = self.alloc_command_id(self.epoch)?;
        self.inflight = Some(InflightAppendState::Pending(InflightAppend {
            command_id,
            offset,
            epoch: self.epoch,
            session,
            request_id,
            workspace_cas,
            required_lease: lease.map(|(token, _)| token),
        }));
        let record = DurableLogRecord {
            partition: self.config.partition,
            offset,
            epoch: self.epoch,
            session,
            request_id,
            kind,
            workspace_cas,
            payload,
        };
        Ok(Some((
            offset,
            StorageCommand::AppendDurable {
                command_id,
                expected_epoch: self.epoch,
                required_lease: lease.map(|(token, _)| token),
                record,
            },
        )))
    }

    /// Applies the correlated [`StorageCompletion`] token for the staged append.
    ///
    /// Always inspects `StorageCompletion::Fenced` via [`Self::observe_durable_epoch`] first so
    /// even a delayed completion from an earlier epoch revokes stale ownership and leases when
    /// storage proves a strictly greater epoch, without mutating unrelated active slots.
    /// Validates `command_id` (and `(offset, epoch)` on `Appended`) BEFORE altering `self.inflight`.
    pub fn complete_append(
        &mut self,
        completion: StorageCompletion,
    ) -> Result<Option<Offset>, PartitionError> {
        if let StorageCompletion::Fenced { observed_epoch, .. } = completion {
            self.observe_durable_epoch(observed_epoch);
        }
        let inflight_state = self.inflight.ok_or(PartitionError::NoInflightAppend)?;
        let inflight = inflight_state.append();
        if completion.command_id() != inflight.command_id {
            return Err(PartitionError::CompletionMismatch {
                expected_command_id: inflight.command_id,
                observed_command_id: completion.command_id(),
            });
        }
        match completion {
            StorageCompletion::Appended { offset, epoch, .. } => {
                if offset != inflight.offset || epoch != inflight.epoch {
                    return Err(PartitionError::CompletionMismatch {
                        expected_command_id: inflight.command_id,
                        observed_command_id: completion.command_id(),
                    });
                }
                let next_offset = self
                    .committed_offset
                    .checked_next()
                    .ok_or(PartitionError::CounterOverflow)?;
                self.inflight = None;
                self.committed_offset = next_offset;
                if let Some(cas) = inflight.workspace_cas {
                    self.workspace_cas = WorkspaceCas::new(cas.next);
                }
                record_dedup_bounded(
                    &mut self.dedup,
                    &mut self.retired_session_floor,
                    self.config.dedup_window_capacity,
                    self.config.max_dedup_sessions,
                    inflight.session,
                    inflight.request_id,
                    offset,
                )?;
                self.refresh_all_subscribers();
                Ok(Some(offset))
            }
            StorageCompletion::Fenced { .. } => {
                self.inflight = None;
                self.lease.clear();
                if matches!(self.ownership, EpochOwnership::Active) {
                    self.ownership = EpochOwnership::Fenced {
                        observed_epoch: Epoch(self.epoch.0.max(self.highest_observed_epoch.0)),
                    };
                }
                Ok(None)
            }
            StorageCompletion::Failed { .. } => {
                if matches!(inflight_state, InflightAppendState::Indeterminate(_)) {
                    // Once marked indeterminate, only fence-and-reconcile or an authoritative
                    // Appended/Fenced may clear the slot.
                    return Err(PartitionError::AppendOutcomeUnknown {
                        command_id: inflight.command_id,
                        offset: inflight.offset,
                    });
                }
                self.inflight = None;
                Ok(None)
            }
            StorageCompletion::Indeterminate { .. } => {
                self.inflight = Some(InflightAppendState::Indeterminate(inflight));
                Ok(None)
            }
        }
    }

    /// Registers a subscriber starting at `compaction_barrier <= start_offset <= committed_offset`.
    pub fn register_subscriber(
        &mut self,
        id: SubscriberId,
        start_offset: Offset,
    ) -> Result<SubscriberState, PartitionError> {
        if self.subscribers.contains_key(&id) {
            return Err(PartitionError::DuplicateSubscriber(id));
        }
        if self.subscribers.len() >= self.config.max_subscribers {
            return Err(PartitionError::TooManySubscribers {
                max_subscribers: self.config.max_subscribers,
            });
        }
        let barrier = self.compaction_barrier();
        if start_offset.0 < barrier.0 {
            return Err(PartitionError::OffsetCompactedOrCompacting {
                requested: start_offset,
                floor: barrier,
            });
        }
        let state = SubscriberState::new(
            id,
            start_offset,
            self.committed_offset,
            self.config.watermarks,
            self.config.default_credits,
        )?;
        self.subscribers.insert(id, state);
        Ok(state)
    }

    /// Removes subscriber `id`.
    pub fn unregister_subscriber(
        &mut self,
        id: SubscriberId,
    ) -> Result<SubscriberState, PartitionError> {
        self.subscribers
            .remove(&id)
            .ok_or(PartitionError::UnknownSubscriber(id))
    }

    /// Consumes a flow-control credit on `lane` for `id`, advancing `next_offset` on data delivery.
    ///
    /// For [`Lane::Data`], requires [`EpochOwnership::Active`] (a reconciled leader epoch and
    /// retention floor) and verifies `compaction_barrier <= next_offset < committed_offset` BEFORE
    /// consuming any credit so a fenced core or compacted gap never charges credits or advances
    /// past reclaimed records. [`Lane::Control`] remains deliverable while fenced.
    pub fn deliver_frame(
        &mut self,
        id: SubscriberId,
        lane: Lane,
    ) -> Result<SubscriberState, PartitionError> {
        if lane == Lane::Data {
            self.require_active_ownership()?;
        }
        let tail = self.committed_offset;
        let barrier = self.compaction_barrier();
        let watermarks = self.config.watermarks;
        let sub = self
            .subscribers
            .get_mut(&id)
            .ok_or(PartitionError::UnknownSubscriber(id))?;
        if lane == Lane::Data {
            if sub.next_offset.0 < barrier.0 {
                return Err(PartitionError::OffsetCompactedOrCompacting {
                    requested: sub.next_offset,
                    floor: barrier,
                });
            }
            if sub.next_offset.0 >= tail.0 {
                return Err(PartitionError::Credit(CreditError::OffsetPastTail {
                    next_offset: sub.next_offset,
                    tail_offset: tail,
                }));
            }
            let next_offset = sub
                .next_offset
                .checked_next()
                .ok_or(PartitionError::CounterOverflow)?;
            sub.credits.consume(Lane::Data)?;
            sub.next_offset = next_offset;
            sub.refresh_mode(tail, watermarks);
        } else {
            sub.credits.consume(Lane::Control)?;
        }
        Ok(*sub)
    }

    /// Replenishes credits on `lane` for subscriber `id`.
    pub fn grant_credits(
        &mut self,
        id: SubscriberId,
        lane: Lane,
        amount: u32,
    ) -> Result<SubscriberState, PartitionError> {
        let sub = self
            .subscribers
            .get_mut(&id)
            .ok_or(PartitionError::UnknownSubscriber(id))?;
        sub.credits.grant(lane, amount);
        Ok(*sub)
    }

    /// Begins epoch-fenced two-phase segment compaction up to `up_to_offset`.
    ///
    /// Requires [`EpochOwnership::Active`], emits a durable [`RecoverySnapshot`] checkpoint
    /// covering `[0, committed_offset)` inside [`StorageCommand::CompactBelow`] so storage
    /// MUST validate (by exact replay) and persist dedup and CAS state before reclaiming records
    /// `< up_to_offset`, and raises [`Self::compaction_barrier`] until [`Self::complete_compaction`] settles.
    pub fn begin_compaction(
        &mut self,
        up_to_offset: Offset,
    ) -> Result<StorageCommand, PartitionError> {
        self.require_active_ownership()?;
        if let Some(InflightAppendState::Indeterminate(existing)) = self.inflight {
            return Err(PartitionError::AppendOutcomeUnknown {
                command_id: existing.command_id,
                offset: existing.offset,
            });
        }
        match self.inflight_compaction {
            Some(InflightCompactionState::Pending(active)) => {
                return Err(PartitionError::CompactionAlreadyInflight {
                    command_id: active.command_id,
                    up_to_offset: active.up_to_offset,
                });
            }
            Some(InflightCompactionState::Indeterminate(active)) => {
                return Err(PartitionError::CompactionOutcomeUnknown {
                    command_id: active.command_id,
                    up_to_offset: active.up_to_offset,
                });
            }
            None => {}
        }
        if up_to_offset.0 < self.retention_floor.0 {
            return Err(PartitionError::OffsetCompactedOrCompacting {
                requested: up_to_offset,
                floor: self.retention_floor,
            });
        }
        if up_to_offset.0 > self.committed_offset.0 {
            return Err(PartitionError::CompactionPastTail {
                requested: up_to_offset,
                committed_offset: self.committed_offset,
            });
        }
        let command_id = self.alloc_command_id(self.epoch)?;
        let expected_epoch = self.epoch;
        // Record the current effective retention_floor (NOT speculative `up_to_offset`) while
        // `committed_offset >= up_to_offset` proves dedup/CAS coverage of the entire prefix
        // `[0, up_to_offset)`. That keeps crash recovery exact whether storage crashes before
        // advancing its durable floor, executes a partial compaction, or compacts to `up_to_offset`.
        let checkpoint = RecoverySnapshot {
            partition: self.config.partition,
            epoch: expected_epoch,
            retention_floor: self.retention_floor,
            committed_offset: self.committed_offset,
            workspace_version: self.workspace_cas.version(),
            dedup_sessions: self.dedup.clone(),
            retired_session_floor: self.retired_session_floor,
        };
        self.inflight_compaction = Some(InflightCompactionState::Pending(InflightCompaction {
            command_id,
            expected_epoch,
            up_to_offset,
        }));
        Ok(StorageCommand::CompactBelow {
            command_id,
            expected_epoch,
            up_to_offset,
            checkpoint,
        })
    }

    /// Completes a pending compaction reservation after storage finishes, fences, fails, or times out.
    ///
    /// Always inspects `CompactionCompletion::Fenced` via [`Self::observe_durable_epoch`] first so
    /// even a delayed completion from an earlier epoch revokes stale ownership and leases when
    /// storage proves a strictly greater epoch, without mutating unrelated active slots.
    pub fn complete_compaction(
        &mut self,
        completion: CompactionCompletion,
    ) -> Result<Offset, PartitionError> {
        if let CompactionCompletion::Fenced { observed_epoch, .. } = completion {
            self.observe_durable_epoch(observed_epoch);
        }
        let state = self
            .inflight_compaction
            .ok_or(PartitionError::NoInflightCompaction)?;
        let active = state.compaction();
        if completion.command_id() != active.command_id {
            return Err(PartitionError::CompletionMismatch {
                expected_command_id: active.command_id,
                observed_command_id: completion.command_id(),
            });
        }
        match completion {
            CompactionCompletion::Compacted { new_floor, .. } => {
                if new_floor != active.up_to_offset {
                    return Err(PartitionError::CompletionMismatch {
                        expected_command_id: active.command_id,
                        observed_command_id: completion.command_id(),
                    });
                }
                self.inflight_compaction = None;
                if new_floor.0 > self.retention_floor.0 {
                    self.retention_floor = new_floor;
                }
                Ok(self.retention_floor)
            }
            CompactionCompletion::Fenced { .. } => {
                self.inflight_compaction = None;
                self.lease.clear();
                match self.ownership {
                    EpochOwnership::FencingPending { target_epoch, .. } => {
                        if self.highest_observed_epoch.0 > target_epoch.0 {
                            return Err(PartitionError::LeaderFenced {
                                observed_epoch: self.highest_observed_epoch,
                            });
                        }
                        Ok(self.retention_floor)
                    }
                    EpochOwnership::Active | EpochOwnership::Fenced { .. } => {
                        let highest = Epoch(self.epoch.0.max(self.highest_observed_epoch.0));
                        self.ownership = EpochOwnership::Fenced {
                            observed_epoch: highest,
                        };
                        Err(PartitionError::LeaderFenced {
                            observed_epoch: highest,
                        })
                    }
                }
            }
            CompactionCompletion::Failed { .. } => {
                if matches!(state, InflightCompactionState::Indeterminate(_)) {
                    return Err(PartitionError::CompactionOutcomeUnknown {
                        command_id: active.command_id,
                        up_to_offset: active.up_to_offset,
                    });
                }
                self.inflight_compaction = None;
                Ok(self.retention_floor)
            }
            CompactionCompletion::Indeterminate { .. } => {
                self.inflight_compaction = Some(InflightCompactionState::Indeterminate(active));
                Ok(self.retention_floor)
            }
        }
    }

    /// Captures a deterministic live-monitoring snapshot of this partition.
    pub fn metrics(&self) -> PartitionMetrics {
        let mut live = 0usize;
        let mut cold = 0usize;
        for sub in self.subscribers.values() {
            match sub.mode {
                DeliveryMode::LivePush => live += 1,
                DeliveryMode::ColdReplay => cold += 1,
            }
        }
        PartitionMetrics {
            partition: self.config.partition,
            epoch: self.epoch,
            ownership: self.ownership,
            retention_floor: self.retention_floor,
            committed_offset: self.committed_offset,
            workspace_version: self.workspace_cas.version(),
            has_inflight_append: self.inflight.is_some(),
            has_inflight_compaction: self.inflight_compaction.is_some(),
            dedup_session_count: self.dedup.len(),
            subscriber_count: self.subscribers.len(),
            live_push_subscribers: live,
            cold_replay_subscribers: cold,
        }
    }

    fn refresh_all_subscribers(&mut self) {
        let tail = self.committed_offset;
        let watermarks = self.config.watermarks;
        for sub in self.subscribers.values_mut() {
            sub.refresh_mode(tail, watermarks);
        }
    }
}

fn validate_recovery_snapshot(
    config: &PartitionConfig,
    snapshot: &RecoverySnapshot,
) -> Result<(), PartitionError> {
    if snapshot.partition != config.partition {
        return Err(PartitionError::PartitionMismatch {
            expected: config.partition,
            observed: snapshot.partition,
        });
    }
    if snapshot.retention_floor.0 > snapshot.committed_offset.0 {
        return Err(PartitionError::InvalidRecoverySnapshot);
    }
    if snapshot.dedup_sessions.len() > config.max_dedup_sessions {
        return Err(PartitionError::InvalidRecoverySnapshot);
    }
    if snapshot.committed_offset.0 > 0
        && snapshot.dedup_sessions.is_empty()
        && snapshot.retired_session_floor.is_none()
    {
        return Err(PartitionError::InvalidRecoverySnapshot);
    }
    for (&session, window) in &snapshot.dedup_sessions {
        if window.capacity() != config.dedup_window_capacity
            || (window.entries().is_empty() && window.max_evicted().is_none())
        {
            return Err(PartitionError::InvalidRecoverySnapshot);
        }
        if let Some(floor) = snapshot.retired_session_floor
            && session.0 <= floor.0
        {
            return Err(PartitionError::InvalidRecoverySnapshot);
        }
        if window
            .entries()
            .values()
            .any(|off| off.0 >= snapshot.committed_offset.0)
        {
            return Err(PartitionError::InvalidRecoverySnapshot);
        }
    }
    Ok(())
}

fn validate_snapshot_preserves_dedup_history(
    local_retired_floor: Option<SessionId>,
    local_dedup: &BTreeMap<SessionId, DedupWindow>,
    snapshot: &RecoverySnapshot,
) -> Result<(), PartitionError> {
    if let Some(local_floor) = local_retired_floor {
        match snapshot.retired_session_floor {
            Some(snap_floor) if snap_floor.0 >= local_floor.0 => {}
            _ => return Err(PartitionError::InvalidRecoverySnapshot),
        }
    }
    for (&session, local_window) in local_dedup {
        if let Some(snap_retired) = snapshot.retired_session_floor
            && session.0 <= snap_retired.0
        {
            // Retired sessions classify every request as `SessionRetired`, never `Fresh`.
            continue;
        }
        let Some(snap_window) = snapshot.dedup_sessions.get(&session) else {
            return Err(PartitionError::InvalidRecoverySnapshot);
        };
        if let Some(local_evicted) = local_window.max_evicted() {
            match snap_window.max_evicted() {
                Some(snap_evicted) if snap_evicted.0 >= local_evicted.0 => {}
                _ => return Err(PartitionError::InvalidRecoverySnapshot),
            }
        }
        for (&req_id, &local_offset) in local_window.entries() {
            match snap_window.check(req_id) {
                DedupDecision::Duplicate { offset } if offset == local_offset => {}
                DedupDecision::EvictedWindowTooOld { .. } => {}
                _ => return Err(PartitionError::InvalidRecoverySnapshot),
            }
        }
    }
    Ok(())
}

fn record_dedup_bounded(
    dedup: &mut BTreeMap<SessionId, DedupWindow>,
    retired_session_floor: &mut Option<SessionId>,
    window_capacity: usize,
    max_sessions: usize,
    session: SessionId,
    request_id: RequestId,
    offset: Offset,
) -> Result<(), PartitionError> {
    if let Some(floor) = *retired_session_floor
        && session.0 <= floor.0
    {
        return Ok(());
    }
    if let Some(window) = dedup.get_mut(&session) {
        window.record(request_id, offset);
        return Ok(());
    }
    let mut window = DedupWindow::new(window_capacity)?;
    window.record(request_id, offset);
    dedup.insert(session, window);
    while dedup.len() > max_sessions {
        if let Some((evicted_session, _)) = dedup.pop_first() {
            *retired_session_floor = Some(match *retired_session_floor {
                Some(prev) if prev.0 > evicted_session.0 => prev,
                _ => evicted_session,
            });
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    fn test_config() -> PartitionConfig {
        PartitionConfig {
            partition: PartitionId(0),
            max_record_bytes: 1024,
            dedup_window_capacity: 4,
            max_dedup_sessions: 16,
            watermarks: HysteresisWatermarks::new(2, 6).unwrap(),
            default_credits: DualLaneCredits::new(2, 1).unwrap(),
            max_subscribers: 16,
        }
    }

    fn active_fresh_core(
        config: PartitionConfig,
        incarnation: CoreIncarnation,
        target_epoch: Epoch,
    ) -> PartitionCore {
        let initial = Epoch(target_epoch.0.checked_sub(1).expect("target_epoch >= 1"));
        let mut core = PartitionCore::new_fresh(config, incarnation, initial).unwrap();
        let StorageCommand::FenceEpoch {
            command_id,
            new_epoch,
        } = core.begin_epoch_fence().unwrap()
        else {
            panic!("expected FenceEpoch");
        };
        assert_eq!(new_epoch, target_epoch);
        core.complete_epoch_fence(
            FenceCompletion::Installed {
                command_id,
                epoch: target_epoch,
                reconciled_retention_floor: Offset(0),
                reconciled_tail: Offset(0),
                reconciled_workspace_version: WorkspaceVersion(0),
            },
            FenceReconciliation::Records(&[]),
        )
        .unwrap();
        core
    }

    fn grant_lease(
        core: &mut PartitionCore,
        holder: SessionId,
        now_tick: Tick,
        duration_ticks: u64,
    ) -> LeaseToken {
        let (lease, cmd) = core
            .begin_acquire_lease(holder, now_tick, duration_ticks)
            .unwrap();
        let StorageCommand::InstallLease {
            command_id,
            lease: cmd_lease,
            ..
        } = cmd
        else {
            panic!("expected InstallLease");
        };
        assert_eq!(cmd_lease, lease);
        core.complete_lease_acquire(LeaseCompletion::Installed { command_id, lease })
            .unwrap()
            .unwrap()
    }

    fn grant_lease_on_storage(
        core: &mut PartitionCore,
        storage: &mut InMemCheckedStorage,
        holder: SessionId,
        now_tick: Tick,
        duration_ticks: u64,
    ) -> LeaseToken {
        use crate::storage::PartitionStorage;
        let (lease, cmd) = core
            .begin_acquire_lease(holder, now_tick, duration_ticks)
            .unwrap();
        let StorageCommand::InstallLease {
            command_id,
            expected_epoch,
            lease: cmd_lease,
            now_tick: cmd_tick,
        } = cmd
        else {
            panic!("expected InstallLease");
        };
        assert_eq!(cmd_lease, lease);
        storage
            .install_lease(expected_epoch, cmd_lease, cmd_tick)
            .unwrap();
        core.complete_lease_acquire(LeaseCompletion::Installed { command_id, lease })
            .unwrap()
            .unwrap()
    }

    fn commit_record(
        core: &mut PartitionCore,
        session: SessionId,
        request_id: RequestId,
        kind: RecordKind,
        lease: Option<(LeaseToken, Tick)>,
        expected_ws: Option<WorkspaceVersion>,
    ) -> DurableLogRecord {
        let (off, cmd) = core
            .stage_append(
                session,
                request_id,
                kind,
                alloc::vec![1, 2, 3],
                lease,
                expected_ws,
            )
            .unwrap()
            .unwrap();
        let StorageCommand::AppendDurable {
            command_id,
            expected_epoch,
            record,
            ..
        } = cmd
        else {
            panic!("expected AppendDurable");
        };
        let committed = core
            .complete_append(StorageCompletion::Appended {
                command_id,
                offset: off,
                epoch: expected_epoch,
            })
            .unwrap()
            .unwrap();
        assert_eq!(committed, off);
        record
    }

    #[test]
    fn dual_lane_control_never_starved_when_data_exhausted() {
        let mut core = active_fresh_core(test_config(), CoreIncarnation(1), Epoch(1));
        for i in 0..3u64 {
            commit_record(
                &mut core,
                SessionId(1),
                RequestId(i),
                RecordKind::ModelRequest,
                None,
                None,
            );
        }
        core.register_subscriber(SubscriberId(7), Offset(0))
            .unwrap();
        core.deliver_frame(SubscriberId(7), Lane::Data).unwrap();
        core.deliver_frame(SubscriberId(7), Lane::Data).unwrap();
        assert_eq!(
            core.deliver_frame(SubscriberId(7), Lane::Data),
            Err(PartitionError::Credit(CreditError::Exhausted {
                lane: Lane::Data
            }))
        );
        let sub = core.deliver_frame(SubscriberId(7), Lane::Control).unwrap();
        assert_eq!(sub.credits.control_credits(), 0);
        assert_eq!(sub.credits.data_credits(), 0);
    }

    #[test]
    fn dedup_eviction_floor_rejects_stale_resubmission() {
        let mut win = DedupWindow::new(2).unwrap();
        win.record(RequestId(10), Offset(0));
        win.record(RequestId(11), Offset(1));
        win.record(RequestId(12), Offset(2));
        assert_eq!(win.max_evicted(), Some(RequestId(10)));
        assert_eq!(
            win.check(RequestId(10)),
            DedupDecision::EvictedWindowTooOld {
                max_evicted: RequestId(10)
            }
        );
        assert_eq!(
            win.check(RequestId(11)),
            DedupDecision::Duplicate { offset: Offset(1) }
        );
        assert_eq!(win.check(RequestId(13)), DedupDecision::Fresh);

        let mut edge = DedupWindow::new(1).unwrap();
        edge.record(RequestId(u64::MAX - 1), Offset(0));
        edge.record(RequestId(u64::MAX), Offset(1));
        assert_eq!(edge.max_evicted(), Some(RequestId(u64::MAX - 1)));
        assert_eq!(
            edge.check(RequestId(u64::MAX)),
            DedupDecision::Duplicate { offset: Offset(1) }
        );
    }

    #[test]
    fn crash_after_durable_cas_commit_recovers_fenced_and_advances_cas_version() {
        // Crash simulation stopping right after durable commit and BEFORE complete_append.
        let mut leader = active_fresh_core(test_config(), CoreIncarnation(1), Epoch(1));
        let lease = grant_lease(&mut leader, SessionId(5), Tick(1), 20);
        let (_, cmd) = leader
            .stage_append(
                SessionId(5),
                RequestId(99),
                RecordKind::PolicyUpdate,
                alloc::vec![42],
                Some((lease, Tick(2))),
                Some(WorkspaceVersion(0)),
            )
            .unwrap()
            .unwrap();
        let StorageCommand::AppendDurable { record, .. } = cmd else {
            panic!("expected AppendDurable");
        };
        assert_eq!(
            record.workspace_cas,
            Some(WorkspaceCasTransition {
                expected: WorkspaceVersion(0),
                next: WorkspaceVersion(1),
            })
        );
        // Simulate process crash before `leader.complete_append` ever executes:
        // durable storage holds `[record]`. Reconstruct snapshot from durable log alone!
        let snap = RecoverySnapshot::from_uncompacted_log(
            PartitionId(0),
            Epoch(1),
            &[record],
            test_config().dedup_window_capacity,
            test_config().max_dedup_sessions,
        )
        .unwrap();
        assert_eq!(snap.workspace_version, WorkspaceVersion(1));

        let mut recovered =
            PartitionCore::recover(test_config(), CoreIncarnation(2), snap).unwrap();
        // Recovering core starts FENCED at observed Epoch(1) so it cannot compete with a live leader.
        assert_eq!(
            recovered.ownership(),
            EpochOwnership::Fenced {
                observed_epoch: Epoch(1)
            }
        );
        assert!(matches!(
            recovered.begin_acquire_lease(SessionId(6), Tick(3), 10),
            Err(PartitionError::LeaderFenced {
                observed_epoch: Epoch(1)
            })
        ));
        assert!(matches!(
            recovered.begin_compaction(Offset(1)),
            Err(PartitionError::LeaderFenced {
                observed_epoch: Epoch(1)
            })
        ));

        // Fence to Epoch(2) before activating writes & leases.
        let StorageCommand::FenceEpoch {
            command_id: fence_id,
            new_epoch,
        } = recovered.begin_epoch_fence().unwrap()
        else {
            panic!("expected FenceEpoch");
        };
        assert_eq!(new_epoch, Epoch(2));
        recovered
            .complete_epoch_fence(
                FenceCompletion::Installed {
                    command_id: fence_id,
                    epoch: Epoch(2),
                    reconciled_retention_floor: Offset(0),
                    reconciled_tail: Offset(1),
                    reconciled_workspace_version: WorkspaceVersion(1),
                },
                FenceReconciliation::Records(&[]),
            )
            .unwrap();
        assert_eq!(recovered.ownership(), EpochOwnership::Active);
        assert_eq!(recovered.workspace_version(), WorkspaceVersion(1));

        // Superseded WorkspaceVersion(0) MUST be rejected after crash recovery.
        let new_lease = grant_lease(&mut recovered, SessionId(6), Tick(4), 10);
        assert!(matches!(
            recovered.stage_append(
                SessionId(6),
                RequestId(1),
                RecordKind::PolicyUpdate,
                alloc::vec![7],
                Some((new_lease, Tick(4))),
                Some(WorkspaceVersion(0)),
            ),
            Err(PartitionError::WorkspaceVersionConflict {
                expected: WorkspaceVersion(0),
                actual: WorkspaceVersion(1),
            })
        ));
    }

    #[test]
    fn indeterminate_append_suspends_writes_and_reconciles_via_snapshot_or_records() {
        let mut core = active_fresh_core(test_config(), CoreIncarnation(1), Epoch(1));
        let (_, cmd) = core
            .stage_append(
                SessionId(1),
                RequestId(0),
                RecordKind::ModelRequest,
                alloc::vec![9],
                None,
                None,
            )
            .unwrap()
            .unwrap();
        let StorageCommand::AppendDurable { command_id, .. } = cmd else {
            panic!("expected AppendDurable");
        };

        // Timeout / unknown acknowledgement marks append Indeterminate.
        assert_eq!(
            core.complete_append(StorageCompletion::Indeterminate { command_id })
                .unwrap(),
            None
        );
        // Subsequent writes are suspended (cannot double-append at Offset(0)).
        assert!(matches!(
            core.stage_append(
                SessionId(1),
                RequestId(1),
                RecordKind::ModelRequest,
                alloc::vec![1],
                None,
                None,
            ),
            Err(PartitionError::AppendOutcomeUnknown { .. })
        ));
        // Unlike Pending, Indeterminate permits fencing to reconcile durable state.
        let StorageCommand::FenceEpoch {
            command_id: fence_id,
            new_epoch,
        } = core.begin_epoch_fence().unwrap()
        else {
            panic!("expected FenceEpoch");
        };
        assert_eq!(new_epoch, Epoch(2));

        // Wrong-partition record is rejected during reconciliation.
        let wrong_part = DurableLogRecord {
            partition: PartitionId(99),
            offset: Offset(0),
            epoch: Epoch(1),
            session: SessionId(1),
            request_id: RequestId(0),
            kind: RecordKind::ModelRequest,
            workspace_cas: None,
            payload: alloc::vec![9],
        };
        assert!(matches!(
            core.complete_epoch_fence(
                FenceCompletion::Installed {
                    command_id: fence_id,
                    epoch: Epoch(2),
                    reconciled_retention_floor: Offset(0),
                    reconciled_tail: Offset(1),
                    reconciled_workspace_version: WorkspaceVersion(0),
                },
                FenceReconciliation::Records(&[wrong_part]),
            ),
            Err(PartitionError::PartitionMismatch {
                expected: PartitionId(0),
                observed: PartitionId(99),
            })
        ));

        // Another leader compacted past our local tail (retention_floor = 5, tail = 5):
        // Records reconciliation must fail when retention_floor > local committed_offset.
        assert!(matches!(
            core.complete_epoch_fence(
                FenceCompletion::Installed {
                    command_id: fence_id,
                    epoch: Epoch(2),
                    reconciled_retention_floor: Offset(5),
                    reconciled_tail: Offset(5),
                    reconciled_workspace_version: WorkspaceVersion(2),
                },
                FenceReconciliation::Records(&[]),
            ),
            Err(PartitionError::ReconciliationMismatch { .. })
        ));

        // Reconciling via an epoch-bound durable snapshot succeeds and installs floor = 5.
        let compacted_snap = RecoverySnapshot {
            partition: PartitionId(0),
            epoch: Epoch(2),
            retention_floor: Offset(5),
            committed_offset: Offset(5),
            workspace_version: WorkspaceVersion(2),
            dedup_sessions: BTreeMap::new(),
            retired_session_floor: Some(SessionId(50)),
        };
        core.complete_epoch_fence(
            FenceCompletion::Installed {
                command_id: fence_id,
                epoch: Epoch(2),
                reconciled_retention_floor: Offset(5),
                reconciled_tail: Offset(5),
                reconciled_workspace_version: WorkspaceVersion(2),
            },
            FenceReconciliation::Snapshot(compacted_snap),
        )
        .unwrap();
        assert_eq!(core.ownership(), EpochOwnership::Active);
        assert_eq!(core.retention_floor(), Offset(5));
        assert_eq!(core.committed_offset(), Offset(5));
        assert_eq!(core.workspace_version(), WorkspaceVersion(2));
        assert!(core.inflight().is_none());
    }

    #[test]
    fn lease_generation_prevents_aba_release_and_stale_verification() {
        let mut core = active_fresh_core(test_config(), CoreIncarnation(1), Epoch(1));
        // Acquire at tick 10 for 10 ticks -> expires_at = 20, gen = 1.
        let lease1 = grant_lease(&mut core, SessionId(1), Tick(10), 10);
        assert!(core.release_lease(lease1).unwrap().is_some());
        // Re-acquire at tick 12 for 8 ticks -> SAME expires_at = 20, DIFFERENT gen = 2!
        let lease2 = grant_lease(&mut core, SessionId(1), Tick(12), 8);
        assert_eq!(lease1.expires_at, lease2.expires_at);
        assert_ne!(lease1.generation, lease2.generation);

        // Delayed release of lease1 must NOT revoke lease2.
        assert_eq!(core.release_lease(lease1).unwrap(), None);
        // Old lease1 token must NOT pass stage_append while lease2 is active.
        assert!(matches!(
            core.stage_append(
                SessionId(1),
                RequestId(0),
                RecordKind::PolicyUpdate,
                alloc::vec![1],
                Some((lease1, Tick(13))),
                None,
            ),
            Err(PartitionError::InvalidLease { .. })
        ));
        // Active lease2 succeeds cleanly.
        assert!(
            core.stage_append(
                SessionId(1),
                RequestId(0),
                RecordKind::PolicyUpdate,
                alloc::vec![1],
                Some((lease2, Tick(13))),
                None,
            )
            .is_ok()
        );
    }

    #[test]
    fn compacted_or_compacting_cold_cursor_refuses_delivery_without_consuming_credit() {
        let mut core = active_fresh_core(test_config(), CoreIncarnation(1), Epoch(1));
        for i in 0..4u64 {
            commit_record(
                &mut core,
                SessionId(1),
                RequestId(i),
                RecordKind::ModelRequest,
                None,
                None,
            );
        }
        core.register_subscriber(SubscriberId(2), Offset(0))
            .unwrap();

        let StorageCommand::CompactBelow {
            command_id,
            expected_epoch,
            up_to_offset,
            checkpoint,
        } = core.begin_compaction(Offset(2)).unwrap()
        else {
            panic!("expected CompactBelow");
        };
        assert_eq!(expected_epoch, Epoch(1));
        assert_eq!(up_to_offset, Offset(2));
        assert_eq!(checkpoint.retention_floor, Offset(0));
        assert_eq!(checkpoint.committed_offset, Offset(4));

        // Subscriber 2 sits at Offset(0) < compaction_barrier(2):
        // deliver_frame MUST fail with OffsetCompactedOrCompacting WITHOUT consuming credit!
        assert_eq!(
            core.deliver_frame(SubscriberId(2), Lane::Data),
            Err(PartitionError::OffsetCompactedOrCompacting {
                requested: Offset(0),
                floor: Offset(2),
            })
        );
        // Confirm credit was NOT consumed (2 data credits intact).
        let credits_before = core.deliver_frame(SubscriberId(2), Lane::Control).unwrap();
        assert_eq!(credits_before.credits.data_credits(), 2);

        core.complete_compaction(CompactionCompletion::Compacted {
            command_id,
            new_floor: Offset(2),
        })
        .unwrap();
        assert!(core.unregister_subscriber(SubscriberId(2)).is_ok());
    }

    #[test]
    fn fence_installs_compacted_floor_with_unchanged_tail_and_blocks_reclaimed_offsets() {
        let mut core = active_fresh_core(test_config(), CoreIncarnation(1), Epoch(1));
        for i in 0..2u64 {
            commit_record(
                &mut core,
                SessionId(1),
                RequestId(i),
                RecordKind::ModelRequest,
                None,
                None,
            );
        }
        let snap = core.recovery_snapshot();
        let mut recovered =
            PartitionCore::recover(test_config(), CoreIncarnation(2), snap).unwrap();

        // Another leader compacted [0..2) without appending (tail stays 2, floor advances 0 -> 2).
        let StorageCommand::FenceEpoch {
            command_id,
            new_epoch,
        } = recovered.begin_epoch_fence().unwrap()
        else {
            panic!("expected FenceEpoch");
        };
        assert_eq!(new_epoch, Epoch(2));
        recovered
            .complete_epoch_fence(
                FenceCompletion::Installed {
                    command_id,
                    epoch: Epoch(2),
                    reconciled_retention_floor: Offset(2),
                    reconciled_tail: Offset(2),
                    reconciled_workspace_version: WorkspaceVersion(0),
                },
                FenceReconciliation::Records(&[]),
            )
            .unwrap();
        assert_eq!(recovered.retention_floor(), Offset(2));
        // Subscribers and read pins for reclaimed offsets [0, 1] are refused.
        assert_eq!(
            recovered.register_subscriber(SubscriberId(1), Offset(0)),
            Err(PartitionError::OffsetCompactedOrCompacting {
                requested: Offset(0),
                floor: Offset(2),
            })
        );
        recovered
            .register_subscriber(SubscriberId(1), Offset(2))
            .unwrap();
    }

    struct InMemCheckedStorage {
        partition: PartitionId,
        epoch: Epoch,
        floor: Offset,
        tail: Offset,
        ws: WorkspaceVersion,
        dedup_window_capacity: usize,
        max_dedup_sessions: usize,
        checkpoint: Option<RecoverySnapshot>,
        active_lease: Option<LeaseToken>,
        highest_lease_generation: LeaseGeneration,
        lease_high_water_tick: Tick,
        records: Vec<DurableLogRecord>,
    }

    impl InMemCheckedStorage {
        fn new(partition: PartitionId) -> Self {
            let cfg = test_config();
            Self {
                partition,
                epoch: Epoch(1),
                floor: Offset(0),
                tail: Offset(0),
                ws: WorkspaceVersion(0),
                dedup_window_capacity: cfg.dedup_window_capacity,
                max_dedup_sessions: cfg.max_dedup_sessions,
                checkpoint: None,
                active_lease: None,
                highest_lease_generation: LeaseGeneration(0),
                lease_high_water_tick: Tick(0),
                records: Vec::new(),
            }
        }
    }

    impl crate::storage::PartitionStorage for InMemCheckedStorage {
        fn partition(&self) -> PartitionId {
            self.partition
        }
        fn durable_epoch(&self) -> Epoch {
            self.epoch
        }
        fn tail_offset(&self) -> Offset {
            self.tail
        }
        fn retention_floor(&self) -> Offset {
            self.floor
        }
        fn workspace_version(&self) -> WorkspaceVersion {
            self.ws
        }
        fn durable_checkpoint(&self) -> Option<RecoverySnapshot> {
            self.checkpoint.clone()
        }
        fn active_lease(&self) -> Option<LeaseToken> {
            self.active_lease
        }
        fn lease_high_water_tick(&self) -> Tick {
            self.lease_high_water_tick
        }
        fn install_lease(
            &mut self,
            expected_epoch: Epoch,
            lease: LeaseToken,
            now_tick: Tick,
        ) -> Result<(), StorageError> {
            if expected_epoch != self.epoch || lease.epoch != expected_epoch {
                return Err(StorageError::StaleEpoch {
                    presented: expected_epoch,
                    durable: self.epoch,
                });
            }
            if now_tick.0 < self.lease_high_water_tick.0 {
                return Err(StorageError::TickRegression {
                    observed: now_tick,
                    high_water: self.lease_high_water_tick,
                });
            }
            self.lease_high_water_tick = now_tick;
            if lease.expires_at.0 <= now_tick.0
                || lease.generation.0 <= self.highest_lease_generation.0
            {
                return Err(StorageError::LeaseRejected);
            }
            if let Some(existing) = self.active_lease
                && existing.is_valid_at(self.epoch, now_tick)
                && existing.holder != lease.holder
            {
                return Err(StorageError::LeaseRejected);
            }
            self.highest_lease_generation = lease.generation;
            self.active_lease = Some(lease);
            Ok(())
        }
        fn revoke_lease(
            &mut self,
            expected_epoch: Epoch,
            lease: LeaseToken,
        ) -> Result<(), StorageError> {
            if expected_epoch != self.epoch || lease.epoch != expected_epoch {
                return Err(StorageError::StaleEpoch {
                    presented: expected_epoch,
                    durable: self.epoch,
                });
            }
            if lease.generation.0 > self.highest_lease_generation.0 {
                self.highest_lease_generation = lease.generation;
            }
            if self.active_lease == Some(lease) {
                self.active_lease = None;
            }
            Ok(())
        }
        fn fence_epoch(&mut self, new_epoch: Epoch) -> Result<Epoch, StorageError> {
            if new_epoch.0 <= self.epoch.0 {
                return Err(StorageError::StaleEpoch {
                    presented: new_epoch,
                    durable: self.epoch,
                });
            }
            self.epoch = new_epoch;
            self.active_lease = None;
            self.highest_lease_generation = LeaseGeneration(0);
            Ok(self.epoch)
        }
        fn append(
            &mut self,
            expected_epoch: Epoch,
            required_lease: Option<LeaseToken>,
            commit_tick: Tick,
            record: DurableLogRecord,
        ) -> Result<Offset, StorageError> {
            if record.partition != self.partition {
                return Err(StorageError::PartitionMismatch {
                    expected: self.partition,
                    observed: record.partition,
                });
            }
            if expected_epoch != self.epoch {
                return Err(StorageError::StaleEpoch {
                    presented: expected_epoch,
                    durable: self.epoch,
                });
            }
            if record.epoch != expected_epoch {
                return Err(StorageError::StaleEpoch {
                    presented: record.epoch,
                    durable: self.epoch,
                });
            }
            let needs_lease = record.kind.requires_lease() || record.workspace_cas.is_some();
            match required_lease {
                Some(presented) => {
                    let (next_hw, outcome) = step_lease_verify(
                        self.active_lease,
                        self.lease_high_water_tick,
                        self.epoch,
                        record.session,
                        presented,
                        commit_tick,
                    );
                    self.lease_high_water_tick = next_hw;
                    match outcome {
                        Ok(()) => {}
                        Err(LeaseVerifyRefusal::TickRegression {
                            observed,
                            high_water,
                        }) => {
                            return Err(StorageError::TickRegression {
                                observed,
                                high_water,
                            });
                        }
                        Err(LeaseVerifyRefusal::InvalidLease) => {
                            return Err(StorageError::LeaseRejected);
                        }
                    }
                }
                None if needs_lease => return Err(StorageError::LeaseRejected),
                None => {}
            }
            if record.offset != self.tail {
                return Err(StorageError::OffsetMismatch {
                    requested: record.offset,
                    expected: self.tail,
                });
            }
            let next_tail = self
                .tail
                .checked_next()
                .ok_or(StorageError::OffsetOverflow)?;
            let next_ws = match record.workspace_cas {
                Some(cas) => {
                    let expected_next_ws =
                        self.ws.checked_next().ok_or(StorageError::OffsetOverflow)?;
                    if cas.expected != self.ws || cas.next != expected_next_ws {
                        return Err(StorageError::WorkspaceVersionConflict {
                            expected: cas.expected,
                            actual: self.ws,
                        });
                    }
                    cas.next
                }
                None => self.ws,
            };
            let off = self.tail;
            self.records.push(record);
            self.tail = next_tail;
            self.ws = next_ws;
            Ok(off)
        }
        fn read_range(
            &self,
            from_offset: Offset,
            max_records: usize,
        ) -> Result<Vec<DurableLogRecord>, StorageError> {
            if from_offset.0 < self.floor.0 {
                return Err(StorageError::Compacted {
                    requested: from_offset,
                    floor: self.floor,
                });
            }
            Ok(self
                .records
                .iter()
                .filter(|r| r.offset.0 >= from_offset.0)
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
            if expected_epoch != self.epoch {
                return Err(StorageError::StaleEpoch {
                    presented: expected_epoch,
                    durable: self.epoch,
                });
            }
            checkpoint.validate_for_compaction(
                self.partition,
                expected_epoch,
                up_to_offset,
                self.floor,
                self.tail,
                self.ws,
                self.dedup_window_capacity,
                self.max_dedup_sessions,
                self.checkpoint.as_ref(),
                &self.records,
            )?;
            // Persist checkpoint BEFORE discarding records.
            self.checkpoint = Some(checkpoint);
            let before = self.records.len();
            self.records.retain(|r| r.offset.0 >= up_to_offset.0);
            self.floor = up_to_offset;
            Ok(before - self.records.len())
        }
    }

    #[test]
    fn compaction_checkpoint_survives_crash_before_completion_ack() {
        use crate::storage::PartitionStorage;
        let mut storage = InMemCheckedStorage::new(PartitionId(0));
        let mut leader = active_fresh_core(test_config(), CoreIncarnation(1), Epoch(1));
        let lease = grant_lease_on_storage(&mut leader, &mut storage, SessionId(5), Tick(1), 20);
        let (_, cmd0) = leader
            .stage_append(
                SessionId(5),
                RequestId(10),
                RecordKind::PolicyUpdate,
                alloc::vec![1],
                Some((lease, Tick(2))),
                Some(WorkspaceVersion(0)),
            )
            .unwrap()
            .unwrap();
        let StorageCommand::AppendDurable {
            command_id: id0,
            expected_epoch,
            required_lease,
            record: rec0,
        } = cmd0
        else {
            panic!("expected AppendDurable");
        };
        let off0 = storage
            .append(expected_epoch, required_lease, Tick(2), rec0)
            .unwrap();
        leader
            .complete_append(StorageCompletion::Appended {
                command_id: id0,
                offset: off0,
                epoch: expected_epoch,
            })
            .unwrap();

        // Wrong-partition checkpoint and stale-workspace-version-at-tail checkpoint are rejected
        // BEFORE persisting or reclaiming records.
        let StorageCommand::CompactBelow {
            expected_epoch: c_epoch,
            up_to_offset,
            checkpoint,
            ..
        } = leader.begin_compaction(Offset(1)).unwrap()
        else {
            panic!("expected CompactBelow");
        };
        let mut foreign_ckpt = checkpoint.clone();
        foreign_ckpt.partition = PartitionId(7);
        assert_eq!(
            storage.compact_below(c_epoch, up_to_offset, foreign_ckpt),
            Err(StorageError::InvalidCheckpoint)
        );
        let mut stale_ws_ckpt = checkpoint.clone();
        stale_ws_ckpt.workspace_version = WorkspaceVersion(0);
        assert_eq!(
            storage.compact_below(c_epoch, up_to_offset, stale_ws_ckpt),
            Err(StorageError::InvalidCheckpoint)
        );
        assert!(storage.durable_checkpoint().is_none());
        assert_eq!(storage.retention_floor(), Offset(0));

        // Scenario A: Crash right AFTER checkpoint persistence and BEFORE durable floor advances
        // (durable floor is still Offset(0) while compaction requested cutoff Offset(1)).
        let pre_floor_ckpt = checkpoint
            .replay_tail(
                storage.durable_epoch(),
                storage.retention_floor(),
                &storage.read_range(checkpoint.committed_offset, 16).unwrap(),
                test_config().dedup_window_capacity,
                test_config().max_dedup_sessions,
            )
            .unwrap();
        assert_eq!(pre_floor_ckpt.retention_floor, Offset(0));
        let mut pre_floor_restarted =
            PartitionCore::recover(test_config(), CoreIncarnation(2), pre_floor_ckpt).unwrap();
        let StorageCommand::FenceEpoch {
            command_id: pre_fence_id,
            new_epoch: pre_new_epoch,
        } = pre_floor_restarted.begin_epoch_fence().unwrap()
        else {
            panic!("expected FenceEpoch");
        };
        // Authoritative floor Offset(0) reconciles cleanly (never rejected as mismatch!).
        pre_floor_restarted
            .complete_epoch_fence(
                FenceCompletion::Installed {
                    command_id: pre_fence_id,
                    epoch: pre_new_epoch,
                    reconciled_retention_floor: Offset(0),
                    reconciled_tail: Offset(1),
                    reconciled_workspace_version: WorkspaceVersion(1),
                },
                FenceReconciliation::Records(&[]),
            )
            .unwrap();
        assert_eq!(pre_floor_restarted.retention_floor(), Offset(0));

        // Scenario B: Compaction completes reclamation of [0..1) and crashes BEFORE leader ack.
        assert_eq!(
            storage
                .compact_below(c_epoch, up_to_offset, checkpoint)
                .unwrap(),
            1
        );
        drop(leader); // Simulated crash before complete_compaction!

        // Restarted process recovers solely from storage's durable checkpoint + authoritative floor!
        let recovered_ckpt = storage
            .durable_checkpoint()
            .expect("durable compaction checkpoint")
            .replay_tail(
                storage.durable_epoch(),
                storage.retention_floor(),
                &storage.read_range(storage.tail_offset(), 16).unwrap(),
                test_config().dedup_window_capacity,
                test_config().max_dedup_sessions,
            )
            .unwrap();
        let mut restarted =
            PartitionCore::recover(test_config(), CoreIncarnation(3), recovered_ckpt).unwrap();
        let StorageCommand::FenceEpoch {
            command_id: fence_id,
            new_epoch,
        } = restarted.begin_epoch_fence().unwrap()
        else {
            panic!("expected FenceEpoch");
        };
        let installed = storage.fence_epoch(new_epoch).unwrap();
        restarted
            .complete_epoch_fence(
                FenceCompletion::Installed {
                    command_id: fence_id,
                    epoch: installed,
                    reconciled_retention_floor: storage.retention_floor(),
                    reconciled_tail: storage.tail_offset(),
                    reconciled_workspace_version: storage.workspace_version(),
                },
                FenceReconciliation::Records(&[]),
            )
            .unwrap();

        // Replaying (SessionId(5), RequestId(10)) after full compaction + crash is deduplicated!
        assert_eq!(
            restarted.check_dedup(SessionId(5), RequestId(10)),
            DedupDecision::Duplicate { offset: Offset(0) }
        );
        assert_eq!(restarted.workspace_version(), WorkspaceVersion(1));
        assert_eq!(restarted.retention_floor(), Offset(1));
    }

    #[test]
    fn epoch_bound_command_ids_reject_delayed_failure_after_recovery() {
        let mut leader1 = active_fresh_core(test_config(), CoreIncarnation(1), Epoch(1));
        commit_record(
            &mut leader1,
            SessionId(1),
            RequestId(0),
            RecordKind::ModelRequest,
            None,
            None,
        );
        let StorageCommand::CompactBelow {
            command_id: old_compact_id,
            ..
        } = leader1.begin_compaction(Offset(1)).unwrap()
        else {
            panic!("expected CompactBelow");
        };

        // Replacement core recovers and fences to Epoch(2), then starts its own compaction.
        let mut leader2 = PartitionCore::recover(
            test_config(),
            CoreIncarnation(2),
            leader1.recovery_snapshot(),
        )
        .unwrap();
        let StorageCommand::FenceEpoch {
            command_id: f2,
            new_epoch: e2,
        } = leader2.begin_epoch_fence().unwrap()
        else {
            panic!("expected FenceEpoch");
        };
        leader2
            .complete_epoch_fence(
                FenceCompletion::Installed {
                    command_id: f2,
                    epoch: e2,
                    reconciled_retention_floor: Offset(0),
                    reconciled_tail: Offset(1),
                    reconciled_workspace_version: WorkspaceVersion(0),
                },
                FenceReconciliation::Records(&[]),
            )
            .unwrap();
        let StorageCommand::CompactBelow {
            command_id: new_compact_id,
            ..
        } = leader2.begin_compaction(Offset(1)).unwrap()
        else {
            panic!("expected CompactBelow");
        };
        // Even with an identical numeric sequence number (`seq == new_compact_id.seq`),
        // an old-epoch command ID (`Epoch(1)`) MUST NOT match Leader 2's Epoch(2) reservation!
        let reused_seq_old_epoch = CommandId::new(
            old_compact_id.incarnation,
            old_compact_id.epoch,
            new_compact_id.seq,
        );
        assert_eq!(
            leader2.complete_compaction(CompactionCompletion::Failed {
                command_id: reused_seq_old_epoch,
            }),
            Err(PartitionError::CompletionMismatch {
                expected_command_id: new_compact_id,
                observed_command_id: reused_seq_old_epoch,
            })
        );
        assert!(leader2.inflight_compaction().is_some());
        assert_eq!(leader2.compaction_barrier(), Offset(1));
    }

    #[test]
    fn fenced_core_refuses_data_delivery_without_charging_credit_while_allowing_control() {
        let mut core = active_fresh_core(test_config(), CoreIncarnation(1), Epoch(1));
        commit_record(
            &mut core,
            SessionId(1),
            RequestId(0),
            RecordKind::ModelRequest,
            None,
            None,
        );
        core.register_subscriber(SubscriberId(1), Offset(0))
            .unwrap();
        core.observe_durable_epoch(Epoch(2));

        // Data delivery MUST fail with LeaderFenced without consuming data credit or advancing cursor.
        assert_eq!(
            core.deliver_frame(SubscriberId(1), Lane::Data),
            Err(PartitionError::LeaderFenced {
                observed_epoch: Epoch(2),
            })
        );
        // Control lane remains deliverable while fenced and shows data credits + cursor untouched.
        let sub = core.deliver_frame(SubscriberId(1), Lane::Control).unwrap();
        assert_eq!(sub.next_offset, Offset(0));
        assert_eq!(sub.credits.data_credits(), 2);
        assert_eq!(sub.credits.control_credits(), 0);
    }

    #[test]
    fn checkpoint_validation_requires_suffix_replay_to_match_durable_workspace_version() {
        let mut win = DedupWindow::new(4).unwrap();
        win.record(RequestId(1), Offset(0));
        let mut dedup_sessions = BTreeMap::new();
        dedup_sessions.insert(SessionId(1), win);

        let ckpt_at_1 = RecoverySnapshot {
            partition: PartitionId(0),
            epoch: Epoch(1),
            retention_floor: Offset(0),
            committed_offset: Offset(1),
            workspace_version: WorkspaceVersion(1),
            dedup_sessions,
            retired_session_floor: None,
        };
        let retained_records = [
            DurableLogRecord {
                partition: PartitionId(0),
                offset: Offset(0),
                epoch: Epoch(1),
                session: SessionId(1),
                request_id: RequestId(1),
                kind: RecordKind::PolicyUpdate,
                workspace_cas: Some(WorkspaceCasTransition {
                    expected: WorkspaceVersion(0),
                    next: WorkspaceVersion(1),
                }),
                payload: alloc::vec![0],
            },
            DurableLogRecord {
                partition: PartitionId(0),
                offset: Offset(1),
                epoch: Epoch(1),
                session: SessionId(1),
                request_id: RequestId(2),
                kind: RecordKind::PolicyUpdate,
                workspace_cas: Some(WorkspaceCasTransition {
                    expected: WorkspaceVersion(1),
                    next: WorkspaceVersion(2),
                }),
                payload: alloc::vec![1],
            },
        ];

        // Earlier checkpoint (committed=1, ws=1) + retained log carrying CAS 0->1, 1->2 matches durable ws=2.
        assert!(
            ckpt_at_1
                .validate_for_compaction(
                    PartitionId(0),
                    Epoch(1),
                    Offset(1),
                    Offset(0),
                    Offset(2),
                    WorkspaceVersion(2),
                    4,
                    16,
                    None,
                    &retained_records,
                )
                .is_ok()
        );
        // Same earlier checkpoint fails when durable ws=3 is NOT explained by suffix!
        assert_eq!(
            ckpt_at_1.validate_for_compaction(
                PartitionId(0),
                Epoch(1),
                Offset(1),
                Offset(0),
                Offset(2),
                WorkspaceVersion(3),
                4,
                16,
                None,
                &retained_records,
            ),
            Err(StorageError::InvalidCheckpoint)
        );
    }

    #[test]
    fn lease_high_water_tick_rejects_out_of_order_sample_after_expiry_rejection() {
        let mut core = active_fresh_core(test_config(), CoreIncarnation(1), Epoch(1));
        let lease = grant_lease(&mut core, SessionId(1), Tick(10), 10);
        assert_eq!(lease.expires_at, Tick(20));

        // Append at expiry tick 20 is rejected as InvalidLease AND advances high_water_tick to 20.
        assert!(matches!(
            core.stage_append(
                SessionId(1),
                RequestId(0),
                RecordKind::PolicyUpdate,
                alloc::vec![1],
                Some((lease, Tick(20))),
                None,
            ),
            Err(PartitionError::InvalidLease { .. })
        ));

        // Delayed queued append carrying earlier monotonic sample Tick(19) MUST be rejected!
        assert_eq!(
            core.stage_append(
                SessionId(1),
                RequestId(1),
                RecordKind::PolicyUpdate,
                alloc::vec![2],
                Some((lease, Tick(19))),
                None,
            ),
            Err(PartitionError::TickRegression {
                observed: Tick(19),
                high_water: Tick(20),
            })
        );
    }

    #[test]
    fn late_fenced_completions_revoke_active_ownership_without_corrupting_slots() {
        let mut core = active_fresh_core(test_config(), CoreIncarnation(1), Epoch(1));
        // Stage an epoch-1 append, time it out, fence to Active Epoch(2).
        let (_, cmd1) = core
            .stage_append(
                SessionId(1),
                RequestId(0),
                RecordKind::ModelRequest,
                alloc::vec![1],
                None,
                None,
            )
            .unwrap()
            .unwrap();
        let StorageCommand::AppendDurable {
            command_id: old_append_id,
            ..
        } = cmd1
        else {
            panic!("expected AppendDurable");
        };
        core.complete_append(StorageCompletion::Indeterminate {
            command_id: old_append_id,
        })
        .unwrap();
        let StorageCommand::FenceEpoch {
            command_id: fence_id,
            ..
        } = core.begin_epoch_fence().unwrap()
        else {
            panic!("expected FenceEpoch");
        };
        core.complete_epoch_fence(
            FenceCompletion::Installed {
                command_id: fence_id,
                epoch: Epoch(2),
                reconciled_retention_floor: Offset(0),
                reconciled_tail: Offset(0),
                reconciled_workspace_version: WorkspaceVersion(0),
            },
            FenceReconciliation::Records(&[]),
        )
        .unwrap();
        let lease_e2 = grant_lease(&mut core, SessionId(2), Tick(1), 50);

        // Delayed epoch-1 append reports durable Epoch(3) while slot is empty:
        // returns NoInflightAppend yet MUST immediately revoke Active Epoch(2) and its lease!
        assert_eq!(
            core.complete_append(StorageCompletion::Fenced {
                command_id: old_append_id,
                observed_epoch: Epoch(3),
            }),
            Err(PartitionError::NoInflightAppend)
        );
        assert_eq!(
            core.ownership(),
            EpochOwnership::Fenced {
                observed_epoch: Epoch(3),
            }
        );
        assert_eq!(core.release_lease(lease_e2).unwrap(), None);
        assert!(matches!(
            core.begin_acquire_lease(SessionId(2), Tick(2), 50),
            Err(PartitionError::LeaderFenced {
                observed_epoch: Epoch(3),
            })
        ));

        // Fence to Epoch(4), start a NEW compaction (slot occupied), then deliver a late
        // CompactionCompletion::Fenced with Epoch(5) from an older command ID:
        // must fence Epoch(4) WITHOUT clearing the new compaction slot!
        let StorageCommand::FenceEpoch {
            command_id: fence4,
            new_epoch: epoch4,
        } = core.begin_epoch_fence().unwrap()
        else {
            panic!("expected FenceEpoch");
        };
        assert_eq!(epoch4, Epoch(4));
        core.complete_epoch_fence(
            FenceCompletion::Installed {
                command_id: fence4,
                epoch: Epoch(4),
                reconciled_retention_floor: Offset(0),
                reconciled_tail: Offset(0),
                reconciled_workspace_version: WorkspaceVersion(0),
            },
            FenceReconciliation::Records(&[]),
        )
        .unwrap();
        commit_record(
            &mut core,
            SessionId(1),
            RequestId(0),
            RecordKind::ModelRequest,
            None,
            None,
        );
        let StorageCommand::CompactBelow {
            command_id: live_compact_id,
            ..
        } = core.begin_compaction(Offset(1)).unwrap()
        else {
            panic!("expected CompactBelow");
        };
        assert_eq!(
            core.complete_compaction(CompactionCompletion::Fenced {
                command_id: CommandId::new(CoreIncarnation(1), Epoch(1), 999),
                observed_epoch: Epoch(5),
            }),
            Err(PartitionError::CompletionMismatch {
                expected_command_id: live_compact_id,
                observed_command_id: CommandId::new(CoreIncarnation(1), Epoch(1), 999),
            })
        );
        assert_eq!(
            core.ownership(),
            EpochOwnership::Fenced {
                observed_epoch: Epoch(5),
            }
        );
        assert!(core.inflight_compaction().is_some());
    }

    #[test]
    fn failed_fence_preserves_highest_observed_epoch_for_retries() {
        let mut core = active_fresh_core(test_config(), CoreIncarnation(1), Epoch(1));
        // Epoch-1 core observes durable Epoch(5).
        core.observe_durable_epoch(Epoch(5));
        assert_eq!(
            core.ownership(),
            EpochOwnership::Fenced {
                observed_epoch: Epoch(5),
            }
        );

        // First fence attempt targets Epoch(6).
        let StorageCommand::FenceEpoch {
            command_id: fence1,
            new_epoch: target1,
        } = core.begin_epoch_fence().unwrap()
        else {
            panic!("expected FenceEpoch");
        };
        assert_eq!(target1, Epoch(6));

        // Fence I/O fails -> MUST still report observed Epoch(5), NOT regress to Epoch(1)!
        assert_eq!(
            core.complete_epoch_fence(
                FenceCompletion::Failed { command_id: fence1 },
                FenceReconciliation::Records(&[]),
            ),
            Err(PartitionError::LeaderFenced {
                observed_epoch: Epoch(5),
            })
        );

        // Retry MUST target Epoch(6), never stale Epoch(2).
        let StorageCommand::FenceEpoch {
            new_epoch: target2, ..
        } = core.begin_epoch_fence().unwrap()
        else {
            panic!("expected FenceEpoch");
        };
        assert_eq!(target2, Epoch(6));
    }

    #[test]
    fn indeterminate_compaction_keeps_barrier_raised_and_reconciles_via_fence() {
        let mut core = active_fresh_core(test_config(), CoreIncarnation(1), Epoch(1));
        for i in 0..3u64 {
            commit_record(
                &mut core,
                SessionId(1),
                RequestId(i),
                RecordKind::ModelRequest,
                None,
                None,
            );
        }
        let StorageCommand::CompactBelow { command_id, .. } =
            core.begin_compaction(Offset(2)).unwrap()
        else {
            panic!("expected CompactBelow");
        };

        // Lost ack marks compaction Indeterminate; barrier remains raised at Offset(2).
        core.complete_compaction(CompactionCompletion::Indeterminate { command_id })
            .unwrap();
        assert_eq!(core.compaction_barrier(), Offset(2));
        assert_eq!(
            core.register_subscriber(SubscriberId(1), Offset(0)),
            Err(PartitionError::OffsetCompactedOrCompacting {
                requested: Offset(0),
                floor: Offset(2),
            })
        );
        // Reporting Failed cannot drop an Indeterminate compaction barrier.
        assert!(matches!(
            core.complete_compaction(CompactionCompletion::Failed { command_id }),
            Err(PartitionError::CompactionOutcomeUnknown { .. })
        ));
        // Further compactions are blocked, while durable epoch fencing IS permitted.
        assert!(matches!(
            core.begin_compaction(Offset(3)),
            Err(PartitionError::CompactionOutcomeUnknown { .. })
        ));
        let StorageCommand::FenceEpoch {
            command_id: fence_id,
            new_epoch,
        } = core.begin_epoch_fence().unwrap()
        else {
            panic!("expected FenceEpoch");
        };
        // Reconciling storage's authoritative floor (Offset(2)) clears Indeterminate and activates.
        core.complete_epoch_fence(
            FenceCompletion::Installed {
                command_id: fence_id,
                epoch: new_epoch,
                reconciled_retention_floor: Offset(2),
                reconciled_tail: Offset(3),
                reconciled_workspace_version: WorkspaceVersion(0),
            },
            FenceReconciliation::Records(&[]),
        )
        .unwrap();
        assert_eq!(core.ownership(), EpochOwnership::Active);
        assert_eq!(core.retention_floor(), Offset(2));
        assert!(core.inflight_compaction().is_none());
    }

    #[test]
    fn indeterminate_append_fenced_both_orders_preserves_fence_and_rejects_higher_epoch() {
        // Order 1: delayed append Fenced(target_epoch = 2) arrives BEFORE FenceCompletion::Installed(2).
        let mut core = active_fresh_core(test_config(), CoreIncarnation(1), Epoch(1));
        let (_, cmd) = core
            .stage_append(
                SessionId(1),
                RequestId(0),
                RecordKind::ModelRequest,
                alloc::vec![1],
                None,
                None,
            )
            .unwrap()
            .unwrap();
        let StorageCommand::AppendDurable {
            command_id: append_id,
            ..
        } = cmd
        else {
            panic!("expected AppendDurable");
        };
        core.complete_append(StorageCompletion::Indeterminate {
            command_id: append_id,
        })
        .unwrap();
        let StorageCommand::FenceEpoch {
            command_id: fence_id,
            new_epoch,
        } = core.begin_epoch_fence().unwrap()
        else {
            panic!("expected FenceEpoch");
        };
        assert_eq!(new_epoch, Epoch(2));

        // Append observes Epoch(2) installed by this very fence -> FencingPending MUST stay intact!
        core.complete_append(StorageCompletion::Fenced {
            command_id: append_id,
            observed_epoch: Epoch(2),
        })
        .unwrap();
        assert_eq!(
            core.ownership(),
            EpochOwnership::FencingPending {
                command_id: fence_id,
                target_epoch: Epoch(2),
            }
        );
        // Valid FenceCompletion::Installed(2) now succeeds cleanly without forcing Epoch(3).
        core.complete_epoch_fence(
            FenceCompletion::Installed {
                command_id: fence_id,
                epoch: Epoch(2),
                reconciled_retention_floor: Offset(0),
                reconciled_tail: Offset(0),
                reconciled_workspace_version: WorkspaceVersion(0),
            },
            FenceReconciliation::Records(&[]),
        )
        .unwrap();
        assert_eq!(core.ownership(), EpochOwnership::Active);
        assert_eq!(core.epoch(), Epoch(2));

        // Order 2: FenceCompletion::Installed(3) arrives BEFORE delayed append Fenced(3).
        let (_, cmd2) = core
            .stage_append(
                SessionId(1),
                RequestId(1),
                RecordKind::ModelRequest,
                alloc::vec![2],
                None,
                None,
            )
            .unwrap()
            .unwrap();
        let StorageCommand::AppendDurable {
            command_id: append_id2,
            ..
        } = cmd2
        else {
            panic!("expected AppendDurable");
        };
        core.complete_append(StorageCompletion::Indeterminate {
            command_id: append_id2,
        })
        .unwrap();
        let StorageCommand::FenceEpoch {
            command_id: fence_id2,
            new_epoch: epoch3,
        } = core.begin_epoch_fence().unwrap()
        else {
            panic!("expected FenceEpoch");
        };
        core.complete_epoch_fence(
            FenceCompletion::Installed {
                command_id: fence_id2,
                epoch: epoch3,
                reconciled_retention_floor: Offset(0),
                reconciled_tail: Offset(0),
                reconciled_workspace_version: WorkspaceVersion(0),
            },
            FenceReconciliation::Records(&[]),
        )
        .unwrap();
        assert_eq!(
            core.complete_append(StorageCompletion::Fenced {
                command_id: append_id2,
                observed_epoch: epoch3,
            }),
            Err(PartitionError::NoInflightAppend)
        );
        assert_eq!(core.ownership(), EpochOwnership::Active);

        // Order 3: delayed append observes HIGHER epoch (Epoch(5) > target Epoch(4)) while fencing
        // -> activation at Epoch(4) MUST be refused!
        let (_, cmd3) = core
            .stage_append(
                SessionId(1),
                RequestId(2),
                RecordKind::ModelRequest,
                alloc::vec![3],
                None,
                None,
            )
            .unwrap()
            .unwrap();
        let StorageCommand::AppendDurable {
            command_id: append_id3,
            ..
        } = cmd3
        else {
            panic!("expected AppendDurable");
        };
        core.complete_append(StorageCompletion::Indeterminate {
            command_id: append_id3,
        })
        .unwrap();
        let StorageCommand::FenceEpoch {
            command_id: fence_id3,
            new_epoch: epoch4,
        } = core.begin_epoch_fence().unwrap()
        else {
            panic!("expected FenceEpoch");
        };
        assert_eq!(epoch4, Epoch(4));
        core.complete_append(StorageCompletion::Fenced {
            command_id: append_id3,
            observed_epoch: Epoch(5),
        })
        .unwrap();
        assert_eq!(
            core.complete_epoch_fence(
                FenceCompletion::Installed {
                    command_id: fence_id3,
                    epoch: Epoch(4),
                    reconciled_retention_floor: Offset(0),
                    reconciled_tail: Offset(0),
                    reconciled_workspace_version: WorkspaceVersion(0),
                },
                FenceReconciliation::Records(&[]),
            ),
            Err(PartitionError::LeaderFenced {
                observed_epoch: Epoch(5),
            })
        );
        assert_eq!(
            core.ownership(),
            EpochOwnership::Fenced {
                observed_epoch: Epoch(5),
            }
        );
    }

    #[test]
    fn bounded_dedup_sessions_retire_oldest_with_monotonic_barrier() {
        let mut cfg = test_config();
        cfg.max_dedup_sessions = 2;
        let mut core = active_fresh_core(cfg, CoreIncarnation(1), Epoch(1));

        commit_record(
            &mut core,
            SessionId(10),
            RequestId(0),
            RecordKind::ModelRequest,
            None,
            None,
        );
        commit_record(
            &mut core,
            SessionId(20),
            RequestId(0),
            RecordKind::ModelRequest,
            None,
            None,
        );
        commit_record(
            &mut core,
            SessionId(30),
            RequestId(0),
            RecordKind::ModelRequest,
            None,
            None,
        );

        assert_eq!(core.metrics().dedup_session_count, 2);
        assert_eq!(core.retired_session_floor(), Some(SessionId(10)));
        assert_eq!(
            core.stage_append(
                SessionId(10),
                RequestId(0),
                RecordKind::ModelRequest,
                alloc::vec![1],
                None,
                None,
            ),
            Err(PartitionError::SessionBelowDedupFloor {
                session: SessionId(10),
                max_retired_session: SessionId(10),
            })
        );
    }

    #[test]
    fn concurrent_failover_contenders_at_same_epoch_reject_each_others_fence_completions() {
        assert_eq!(
            PartitionCore::new_fresh(test_config(), CoreIncarnation(0), Epoch(1)).unwrap_err(),
            PartitionError::ZeroCoreIncarnation
        );
        let mut initial = active_fresh_core(test_config(), CoreIncarnation(1), Epoch(1));
        commit_record(
            &mut initial,
            SessionId(1),
            RequestId(0),
            RecordKind::ModelRequest,
            None,
            None,
        );
        let snap = initial.recovery_snapshot();

        // Two contenders recover the exact same snapshot at Epoch(1) with distinct incarnations.
        let mut contender_a =
            PartitionCore::recover(test_config(), CoreIncarnation(101), snap.clone()).unwrap();
        let mut contender_b =
            PartitionCore::recover(test_config(), CoreIncarnation(202), snap).unwrap();

        let StorageCommand::FenceEpoch {
            command_id: cmd_a,
            new_epoch: target_a,
        } = contender_a.begin_epoch_fence().unwrap()
        else {
            panic!("expected FenceEpoch");
        };
        let StorageCommand::FenceEpoch {
            command_id: cmd_b,
            new_epoch: target_b,
        } = contender_b.begin_epoch_fence().unwrap()
        else {
            panic!("expected FenceEpoch");
        };
        assert_eq!(target_a, Epoch(2));
        assert_eq!(target_b, Epoch(2));
        assert_ne!(cmd_a, cmd_b);
        assert_eq!(cmd_a.incarnation, CoreIncarnation(101));
        assert_eq!(cmd_b.incarnation, CoreIncarnation(202));

        // Contender A wins Epoch(2); mis-delivering A's Installed completion to B MUST fail
        // without activating B.
        let winning_completion = FenceCompletion::Installed {
            command_id: cmd_a,
            epoch: Epoch(2),
            reconciled_retention_floor: Offset(0),
            reconciled_tail: Offset(1),
            reconciled_workspace_version: WorkspaceVersion(0),
        };
        assert_eq!(
            contender_b.complete_epoch_fence(winning_completion, FenceReconciliation::Records(&[])),
            Err(PartitionError::CompletionMismatch {
                expected_command_id: cmd_b,
                observed_command_id: cmd_a,
            })
        );
        assert!(matches!(
            contender_b.ownership(),
            EpochOwnership::FencingPending {
                command_id,
                target_epoch: Epoch(2),
            } if command_id == cmd_b
        ));

        // Delivering A's completion to A activates A exclusively, and B's Rejected completion
        // leaves B fenced at Epoch(2).
        assert_eq!(
            contender_a
                .complete_epoch_fence(winning_completion, FenceReconciliation::Records(&[]))
                .unwrap(),
            Epoch(2)
        );
        assert_eq!(contender_a.ownership(), EpochOwnership::Active);
        assert_eq!(
            contender_b.complete_epoch_fence(
                FenceCompletion::Rejected {
                    command_id: cmd_b,
                    observed_epoch: Epoch(2),
                },
                FenceReconciliation::Records(&[]),
            ),
            Err(PartitionError::LeaderFenced {
                observed_epoch: Epoch(2),
            })
        );
        assert_eq!(
            contender_b.ownership(),
            EpochOwnership::Fenced {
                observed_epoch: Epoch(2),
            }
        );
    }

    #[test]
    fn snapshot_reconciliation_rejects_regressed_dedup_eviction_or_retirement_floors() {
        let mut cfg = test_config();
        cfg.dedup_window_capacity = 2;
        cfg.max_dedup_sessions = 2;
        let mut core = active_fresh_core(cfg, CoreIncarnation(1), Epoch(1));

        // Fill Session 1 window past capacity 2 so RequestId(0) is evicted (`max_evicted = Some(0)`),
        // and retire Session 0 by adding Sessions 1, 2, 3 (`retired_session_floor = Some(SessionId(0))`).
        commit_record(
            &mut core,
            SessionId(0),
            RequestId(0),
            RecordKind::ModelRequest,
            None,
            None,
        );
        commit_record(
            &mut core,
            SessionId(1),
            RequestId(0),
            RecordKind::ModelRequest,
            None,
            None,
        );
        commit_record(
            &mut core,
            SessionId(1),
            RequestId(1),
            RecordKind::ModelRequest,
            None,
            None,
        );
        commit_record(
            &mut core,
            SessionId(1),
            RequestId(2),
            RecordKind::ModelRequest,
            None,
            None,
        );
        commit_record(
            &mut core,
            SessionId(2),
            RequestId(0),
            RecordKind::ModelRequest,
            None,
            None,
        );
        assert_eq!(
            core.check_dedup(SessionId(1), RequestId(0)),
            DedupDecision::EvictedWindowTooOld {
                max_evicted: RequestId(0),
            }
        );
        assert_eq!(core.retired_session_floor(), Some(SessionId(0)));

        let honest_snap = core.recovery_snapshot();
        let StorageCommand::FenceEpoch {
            command_id: f_cmd,
            new_epoch: f_epoch,
        } = core.begin_epoch_fence().unwrap()
        else {
            panic!("expected FenceEpoch");
        };
        let installed = FenceCompletion::Installed {
            command_id: f_cmd,
            epoch: f_epoch,
            reconciled_retention_floor: honest_snap.retention_floor,
            reconciled_tail: honest_snap.committed_offset,
            reconciled_workspace_version: honest_snap.workspace_version,
        };

        // Case 1: same-tail snapshot missing Session 1's `max_evicted` floor MUST be rejected.
        let mut missing_evicted = honest_snap.clone();
        let s1_entries = missing_evicted.dedup_sessions[&SessionId(1)]
            .entries()
            .clone();
        missing_evicted.dedup_sessions.insert(
            SessionId(1),
            DedupWindow::from_parts(2, None, s1_entries).unwrap(),
        );
        assert_eq!(
            core.complete_epoch_fence(installed, FenceReconciliation::Snapshot(missing_evicted)),
            Err(PartitionError::InvalidRecoverySnapshot)
        );

        // Case 2: same-tail snapshot dropping a known committed request (Session 1, RequestId(2))
        // back to Fresh MUST be rejected.
        let mut dropped_entry = honest_snap.clone();
        let mut partial_entries = dropped_entry.dedup_sessions[&SessionId(1)]
            .entries()
            .clone();
        partial_entries.remove(&RequestId(2));
        dropped_entry.dedup_sessions.insert(
            SessionId(1),
            DedupWindow::from_parts(2, Some(RequestId(0)), partial_entries).unwrap(),
        );
        assert_eq!(
            core.complete_epoch_fence(installed, FenceReconciliation::Snapshot(dropped_entry)),
            Err(PartitionError::InvalidRecoverySnapshot)
        );

        // Case 3: same-tail snapshot regressing `retired_session_floor` to None MUST be rejected.
        let mut regressed_retired = honest_snap.clone();
        regressed_retired.retired_session_floor = None;
        assert_eq!(
            core.complete_epoch_fence(installed, FenceReconciliation::Snapshot(regressed_retired)),
            Err(PartitionError::InvalidRecoverySnapshot)
        );

        // Honest snapshot preserving all dedup and retirement floors succeeds, and RequestId(0)
        // remains EvictedWindowTooOld (never re-admitted).
        assert_eq!(
            core.complete_epoch_fence(installed, FenceReconciliation::Snapshot(honest_snap))
                .unwrap(),
            Epoch(2)
        );
        assert_eq!(
            core.check_dedup(SessionId(1), RequestId(0)),
            DedupDecision::EvictedWindowTooOld {
                max_evicted: RequestId(0),
            }
        );
    }

    #[test]
    fn fresh_empty_partition_contenders_must_fence_exclusively_before_granting_authority() {
        use crate::storage::PartitionStorage;

        // Fresh empty partition storage starts at Epoch(0) before any leader has fenced it.
        let mut storage = InMemCheckedStorage {
            epoch: Epoch(0),
            ..InMemCheckedStorage::new(PartitionId(0))
        };
        let mut contender_a =
            PartitionCore::new_fresh(test_config(), CoreIncarnation(101), Epoch(0)).unwrap();
        let mut contender_b =
            PartitionCore::new_fresh(test_config(), CoreIncarnation(202), Epoch(0)).unwrap();

        // Neither fresh contender may acquire leases or stage appends prior to fencing!
        assert_eq!(
            contender_a.ownership(),
            EpochOwnership::Fenced {
                observed_epoch: Epoch(0),
            }
        );
        assert_eq!(
            contender_b.ownership(),
            EpochOwnership::Fenced {
                observed_epoch: Epoch(0),
            }
        );
        assert_eq!(
            contender_a.begin_acquire_lease(SessionId(1), Tick(1), 10),
            Err(PartitionError::LeaderFenced {
                observed_epoch: Epoch(0),
            })
        );
        assert_eq!(
            contender_b.stage_append(
                SessionId(2),
                RequestId(0),
                RecordKind::ModelRequest,
                alloc::vec![1],
                None,
                None,
            ),
            Err(PartitionError::LeaderFenced {
                observed_epoch: Epoch(0),
            })
        );

        // Both contenders issue distinct fence commands targeting Epoch(1).
        let StorageCommand::FenceEpoch {
            command_id: cmd_a,
            new_epoch: ep_a,
        } = contender_a.begin_epoch_fence().unwrap()
        else {
            panic!("expected FenceEpoch");
        };
        let StorageCommand::FenceEpoch {
            command_id: cmd_b,
            new_epoch: ep_b,
        } = contender_b.begin_epoch_fence().unwrap()
        else {
            panic!("expected FenceEpoch");
        };
        assert_eq!(ep_a, Epoch(1));
        assert_eq!(ep_b, Epoch(1));
        assert_ne!(cmd_a, cmd_b);

        // Storage accepts ONLY contender A's fence and rejects contender B with StaleEpoch.
        let installed = storage.fence_epoch(ep_a).unwrap();
        assert_eq!(installed, Epoch(1));
        assert_eq!(
            storage.fence_epoch(ep_b),
            Err(StorageError::StaleEpoch {
                presented: Epoch(1),
                durable: Epoch(1),
            })
        );

        // Contender A becomes exclusively Active and can grant leases and commit at Offset(0);
        // Contender B stays Fenced and cannot grant conflicting leases or stage appends.
        assert_eq!(
            contender_a
                .complete_epoch_fence(
                    FenceCompletion::Installed {
                        command_id: cmd_a,
                        epoch: installed,
                        reconciled_retention_floor: storage.retention_floor(),
                        reconciled_tail: storage.tail_offset(),
                        reconciled_workspace_version: storage.workspace_version(),
                    },
                    FenceReconciliation::Records(&[]),
                )
                .unwrap(),
            Epoch(1)
        );
        assert_eq!(
            contender_b.complete_epoch_fence(
                FenceCompletion::Rejected {
                    command_id: cmd_b,
                    observed_epoch: Epoch(1),
                },
                FenceReconciliation::Records(&[]),
            ),
            Err(PartitionError::LeaderFenced {
                observed_epoch: Epoch(1),
            })
        );
        assert!(
            contender_a
                .begin_acquire_lease(SessionId(1), Tick(1), 10)
                .is_ok()
        );
        assert_eq!(
            contender_b.begin_acquire_lease(SessionId(2), Tick(1), 10),
            Err(PartitionError::LeaderFenced {
                observed_epoch: Epoch(1),
            })
        );
    }

    #[test]
    fn zero_duration_acquire_advances_high_water_tick_before_rejecting() {
        let mut core = active_fresh_core(test_config(), CoreIncarnation(1), Epoch(1));
        let lease = grant_lease(&mut core, SessionId(1), Tick(10), 10);
        assert_eq!(lease.expires_at, Tick(20));

        // Rejected zero-duration acquisition at expiry Tick(20) MUST still advance high_water_tick to 20.
        assert_eq!(
            core.begin_acquire_lease(SessionId(2), Tick(20), 0),
            Err(PartitionError::ZeroLeaseDuration)
        );

        // Subsequent delayed append sampled at Tick(19) MUST fail with TickRegression, NOT succeed!
        assert_eq!(
            core.stage_append(
                SessionId(1),
                RequestId(0),
                RecordKind::PolicyUpdate,
                alloc::vec![1],
                Some((lease, Tick(19))),
                None,
            ),
            Err(PartitionError::TickRegression {
                observed: Tick(19),
                high_water: Tick(20),
            })
        );
    }

    #[test]
    fn compaction_checkpoint_validation_rejects_omitted_covered_request() {
        use crate::storage::PartitionStorage;

        let mut storage = InMemCheckedStorage::new(PartitionId(0));
        let rec0 = DurableLogRecord {
            partition: PartitionId(0),
            offset: Offset(0),
            epoch: Epoch(1),
            session: SessionId(1),
            request_id: RequestId(10),
            kind: RecordKind::ModelRequest,
            workspace_cas: None,
            payload: alloc::vec![0],
        };
        let rec1 = DurableLogRecord {
            partition: PartitionId(0),
            offset: Offset(1),
            epoch: Epoch(1),
            session: SessionId(1),
            request_id: RequestId(11),
            kind: RecordKind::ModelRequest,
            workspace_cas: None,
            payload: alloc::vec![1],
        };
        storage.append(Epoch(1), None, Tick(1), rec0).unwrap();
        storage.append(Epoch(1), None, Tick(1), rec1).unwrap();

        // Defective checkpoint covering offsets 0..2 that retains ONLY offset 1 (RequestId(11))
        // and omits offset 0 (RequestId(10)) with no eviction floor MUST be rejected!
        let mut defective_win = DedupWindow::new(4).unwrap();
        defective_win.record(RequestId(11), Offset(1));
        let mut defective_sessions = BTreeMap::new();
        defective_sessions.insert(SessionId(1), defective_win);
        let defective_ckpt = RecoverySnapshot {
            partition: PartitionId(0),
            epoch: Epoch(1),
            retention_floor: Offset(0),
            committed_offset: Offset(2),
            workspace_version: WorkspaceVersion(0),
            dedup_sessions: defective_sessions,
            retired_session_floor: None,
        };
        assert_eq!(
            storage.compact_below(Epoch(1), Offset(2), defective_ckpt),
            Err(StorageError::InvalidCheckpoint)
        );
        assert_eq!(storage.retention_floor(), Offset(0));

        // Complete checkpoint covering both RequestId(10) and RequestId(11) succeeds.
        let mut complete_win = DedupWindow::new(4).unwrap();
        complete_win.record(RequestId(10), Offset(0));
        complete_win.record(RequestId(11), Offset(1));
        let mut complete_sessions = BTreeMap::new();
        complete_sessions.insert(SessionId(1), complete_win);
        let complete_ckpt = RecoverySnapshot {
            partition: PartitionId(0),
            epoch: Epoch(1),
            retention_floor: Offset(0),
            committed_offset: Offset(2),
            workspace_version: WorkspaceVersion(0),
            dedup_sessions: complete_sessions,
            retired_session_floor: None,
        };
        assert_eq!(
            storage
                .compact_below(Epoch(1), Offset(2), complete_ckpt)
                .unwrap(),
            2
        );
        assert_eq!(storage.retention_floor(), Offset(2));
    }

    #[test]
    fn checked_storage_fixture_rejects_off_tail_and_overflow_appends_atomically() {
        use crate::storage::PartitionStorage;

        let mut storage = InMemCheckedStorage::new(PartitionId(0));
        let lease = LeaseToken {
            epoch: Epoch(1),
            generation: LeaseGeneration(1),
            holder: SessionId(1),
            expires_at: Tick(20),
        };
        storage.install_lease(Epoch(1), lease, Tick(1)).unwrap();

        // Mismatched partition MUST fail atomically with PartitionMismatch without mutating tail or CAS.
        let wrong_partition = DurableLogRecord {
            partition: PartitionId(9),
            offset: Offset(0),
            epoch: Epoch(1),
            session: SessionId(1),
            request_id: RequestId(0),
            kind: RecordKind::PolicyUpdate,
            workspace_cas: Some(WorkspaceCasTransition {
                expected: WorkspaceVersion(0),
                next: WorkspaceVersion(1),
            }),
            payload: alloc::vec![1],
        };
        assert_eq!(
            storage.append(Epoch(1), Some(lease), Tick(2), wrong_partition),
            Err(StorageError::PartitionMismatch {
                expected: PartitionId(0),
                observed: PartitionId(9),
            })
        );
        assert_eq!(storage.tail_offset(), Offset(0));
        assert_eq!(storage.workspace_version(), WorkspaceVersion(0));
        assert!(storage.read_range(Offset(0), 10).unwrap().is_empty());

        // Off-tail record (offset 5 when tail is 0) MUST fail with OffsetMismatch without mutation.
        let off_tail = DurableLogRecord {
            partition: PartitionId(0),
            offset: Offset(5),
            epoch: Epoch(1),
            session: SessionId(1),
            request_id: RequestId(0),
            kind: RecordKind::PolicyUpdate,
            workspace_cas: Some(WorkspaceCasTransition {
                expected: WorkspaceVersion(0),
                next: WorkspaceVersion(1),
            }),
            payload: alloc::vec![1],
        };
        assert_eq!(
            storage.append(Epoch(1), Some(lease), Tick(2), off_tail),
            Err(StorageError::OffsetMismatch {
                requested: Offset(5),
                expected: Offset(0),
            })
        );
        assert_eq!(storage.tail_offset(), Offset(0));
        assert_eq!(storage.workspace_version(), WorkspaceVersion(0));
        assert!(storage.read_range(Offset(0), 10).unwrap().is_empty());

        // Tail at u64::MAX with valid CAS MUST fail with OffsetOverflow WITHOUT advancing ws or pushing record!
        let mut max_storage = InMemCheckedStorage {
            tail: Offset(u64::MAX),
            floor: Offset(u64::MAX),
            ..InMemCheckedStorage::new(PartitionId(0))
        };
        max_storage.install_lease(Epoch(1), lease, Tick(1)).unwrap();
        let overflow_rec = DurableLogRecord {
            partition: PartitionId(0),
            offset: Offset(u64::MAX),
            epoch: Epoch(1),
            session: SessionId(1),
            request_id: RequestId(0),
            kind: RecordKind::PolicyUpdate,
            workspace_cas: Some(WorkspaceCasTransition {
                expected: WorkspaceVersion(0),
                next: WorkspaceVersion(1),
            }),
            payload: alloc::vec![1],
        };
        assert_eq!(
            max_storage.append(Epoch(1), Some(lease), Tick(2), overflow_rec),
            Err(StorageError::OffsetOverflow)
        );
        assert_eq!(max_storage.tail_offset(), Offset(u64::MAX));
        assert_eq!(max_storage.workspace_version(), WorkspaceVersion(0));
        assert!(max_storage.records.is_empty());
    }

    #[test]
    fn delayed_protected_append_is_rejected_atomically_after_lease_release_and_takeover() {
        use crate::storage::PartitionStorage;

        let mut storage = InMemCheckedStorage::new(PartitionId(0));
        let mut leader = active_fresh_core(test_config(), CoreIncarnation(1), Epoch(1));
        let lease1 = grant_lease_on_storage(&mut leader, &mut storage, SessionId(1), Tick(1), 10);

        // Stage a protected append under lease1; core refuses releasing or replacing lease1
        // while this append is still pending.
        let (_, cmd1) = leader
            .stage_append(
                SessionId(1),
                RequestId(0),
                RecordKind::PolicyUpdate,
                alloc::vec![1],
                Some((lease1, Tick(2))),
                None,
            )
            .unwrap()
            .unwrap();
        assert_eq!(
            leader.release_lease(lease1),
            Err(PartitionError::LeaseInUseByInflightAppend {
                inflight_offset: Offset(0),
            })
        );
        assert_eq!(
            leader.begin_acquire_lease(SessionId(2), Tick(12), 10),
            Err(PartitionError::LeaseInUseByInflightAppend {
                inflight_offset: Offset(0),
            })
        );

        let StorageCommand::AppendDurable {
            command_id: id1,
            expected_epoch,
            required_lease: req_lease1,
            record: rec1,
        } = cmd1
        else {
            panic!("expected AppendDurable");
        };
        // Even if Session 1's append fails/times out locally and lease1 is released and replaced
        // by Session 2 on storage, a delayed execution of Session 1's AppendDurable MUST be
        // rejected atomically by storage with LeaseRejected!
        leader
            .complete_append(StorageCompletion::Failed { command_id: id1 })
            .unwrap();
        let StorageCommand::RevokeLease {
            expected_epoch: rev_ep,
            lease: rev_lease,
        } = leader.release_lease(lease1).unwrap().unwrap()
        else {
            panic!("expected RevokeLease");
        };
        storage.revoke_lease(rev_ep, rev_lease).unwrap();
        let lease2 = grant_lease_on_storage(&mut leader, &mut storage, SessionId(2), Tick(3), 10);
        assert_eq!(storage.active_lease(), Some(lease2));

        // Delayed protected write carrying lease1 with earlier Tick(2) is rejected for tick regression;
        // even with a fresh Tick(3), revoked/superseded lease1 (or None) is rejected with LeaseRejected!
        assert_eq!(
            storage.append(expected_epoch, req_lease1, Tick(2), rec1.clone()),
            Err(StorageError::TickRegression {
                observed: Tick(2),
                high_water: Tick(3),
            })
        );
        assert_eq!(
            storage.append(expected_epoch, req_lease1, Tick(3), rec1.clone()),
            Err(StorageError::LeaseRejected)
        );
        assert_eq!(
            storage.append(expected_epoch, None, Tick(3), rec1),
            Err(StorageError::LeaseRejected)
        );
        assert_eq!(storage.tail_offset(), Offset(0));

        // Session 2's active lease2 succeeds cleanly at fresh commit Tick(4).
        let (_, cmd2) = leader
            .stage_append(
                SessionId(2),
                RequestId(0),
                RecordKind::PolicyUpdate,
                alloc::vec![2],
                Some((lease2, Tick(4))),
                None,
            )
            .unwrap()
            .unwrap();
        let StorageCommand::AppendDurable {
            command_id: id2,
            expected_epoch: ep2,
            required_lease: req_lease2,
            record: rec2,
        } = cmd2
        else {
            panic!("expected AppendDurable");
        };
        let off2 = storage
            .append(ep2, req_lease2, Tick(4), rec2.clone())
            .unwrap();
        assert_eq!(off2, Offset(0));
        leader
            .complete_append(StorageCompletion::Appended {
                command_id: id2,
                offset: off2,
                epoch: ep2,
            })
            .unwrap();

        // Stage a protected append at Tick(12) just BEFORE lease2 expires at Tick(13), then delay
        // it until commit_tick = Tick(13) WITHOUT submitting any other lease operation to storage:
        // storage validates against the fresh commit tick and MUST reject with LeaseRejected!
        let (_, cmd3) = leader
            .stage_append(
                SessionId(2),
                RequestId(1),
                RecordKind::PolicyUpdate,
                alloc::vec![3],
                Some((lease2, Tick(12))),
                None,
            )
            .unwrap()
            .unwrap();
        let StorageCommand::AppendDurable {
            expected_epoch: ep3,
            required_lease: req_lease3,
            record: rec3,
            ..
        } = cmd3
        else {
            panic!("expected AppendDurable");
        };
        assert_eq!(
            storage.append(ep3, req_lease3, Tick(13), rec3),
            Err(StorageError::LeaseRejected)
        );
        assert_eq!(storage.tail_offset(), Offset(1));
    }

    #[test]
    fn compaction_exact_replay_rejects_fabricated_floors_and_extra_dedup_entries() {
        use crate::storage::PartitionStorage;

        let mut storage = InMemCheckedStorage::new(PartitionId(0));
        let rec0 = DurableLogRecord {
            partition: PartitionId(0),
            offset: Offset(0),
            epoch: Epoch(1),
            session: SessionId(1),
            request_id: RequestId(10),
            kind: RecordKind::ModelRequest,
            workspace_cas: None,
            payload: alloc::vec![0],
        };
        storage.append(Epoch(1), None, Tick(1), rec0).unwrap();

        // Fabricated retired_session_floor = u64::MAX with empty dedup map MUST be rejected!
        let fabricated_retired = RecoverySnapshot {
            partition: PartitionId(0),
            epoch: Epoch(1),
            retention_floor: Offset(0),
            committed_offset: Offset(1),
            workspace_version: WorkspaceVersion(0),
            dedup_sessions: BTreeMap::new(),
            retired_session_floor: Some(SessionId(u64::MAX)),
        };
        assert_eq!(
            storage.compact_below(Epoch(1), Offset(1), fabricated_retired),
            Err(StorageError::InvalidCheckpoint)
        );

        // Fabricated per-session max_evicted = u64::MAX MUST be rejected!
        let mut fabricated_evicted_sessions = BTreeMap::new();
        fabricated_evicted_sessions.insert(
            SessionId(1),
            DedupWindow::from_parts(4, Some(RequestId(u64::MAX)), BTreeMap::new()).unwrap(),
        );
        let fabricated_evicted = RecoverySnapshot {
            partition: PartitionId(0),
            epoch: Epoch(1),
            retention_floor: Offset(0),
            committed_offset: Offset(1),
            workspace_version: WorkspaceVersion(0),
            dedup_sessions: fabricated_evicted_sessions,
            retired_session_floor: None,
        };
        assert_eq!(
            storage.compact_below(Epoch(1), Offset(1), fabricated_evicted),
            Err(StorageError::InvalidCheckpoint)
        );

        // Phantom extra dedup entry for uncommitted RequestId(99) MUST be rejected!
        let mut extra_win = DedupWindow::new(4).unwrap();
        extra_win.record(RequestId(10), Offset(0));
        extra_win.record(RequestId(99), Offset(1));
        let mut extra_sessions = BTreeMap::new();
        extra_sessions.insert(SessionId(1), extra_win);
        let phantom_ckpt = RecoverySnapshot {
            partition: PartitionId(0),
            epoch: Epoch(1),
            retention_floor: Offset(0),
            committed_offset: Offset(1),
            workspace_version: WorkspaceVersion(0),
            dedup_sessions: extra_sessions,
            retired_session_floor: None,
        };
        assert_eq!(
            storage.compact_below(Epoch(1), Offset(1), phantom_ckpt),
            Err(StorageError::InvalidCheckpoint)
        );

        // Wrong dedup window capacity (8 instead of storage's 4) MUST be rejected!
        let mut wrong_cap_win = DedupWindow::new(8).unwrap();
        wrong_cap_win.record(RequestId(10), Offset(0));
        let mut wrong_cap_sessions = BTreeMap::new();
        wrong_cap_sessions.insert(SessionId(1), wrong_cap_win);
        let wrong_cap_ckpt = RecoverySnapshot {
            partition: PartitionId(0),
            epoch: Epoch(1),
            retention_floor: Offset(0),
            committed_offset: Offset(1),
            workspace_version: WorkspaceVersion(0),
            dedup_sessions: wrong_cap_sessions,
            retired_session_floor: None,
        };
        assert_eq!(
            storage.compact_below(Epoch(1), Offset(1), wrong_cap_ckpt),
            Err(StorageError::InvalidCheckpoint)
        );
        assert_eq!(storage.retention_floor(), Offset(0));
    }

    #[test]
    fn retired_session_cannot_acquire_or_activate_lease_and_empty_dedup_window_snapshot_is_rejected()
     {
        let cfg = PartitionConfig {
            max_dedup_sessions: 1,
            dedup_window_capacity: 4,
            ..test_config()
        };
        let mut core = active_fresh_core(cfg, CoreIncarnation(1), Epoch(1));

        // Start a pending lease install for SessionId(1), then retire SessionId(1) via an
        // unprotected append for SessionId(2) before Installed completes.
        let (lease1, cmd1) = core.begin_acquire_lease(SessionId(1), Tick(1), 50).unwrap();
        let StorageCommand::InstallLease {
            command_id: lease_cmd_id,
            ..
        } = cmd1
        else {
            panic!("expected InstallLease");
        };
        commit_record(
            &mut core,
            SessionId(1),
            RequestId(1),
            RecordKind::ModelRequest,
            None,
            None,
        );
        commit_record(
            &mut core,
            SessionId(2),
            RequestId(1),
            RecordKind::ModelRequest,
            None,
            None,
        );
        // SessionId(1) is now retired: completing its pending install MUST fail without activating it.
        assert_eq!(
            core.complete_lease_acquire(LeaseCompletion::Installed {
                command_id: lease_cmd_id,
                lease: lease1,
            }),
            Err(PartitionError::SessionBelowDedupFloor {
                session: SessionId(1),
                max_retired_session: SessionId(1),
            })
        );
        // Fresh acquisition for retired SessionId(1) is rejected upfront.
        assert_eq!(
            core.begin_acquire_lease(SessionId(1), Tick(2), 50),
            Err(PartitionError::SessionBelowDedupFloor {
                session: SessionId(1),
                max_retired_session: SessionId(1),
            })
        );

        // Loaded snapshot containing an empty DedupWindow (no entries, no eviction floor) must be rejected
        // by both PartitionCore::recover and RecoverySnapshot::replay_tail.
        let mut bad_sessions = BTreeMap::new();
        bad_sessions.insert(SessionId(2), DedupWindow::new(4).unwrap());
        let bad_snap = RecoverySnapshot {
            partition: PartitionId(0),
            epoch: Epoch(1),
            retention_floor: Offset(0),
            committed_offset: Offset(2),
            workspace_version: WorkspaceVersion(0),
            dedup_sessions: bad_sessions,
            retired_session_floor: Some(SessionId(1)),
        };
        assert_eq!(
            PartitionCore::recover(cfg, CoreIncarnation(2), bad_snap.clone()).unwrap_err(),
            PartitionError::InvalidRecoverySnapshot
        );
        assert_eq!(
            bad_snap
                .replay_tail(Epoch(1), Offset(0), &[], 4, 1)
                .unwrap_err(),
            PartitionError::InvalidRecoverySnapshot
        );
    }

    proptest! {
        #[test]
        fn hysteresis_never_flips_on_single_step_inside_band(
            low in 0u64..50,
            width in 1u64..50,
            start_live in any::<bool>(),
        ) {
            let wm = HysteresisWatermarks::new(low, low + width).unwrap();
            let mode = if start_live { DeliveryMode::LivePush } else { DeliveryMode::ColdReplay };
            if width >= 2 {
                let mid = low + 1;
                prop_assert_eq!(wm.transition(mode, mid), mode);
            }
            let entered = wm.transition(DeliveryMode::LivePush, low + width);
            prop_assert_eq!(entered, DeliveryMode::ColdReplay);
            if width >= 2 {
                prop_assert_eq!(wm.transition(entered, low + width - 1), DeliveryMode::ColdReplay);
            }
        }

        #[test]
        fn dedup_never_silently_readmits_any_previously_recorded_id(
            cap in 1usize..8,
            ids in proptest::collection::vec(0u64..32, 1..40),
        ) {
            let mut win = DedupWindow::new(cap).unwrap();
            let mut seen = alloc::collections::BTreeSet::new();
            for (idx, raw) in ids.into_iter().enumerate() {
                let id = RequestId(raw);
                let decision = win.check(id);
                if seen.contains(&id) {
                    prop_assert_ne!(decision, DedupDecision::Fresh);
                }
                if decision == DedupDecision::Fresh {
                    win.record(id, Offset(idx as u64));
                    seen.insert(id);
                }
            }
        }
    }
}
