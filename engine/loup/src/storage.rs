//! Storage-agnostic command-completion protocol and partition storage contract.
//!
//! Models the five storage axioms required for crash-safe resumption:
//! - `(S1)` total durable prefix (`0..committed_offset` readable without holes);
//! - `(S2)` append monotonicity (offsets never shrink or overwrite);
//! - `(S3')` durable monotonic epoch fencing (epoch survives crash/restart);
//! - `(S4)` atomic durable commit (all-or-nothing record visibility);
//! - `(S5)` read-after-durable-write visibility (cold replay immediately sees committed records).

use alloc::vec::Vec;
use core::fmt;

use crate::ids::{
    CommandId, Epoch, LeaseToken, Offset, PartitionId, RequestId, SessionId, Tick, WorkspaceVersion,
};
use crate::partition::RecoverySnapshot;

/// Semantic tag for records persisted in a partition log.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RecordKind {
    /// Routed model ingress request envelope.
    ModelRequest,
    /// Routed model response or final chunk summary.
    ModelResponse,
    /// Executor (`lupe`) tool or island invocation receipt.
    ExecutionReceipt,
    /// RLVR verifier verdict and episode artifact.
    EpisodeRecord,
    /// Optimizer (`lupo`) policy update proposal or promotion.
    PolicyUpdate,
    /// Autopilot (`loopem`) state transition or halt record.
    AutopilotEvent,
}

impl RecordKind {
    /// Returns `true` for protected partition mutations that require an active session-bound lease.
    pub const fn requires_lease(self) -> bool {
        matches!(self, Self::PolicyUpdate | Self::AutopilotEvent)
    }
}

/// Durable whole-workspace CAS transition persisted atomically with a log record.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WorkspaceCasTransition {
    /// Expected current durable workspace version prior to commit.
    pub expected: WorkspaceVersion,
    /// Next durable workspace version committed atomically with this record (`expected + 1`).
    pub next: WorkspaceVersion,
}

/// Immutable durable record stored in a partition log.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DurableLogRecord {
    /// Partition holding this record.
    pub partition: PartitionId,
    /// Zero-based sequential offset assigned on commit.
    pub offset: Offset,
    /// Fencing epoch under which this record was durably committed.
    pub epoch: Epoch,
    /// Originating session identifier.
    pub session: SessionId,
    /// Per-session idempotency request identifier.
    pub request_id: RequestId,
    /// High-level semantic category of the payload.
    pub kind: RecordKind,
    /// Optional whole-workspace CAS transition checked and persisted atomically with this record.
    pub workspace_cas: Option<WorkspaceCasTransition>,
    /// Opaque serialized payload bytes (caller chooses JSON, CBOR, or binary framing).
    pub payload: Vec<u8>,
}

/// Pure storage command emitted by [`crate::partition::PartitionCore`].
///
/// The core never performs I/O directly; the outer runtime executes the command
/// and feeds back a completion token once durable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StorageCommand {
    /// Durably persist `record` iff `record.partition == storage.partition()`, durable epoch
    /// equals `expected_epoch`, next offset equals `record.offset`, any `record.workspace_cas`
    /// matches, and (when protected or `required_lease` is `Some`) `required_lease` matches
    /// storage's active non-expired lease grant at a fresh trusted commit tick sampled atomically.
    AppendDurable {
        /// Unique identifier echoed back on [`StorageCompletion`].
        command_id: CommandId,
        /// Fencing epoch required for this append to succeed.
        expected_epoch: Epoch,
        /// Required lease grant validated atomically by storage against a fresh commit tick.
        /// Mandatory for `PolicyUpdate`, `AutopilotEvent`, and CAS-checked appends.
        required_lease: Option<LeaseToken>,
        /// Record to commit atomically at `record.offset`.
        record: DurableLogRecord,
    },
    /// Durably install a monotonic-generation lease grant on storage iff `expected_epoch ==
    /// durable_epoch()`, `now_tick >= lease_high_water_tick`, and no active non-expired lease
    /// belongs to another session.
    InstallLease {
        /// Unique identifier echoed back on [`LeaseCompletion`].
        command_id: CommandId,
        /// Fencing epoch required for this lease installation to succeed.
        expected_epoch: Epoch,
        /// Lease token to install on storage.
        lease: LeaseToken,
        /// Monotonic tick at which the lease is being granted.
        now_tick: Tick,
    },
    /// Durably revoke `lease` on storage (advancing the epoch's highest seen generation so a
    /// delayed `InstallLease` for the same generation can never resurrect it).
    RevokeLease {
        /// Epoch under which the lease was issued.
        expected_epoch: Epoch,
        /// Exact lease token to revoke.
        lease: LeaseToken,
    },
    /// Durably advance the partition's fencing epoch to `new_epoch` (`new_epoch > current`),
    /// atomically clearing any prior epoch's active lease on storage.
    FenceEpoch {
        /// Unique identifier echoed back on [`FenceCompletion`].
        command_id: CommandId,
        /// New strictly greater durable epoch.
        new_epoch: Epoch,
    },
    /// Durably persist `checkpoint` (verified by exact dedup & CAS replay) BEFORE reclaiming
    /// closed segments strictly below `up_to_offset`, iff storage durable epoch still equals
    /// `expected_epoch`.
    CompactBelow {
        /// Unique identifier echoed back on [`CompactionCompletion`].
        command_id: CommandId,
        /// Fencing epoch required for this compaction to execute.
        expected_epoch: Epoch,
        /// Exclusive compaction upper bound.
        up_to_offset: Offset,
        /// Authoritative durable checkpoint that storage must validate and persist before reclaiming.
        checkpoint: RecoverySnapshot,
    },
}

/// Completion token delivered back to [`crate::partition::PartitionCore`] after an append command.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StorageCompletion {
    /// Durable append succeeded at `offset` under `epoch`.
    Appended {
        /// Identifier of the staged append command.
        command_id: CommandId,
        /// Committed record offset.
        offset: Offset,
        /// Epoch under which commit succeeded.
        epoch: Epoch,
    },
    /// Durable append was fenced by a higher epoch on storage.
    Fenced {
        /// Identifier of the staged append command.
        command_id: CommandId,
        /// Higher epoch observed on durable storage.
        observed_epoch: Epoch,
    },
    /// Storage confirmed the append did NOT commit (safe to retry at the same offset).
    Failed {
        /// Identifier of the staged append command.
        command_id: CommandId,
    },
    /// Append timed out or lost its acknowledgement with unknown commit status.
    ///
    /// Suspends further appends until a durable fence-and-reconcile establishes whether the
    /// record committed on storage.
    Indeterminate {
        /// Identifier of the staged append command.
        command_id: CommandId,
    },
}

impl StorageCompletion {
    /// Returns the command identifier carried by this completion.
    pub const fn command_id(self) -> CommandId {
        match self {
            Self::Appended { command_id, .. }
            | Self::Fenced { command_id, .. }
            | Self::Failed { command_id }
            | Self::Indeterminate { command_id } => command_id,
        }
    }
}

/// Completion token delivered back to [`crate::partition::PartitionCore`] after a [`StorageCommand::FenceEpoch`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FenceCompletion {
    /// Storage durably installed `epoch` and reported its authoritative retention floor,
    /// committed tail offset, and durable workspace CAS version.
    Installed {
        /// Identifier of the pending fence command.
        command_id: CommandId,
        /// Newly installed durable epoch.
        epoch: Epoch,
        /// Authoritative durable retention floor observed on storage after the fence succeeded.
        reconciled_retention_floor: Offset,
        /// Durable tail offset observed on storage after the fence succeeded.
        reconciled_tail: Offset,
        /// Durable workspace CAS version observed on storage (`>=` local version).
        reconciled_workspace_version: WorkspaceVersion,
    },
    /// Storage rejected the fence because a higher or equal epoch was already durable.
    Rejected {
        /// Identifier of the pending fence command.
        command_id: CommandId,
        /// Current durable epoch observed on storage.
        observed_epoch: Epoch,
    },
    /// Fence I/O failed without confirmation from storage.
    Failed {
        /// Identifier of the pending fence command.
        command_id: CommandId,
    },
}

impl FenceCompletion {
    /// Returns the command identifier carried by this fence completion.
    pub const fn command_id(self) -> CommandId {
        match self {
            Self::Installed { command_id, .. }
            | Self::Rejected { command_id, .. }
            | Self::Failed { command_id } => command_id,
        }
    }
}

/// Completion token delivered back to [`crate::partition::PartitionCore`] after a [`StorageCommand::CompactBelow`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompactionCompletion {
    /// Storage completed compaction and advanced its durable retention floor to `new_floor`.
    Compacted {
        /// Identifier of the pending compaction command.
        command_id: CommandId,
        /// New durable retention floor (`<=` requested cutoff).
        new_floor: Offset,
    },
    /// Storage rejected compaction because leadership moved to a higher epoch.
    Fenced {
        /// Identifier of the pending compaction command.
        command_id: CommandId,
        /// Higher durable epoch observed on storage.
        observed_epoch: Epoch,
    },
    /// Storage compaction failed without advancing the retention floor.
    Failed {
        /// Identifier of the pending compaction command.
        command_id: CommandId,
    },
    /// Compaction timed out or lost its acknowledgement with unknown reclamation status.
    ///
    /// Keeps the read barrier raised at `up_to_offset` and blocks further compactions until a
    /// durable epoch fence reconciles storage's authoritative retention floor.
    Indeterminate {
        /// Identifier of the pending compaction command.
        command_id: CommandId,
    },
}

impl CompactionCompletion {
    /// Returns the command identifier carried by this compaction completion.
    pub const fn command_id(self) -> CommandId {
        match self {
            Self::Compacted { command_id, .. }
            | Self::Fenced { command_id, .. }
            | Self::Failed { command_id }
            | Self::Indeterminate { command_id } => command_id,
        }
    }
}

/// Completion token delivered back to [`crate::partition::PartitionCore`] after
/// [`StorageCommand::InstallLease`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeaseCompletion {
    /// Storage durably installed `lease` under its epoch and generation.
    Installed {
        /// Identifier of the pending lease install command.
        command_id: CommandId,
        /// Confirmed durable lease token.
        lease: LeaseToken,
    },
    /// Storage rejected lease installation because leadership moved to a higher epoch.
    Fenced {
        /// Identifier of the pending lease install command.
        command_id: CommandId,
        /// Higher durable epoch observed on storage.
        observed_epoch: Epoch,
    },
    /// Storage definitively rejected lease installation without activating the lease.
    Failed {
        /// Identifier of the pending lease install command.
        command_id: CommandId,
    },
    /// Lease installation timed out or lost its acknowledgement with unknown storage outcome.
    Indeterminate {
        /// Identifier of the pending lease install command.
        command_id: CommandId,
    },
}

impl LeaseCompletion {
    /// Returns the command identifier carried by this lease completion.
    pub const fn command_id(self) -> CommandId {
        match self {
            Self::Installed { command_id, .. }
            | Self::Fenced { command_id, .. }
            | Self::Failed { command_id }
            | Self::Indeterminate { command_id } => command_id,
        }
    }
}

/// Typed storage contract failures.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StorageError {
    /// Record targeted a different partition than the storage backend owns.
    PartitionMismatch {
        /// Partition owned by this storage backend.
        expected: PartitionId,
        /// Partition carried by the incoming record.
        observed: PartitionId,
    },
    /// Write carried a stale epoch behind durable storage (`(S3')`).
    StaleEpoch {
        /// Epoch presented by the writer.
        presented: Epoch,
        /// Current durable epoch on storage.
        durable: Epoch,
    },
    /// Append attempted at an offset different from the current durable tail (`(S2)`).
    OffsetMismatch {
        /// Offset requested by the writer.
        requested: Offset,
        /// Current durable tail offset.
        expected: Offset,
    },
    /// Requested read offset falls below the compacted retention floor.
    Compacted {
        /// Requested offset.
        requested: Offset,
        /// Lowest retained offset.
        floor: Offset,
    },
    /// Payload exceeded configured maximum record size.
    PayloadTooLarge {
        /// Payload length in bytes.
        len: usize,
        /// Configured ceiling in bytes.
        max_bytes: usize,
    },
    /// Durable workspace CAS check failed during atomic append.
    WorkspaceVersionConflict {
        /// Workspace version expected by the record's CAS transition.
        expected: WorkspaceVersion,
        /// Current durable workspace version stored on the backend.
        actual: WorkspaceVersion,
    },
    /// Protected append or lease operation failed atomic durable lease validation on storage.
    LeaseRejected,
    /// Supplied monotonic tick regressed behind storage's observed high-water tick.
    TickRegression {
        /// Earlier tick sample presented to storage.
        observed: Tick,
        /// Greatest monotonic tick previously observed by storage.
        high_water: Tick,
    },
    /// Compaction checkpoint was missing, stale, or failed exact replay verification.
    InvalidCheckpoint,
    /// Next sequential offset would overflow `u64::MAX`.
    OffsetOverflow,
    /// Underlying storage I/O or durability sync failed without committing.
    IoFailure,
}

impl fmt::Display for StorageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::PartitionMismatch { expected, observed } => write!(
                f,
                "storage partition mismatch: backend owns {expected}, record belongs to {observed}"
            ),
            Self::StaleEpoch { presented, durable } => write!(
                f,
                "fenced stale epoch {presented}; durable epoch is {durable}"
            ),
            Self::OffsetMismatch {
                requested,
                expected,
            } => write!(
                f,
                "append offset mismatch: requested {requested}, expected {expected}"
            ),
            Self::Compacted { requested, floor } => {
                write!(
                    f,
                    "offset {requested} already compacted below floor {floor}"
                )
            }
            Self::PayloadTooLarge { len, max_bytes } => {
                write!(f, "record payload size {len} exceeds limit {max_bytes}")
            }
            Self::WorkspaceVersionConflict { expected, actual } => write!(
                f,
                "durable workspace CAS conflict: expected {expected}, actual {actual}"
            ),
            Self::LeaseRejected => {
                f.write_str("storage rejected missing, revoked, superseded, or expired lease")
            }
            Self::TickRegression {
                observed,
                high_water,
            } => write!(
                f,
                "storage monotonic tick regressed: observed {observed} < high-water {high_water}"
            ),
            Self::InvalidCheckpoint => f.write_str(
                "compaction checkpoint failed exact epoch, offset, CAS, or dedup replay validation",
            ),
            Self::OffsetOverflow => f.write_str("partition log offset overflowed u64::MAX"),
            Self::IoFailure => f.write_str("underlying storage I/O or durability sync failed"),
        }
    }
}

impl core::error::Error for StorageError {}

/// Synchronous deterministic storage seam for testing and embedded verification.
///
/// Implementations must uphold storage axioms `(S1)` through `(S5)` plus atomic partition- and
/// lease-guarded protected appends, owned snapshot reads (`read_range`), and exact-replay
/// compaction checkpoints.
pub trait PartitionStorage {
    /// Partition identifier owned by this storage backend.
    fn partition(&self) -> PartitionId;

    /// Durable monotonic fencing epoch (`(S3')`).
    fn durable_epoch(&self) -> Epoch;

    /// Next sequential offset to be assigned (`(S1)`, `(S2)`).
    fn tail_offset(&self) -> Offset;

    /// Lowest retained offset still readable.
    fn retention_floor(&self) -> Offset;

    /// Current durable whole-workspace CAS version persisted alongside this partition.
    fn workspace_version(&self) -> WorkspaceVersion;

    /// Latest durable [`RecoverySnapshot`] persisted prior to segment reclamation, if any.
    fn durable_checkpoint(&self) -> Option<RecoverySnapshot>;

    /// Currently active durable lease grant on storage, if any.
    fn active_lease(&self) -> Option<LeaseToken>;

    /// Greatest monotonic tick observed by storage's lease authority tracker.
    fn lease_high_water_tick(&self) -> Tick;

    /// Atomically installs `lease` under `expected_epoch` at trusted monotonic `now_tick`.
    fn install_lease(
        &mut self,
        expected_epoch: Epoch,
        lease: LeaseToken,
        now_tick: Tick,
    ) -> Result<(), StorageError>;

    /// Atomically revokes `lease` under `expected_epoch` and prevents its generation from being
    /// re-installed by delayed commands.
    fn revoke_lease(
        &mut self,
        expected_epoch: Epoch,
        lease: LeaseToken,
    ) -> Result<(), StorageError>;

    /// Durably advances the fencing epoch if `new_epoch > durable_epoch()`, clearing any
    /// prior epoch's active lease atomically.
    fn fence_epoch(&mut self, new_epoch: Epoch) -> Result<Epoch, StorageError>;

    /// Atomically appends `record` iff `record.partition == self.partition()`, epoch and offset
    /// match, any `record.workspace_cas` matches, and (for protected/CAS writes or whenever
    /// supplied) `required_lease` is active and unexpired at fresh trusted `commit_tick`
    /// (`(S2)`, `(S3')`, `(S4)`).
    fn append(
        &mut self,
        expected_epoch: Epoch,
        required_lease: Option<LeaseToken>,
        commit_tick: Tick,
        record: DurableLogRecord,
    ) -> Result<Offset, StorageError>;

    /// Returns owned snapshots of up to `max_records` starting at `from_offset`, immediately
    /// reflecting all durably appended records (`(S5)`).
    ///
    /// Because returned records are owned values, subsequent segment compaction never invalidates
    /// already-returned reads; reads targeting offsets `< retention_floor()` return
    /// [`StorageError::Compacted`].
    fn read_range(
        &self,
        from_offset: Offset,
        max_records: usize,
    ) -> Result<Vec<DurableLogRecord>, StorageError>;

    /// Durably validates (via exact replay) and persists `checkpoint` BEFORE reclaiming records
    /// strictly below `up_to_offset`, iff `expected_epoch == durable_epoch()`.
    fn compact_below(
        &mut self,
        expected_epoch: Epoch,
        up_to_offset: Offset,
        checkpoint: RecoverySnapshot,
    ) -> Result<usize, StorageError>;
}
