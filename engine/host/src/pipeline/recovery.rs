//! Crash-recovery snapshot reconstruction, leadership fencing, and WAL rehydration helpers.

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::Write;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

use loup::{
    ChatResponse, CoreIncarnation, DedupWindow, DurableLogRecord, Epoch, FenceCompletion,
    FenceReconciliation, Offset, PartitionConfig, PartitionCore, PartitionError, PartitionId,
    PartitionStorage, PolicyVersion, RecoverySnapshot, RoutingPolicy, SessionId, StorageCommand,
    StorageError, WorkspaceVersion,
};
use lupo::{OptimizerConfig, evaluate_episode_groups};
use sha2::{Digest, Sha256};

use super::core::checked_range_len;
use super::{
    GatewayConfig, PipelineError, PolicyHistoryRecord, PolicyRouteSnapshot, WalReplayGroupSummary,
    WalReplayReport,
};
use crate::episode_frame::{self, CommittedEpisode};
use crate::storage::{AsyncPartitionStorage, FilePartitionStorage};

/// Filename inside a `FilePartitionStorage` directory storing hash-chained promoted policies.
pub(super) const POLICY_HISTORY_FILE_NAME: &str = "policy.history.jsonl";

/// Genesis hash anchoring the first entry of `policy.history.jsonl`.
pub(super) const POLICY_HISTORY_GENESIS_SHA256: &str =
    "0000000000000000000000000000000000000000000000000000000000000000";

static NEXT_INCARNATION_SEQ: AtomicU64 = AtomicU64::new(1);

pub(super) fn mint_core_incarnation() -> CoreIncarnation {
    let seq = NEXT_INCARNATION_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = u64::from(std::process::id());
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos() as u64)
        .unwrap_or(0);
    let process_tag = (pid.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ nanos) & 0xFFFF_FFFF;
    let raw = (process_tag << 32) | (seq & 0xFFFF_FFFF);
    CoreIncarnation(if raw == 0 { 1 } else { raw })
}

/// First offset and length of the newest `max_episodes` retained records.
///
/// Every committed record is an episode frame, so this window covers every episode the cache
/// could hold; older frames would be evicted on insertion anyway.
pub(super) fn rehydration_window(
    retention_floor: Offset,
    tail: Offset,
    max_episodes: usize,
) -> (Offset, u64) {
    let retained = tail.get().saturating_sub(retention_floor.get());
    let count = retained.min(u64::try_from(max_episodes.max(1)).unwrap_or(u64::MAX));
    (Offset(tail.get() - count), count)
}

pub(super) fn read_rehydration_window<S: PartitionStorage>(
    storage: &S,
    max_episodes: usize,
) -> Result<Vec<DurableLogRecord>, PipelineError> {
    let (mut from, count) = rehydration_window(
        storage.retention_floor(),
        storage.tail_offset(),
        max_episodes,
    );
    let end = from.get() + count;
    let mut records = Vec::new();
    while from.get() < end {
        let batch = storage.read_range(
            from,
            usize::try_from(end - from.get()).unwrap_or(usize::MAX),
        )?;
        let Some(last) = batch.last() else { break };
        from = Offset(last.offset.get() + 1);
        records.extend(batch);
    }
    Ok(records)
}

pub(super) async fn read_rehydration_window_async(
    storage: &dyn AsyncPartitionStorage,
    max_episodes: usize,
) -> Result<Vec<DurableLogRecord>, PipelineError> {
    let (mut from, count) = rehydration_window(
        storage.retention_floor().await?,
        storage.tail_offset().await?,
        max_episodes,
    );
    let end = from.get() + count;
    let mut records = Vec::new();
    while from.get() < end {
        let batch = storage
            .read_range(
                from,
                usize::try_from(end - from.get()).unwrap_or(usize::MAX),
            )
            .await?;
        let Some(last) = batch.last() else { break };
        from = Offset(last.offset.get() + 1);
        records.extend(batch);
    }
    Ok(records)
}

/// Reads the complete contiguous log range `[from, to)` from a synchronous [`PartitionStorage`],
/// looping across short/paginated reads and failing closed if the backend makes no forward progress.
pub(super) fn read_range_complete_sync<S: PartitionStorage>(
    storage: &S,
    from: Offset,
    to: Offset,
) -> Result<Vec<DurableLogRecord>, PipelineError> {
    let total = checked_range_len(from, to)?;
    if total == 0 {
        return Ok(Vec::new());
    }
    let mut records = Vec::with_capacity(total.min(4096));
    let mut cursor = from;
    while cursor < to {
        let remaining = checked_range_len(cursor, to)?;
        let chunk = storage.read_range(cursor, remaining)?;
        if chunk.is_empty() {
            return Err(PipelineError::Storage(StorageError::IoFailure));
        }
        let mut next_cursor = cursor;
        for record in chunk {
            if record.offset >= to {
                break;
            }
            if record.offset != next_cursor {
                return Err(PipelineError::Storage(StorageError::IoFailure));
            }
            next_cursor = record
                .offset
                .checked_next()
                .ok_or(PipelineError::Storage(StorageError::OffsetOverflow))?;
            records.push(record);
        }
        if next_cursor == cursor {
            return Err(PipelineError::Storage(StorageError::IoFailure));
        }
        cursor = next_cursor;
    }
    Ok(records)
}

/// Reads the complete contiguous log range `[from, to)` from an [`AsyncPartitionStorage`],
/// looping across short/paginated reads and failing closed if the backend makes no forward progress.
pub(super) async fn read_range_complete_async(
    storage: &dyn AsyncPartitionStorage,
    from: Offset,
    to: Offset,
) -> Result<Vec<DurableLogRecord>, PipelineError> {
    let total = checked_range_len(from, to)?;
    if total == 0 {
        return Ok(Vec::new());
    }
    let mut records = Vec::with_capacity(total.min(4096));
    let mut cursor = from;
    while cursor < to {
        let remaining = checked_range_len(cursor, to)?;
        let chunk = storage.read_range(cursor, remaining).await?;
        if chunk.is_empty() {
            return Err(PipelineError::Storage(StorageError::IoFailure));
        }
        let mut next_cursor = cursor;
        for record in chunk {
            if record.offset >= to {
                break;
            }
            if record.offset != next_cursor {
                return Err(PipelineError::Storage(StorageError::IoFailure));
            }
            next_cursor = record
                .offset
                .checked_next()
                .ok_or(PipelineError::Storage(StorageError::OffsetOverflow))?;
            records.push(record);
        }
        if next_cursor == cursor {
            return Err(PipelineError::Storage(StorageError::IoFailure));
        }
        cursor = next_cursor;
    }
    Ok(records)
}

pub(super) fn recover_and_fence_sync<S: PartitionStorage>(
    config: &GatewayConfig,
    storage: &mut S,
    compacted_session_floor: Option<SessionId>,
) -> Result<PartitionCore, PipelineError> {
    let durable_epoch = storage.durable_epoch();
    let retention_floor = storage.retention_floor();
    let tail_offset = storage.tail_offset();
    let workspace_version = storage.workspace_version();
    let durable_checkpoint = storage.durable_checkpoint();
    let is_empty = tail_offset == Offset(0)
        && retention_floor == Offset(0)
        && workspace_version == WorkspaceVersion(0)
        && durable_checkpoint.is_none();
    let incarnation = config
        .core_incarnation
        .unwrap_or_else(mint_core_incarnation);
    let mut core = if is_empty {
        PartitionCore::new_fresh(config.partition, incarnation, durable_epoch)?
    } else {
        let snapshot = if let Some(ckpt) = durable_checkpoint {
            let tail_records =
                read_range_complete_sync(storage, ckpt.committed_offset, tail_offset)?;
            ckpt.replay_tail(
                durable_epoch,
                retention_floor,
                &tail_records,
                config.partition.dedup_window_capacity,
                config.partition.max_dedup_sessions,
            )?
        } else {
            let records = read_range_complete_sync(storage, retention_floor, tail_offset)?;
            build_recovery_snapshot(
                config.partition.partition,
                durable_epoch,
                retention_floor,
                tail_offset,
                workspace_version,
                compacted_session_floor,
                &records,
                config.partition.dedup_window_capacity,
                config.partition.max_dedup_sessions,
            )?
        };
        PartitionCore::recover(config.partition, incarnation, snapshot)?
    };
    let StorageCommand::FenceEpoch {
        command_id,
        new_epoch,
    } = core.begin_epoch_fence()?
    else {
        unreachable!("begin_epoch_fence always emits FenceEpoch");
    };
    match storage.fence_epoch(new_epoch) {
        Ok(installed_epoch) => {
            let reconciled_floor = storage.retention_floor();
            let reconciled_tail = storage.tail_offset();
            let reconciled_ws = storage.workspace_version();
            if reconciled_floor.get() > core.committed_offset().get() {
                let snap = if let Some(ckpt) = storage.durable_checkpoint() {
                    let tail_records =
                        read_range_complete_sync(storage, ckpt.committed_offset, reconciled_tail)?;
                    ckpt.replay_tail(
                        installed_epoch,
                        reconciled_floor,
                        &tail_records,
                        config.partition.dedup_window_capacity,
                        config.partition.max_dedup_sessions,
                    )?
                } else {
                    let records =
                        read_range_complete_sync(storage, reconciled_floor, reconciled_tail)?;
                    build_recovery_snapshot(
                        config.partition.partition,
                        installed_epoch,
                        reconciled_floor,
                        reconciled_tail,
                        reconciled_ws,
                        compacted_session_floor,
                        &records,
                        config.partition.dedup_window_capacity,
                        config.partition.max_dedup_sessions,
                    )?
                };
                core.complete_epoch_fence(
                    FenceCompletion::Installed {
                        command_id,
                        epoch: installed_epoch,
                        reconciled_retention_floor: reconciled_floor,
                        reconciled_tail,
                        reconciled_workspace_version: reconciled_ws,
                    },
                    FenceReconciliation::Snapshot(snap),
                )?;
            } else {
                let gap_records =
                    read_range_complete_sync(storage, core.committed_offset(), reconciled_tail)?;
                core.complete_epoch_fence(
                    FenceCompletion::Installed {
                        command_id,
                        epoch: installed_epoch,
                        reconciled_retention_floor: reconciled_floor,
                        reconciled_tail,
                        reconciled_workspace_version: reconciled_ws,
                    },
                    FenceReconciliation::Records(&gap_records),
                )?;
            }
            Ok(core)
        }
        Err(StorageError::StaleEpoch { durable, .. }) => {
            let _ = core.complete_epoch_fence(
                FenceCompletion::Rejected {
                    command_id,
                    observed_epoch: durable,
                },
                FenceReconciliation::Records(&[]),
            );
            Err(PipelineError::Storage(StorageError::StaleEpoch {
                presented: new_epoch,
                durable,
            }))
        }
        Err(err) => {
            let _ = core.complete_epoch_fence(
                FenceCompletion::Failed { command_id },
                FenceReconciliation::Records(&[]),
            );
            Err(PipelineError::Storage(err))
        }
    }
}

/// Cancellation- and early-error-safe guard for `PartitionCore::begin_epoch_fence`.
///
/// If dropped while `FencingPending` (because the recovery future was cancelled or a
/// post-fence storage metadata/read call failed), settles the pending fence via
/// `FenceCompletion::Rejected` with `potentially_installed_epoch` so the core leaves
/// `FencingPending` and advances `highest_observed_epoch`, allowing the next recovery
/// attempt to fence strictly higher without getting stuck in `FencePending`.
struct PendingFenceDropGuard<'a> {
    core: Option<&'a mut PartitionCore>,
    command_id: loup::CommandId,
    potentially_installed_epoch: Epoch,
}

impl<'a> PendingFenceDropGuard<'a> {
    fn disarm(mut self) -> &'a mut PartitionCore {
        self.core
            .take()
            .expect("pending fence guard still owns PartitionCore")
    }
}

impl Drop for PendingFenceDropGuard<'_> {
    fn drop(&mut self) {
        if let Some(core) = self.core.take() {
            let _ = core.complete_epoch_fence(
                FenceCompletion::Rejected {
                    command_id: self.command_id,
                    observed_epoch: self.potentially_installed_epoch,
                },
                FenceReconciliation::Records(&[]),
            );
        }
    }
}

pub(super) async fn fence_and_reconcile_async(
    core: &mut PartitionCore,
    storage: &dyn AsyncPartitionStorage,
    partition_cfg: &PartitionConfig,
) -> Result<Epoch, PipelineError> {
    let committed_before_fence = core.committed_offset();
    let StorageCommand::FenceEpoch {
        command_id,
        new_epoch,
    } = core.begin_epoch_fence()?
    else {
        unreachable!("begin_epoch_fence always emits FenceEpoch");
    };
    let mut pending_fence = PendingFenceDropGuard {
        core: Some(core),
        command_id,
        potentially_installed_epoch: new_epoch,
    };
    match storage.fence_epoch(new_epoch).await {
        Ok(installed_epoch) => {
            pending_fence.potentially_installed_epoch = installed_epoch;
            let post_floor = storage.retention_floor().await?;
            let reconciled_tail = storage.tail_offset().await?;
            let reconciled_ws = storage.workspace_version().await?;
            if post_floor.get() > committed_before_fence.get() {
                let snap = if let Some(ckpt) = storage.durable_checkpoint().await? {
                    let tail_records =
                        read_range_complete_async(storage, ckpt.committed_offset, reconciled_tail)
                            .await?;
                    ckpt.replay_tail(
                        installed_epoch,
                        post_floor,
                        &tail_records,
                        partition_cfg.dedup_window_capacity,
                        partition_cfg.max_dedup_sessions,
                    )?
                } else {
                    let records =
                        read_range_complete_async(storage, post_floor, reconciled_tail).await?;
                    let compacted_session_floor = storage.compacted_session_floor().await?;
                    build_recovery_snapshot(
                        partition_cfg.partition,
                        installed_epoch,
                        post_floor,
                        reconciled_tail,
                        reconciled_ws,
                        compacted_session_floor,
                        &records,
                        partition_cfg.dedup_window_capacity,
                        partition_cfg.max_dedup_sessions,
                    )?
                };
                let core_ref = pending_fence.disarm();
                match core_ref.complete_epoch_fence(
                    FenceCompletion::Installed {
                        command_id,
                        epoch: installed_epoch,
                        reconciled_retention_floor: post_floor,
                        reconciled_tail,
                        reconciled_workspace_version: reconciled_ws,
                    },
                    FenceReconciliation::Snapshot(snap),
                ) {
                    Ok(ep) => Ok(ep),
                    Err(err) => {
                        let _ = core_ref.complete_epoch_fence(
                            FenceCompletion::Rejected {
                                command_id,
                                observed_epoch: installed_epoch,
                            },
                            FenceReconciliation::Records(&[]),
                        );
                        Err(PipelineError::Partition(err))
                    }
                }
            } else {
                let gap_records =
                    read_range_complete_async(storage, committed_before_fence, reconciled_tail)
                        .await?;
                let core_ref = pending_fence.disarm();
                match core_ref.complete_epoch_fence(
                    FenceCompletion::Installed {
                        command_id,
                        epoch: installed_epoch,
                        reconciled_retention_floor: post_floor,
                        reconciled_tail,
                        reconciled_workspace_version: reconciled_ws,
                    },
                    FenceReconciliation::Records(&gap_records),
                ) {
                    Ok(ep) => Ok(ep),
                    Err(err) => {
                        let _ = core_ref.complete_epoch_fence(
                            FenceCompletion::Rejected {
                                command_id,
                                observed_epoch: installed_epoch,
                            },
                            FenceReconciliation::Records(&[]),
                        );
                        Err(PipelineError::Partition(err))
                    }
                }
            }
        }
        Err(StorageError::StaleEpoch { durable, .. }) => {
            let core_ref = pending_fence.disarm();
            let _ = core_ref.complete_epoch_fence(
                FenceCompletion::Rejected {
                    command_id,
                    observed_epoch: durable,
                },
                FenceReconciliation::Records(&[]),
            );
            Err(PipelineError::Storage(StorageError::StaleEpoch {
                presented: new_epoch,
                durable,
            }))
        }
        Err(err) => {
            // I/O failure during fence may have durably installed `new_epoch`; settle via
            // Rejected(new_epoch) so the next recovery attempt fences strictly higher.
            let core_ref = pending_fence.disarm();
            let _ = core_ref.complete_epoch_fence(
                FenceCompletion::Rejected {
                    command_id,
                    observed_epoch: new_epoch,
                },
                FenceReconciliation::Records(&[]),
            );
            Err(PipelineError::Storage(err))
        }
    }
}

/// Builds a validated [`RecoverySnapshot`] from durable storage metadata and retained log frames.
#[allow(clippy::too_many_arguments)]
pub fn build_recovery_snapshot(
    partition: PartitionId,
    epoch: Epoch,
    retention_floor: Offset,
    committed_offset: Offset,
    workspace_version: WorkspaceVersion,
    compacted_session_floor: Option<SessionId>,
    retained_records: &[DurableLogRecord],
    dedup_window_capacity: usize,
    max_dedup_sessions: usize,
) -> Result<RecoverySnapshot, PartitionError> {
    if retention_floor == Offset(0) && compacted_session_floor.is_none() {
        let snap = RecoverySnapshot::from_uncompacted_log(
            partition,
            epoch,
            retained_records,
            dedup_window_capacity,
            max_dedup_sessions,
        )?;
        if snap.workspace_version != workspace_version {
            return Err(PartitionError::InvalidRecoverySnapshot);
        }
        return Ok(snap);
    }
    let mut dedup_sessions: BTreeMap<SessionId, DedupWindow> = BTreeMap::new();
    let mut retired_session_floor = compacted_session_floor;
    for rec in retained_records {
        if rec.partition != partition {
            return Err(PartitionError::PartitionMismatch {
                expected: partition,
                observed: rec.partition,
            });
        }
        if let Some(floor) = retired_session_floor
            && rec.session.0 <= floor.0
        {
            continue;
        }
        let window = match dedup_sessions.get_mut(&rec.session) {
            Some(w) => w,
            None => {
                dedup_sessions.insert(rec.session, DedupWindow::new(dedup_window_capacity)?);
                dedup_sessions
                    .get_mut(&rec.session)
                    .expect("inserted dedup window")
            }
        };
        window.record(rec.request_id, rec.offset);
        while dedup_sessions.len() > max_dedup_sessions {
            if let Some((evicted, _)) = dedup_sessions.pop_first() {
                retired_session_floor = Some(match retired_session_floor {
                    Some(prev) if prev.0 > evicted.0 => prev,
                    _ => evicted,
                });
            }
        }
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

/// Converts a [`ChatResponse`] into a compact summary for logs/metrics without secrets.
pub fn response_preview(resp: &ChatResponse, max_chars: usize) -> String {
    resp.content.chars().take(max_chars).collect()
}

/// Computes the canonical SHA-256 chain hash for one [`PolicyHistoryRecord`].
pub(super) fn compute_policy_entry_sha256(
    version: u64,
    committed_offset: u64,
    reason: &str,
    targets: &[PolicyRouteSnapshot],
    prev_sha256: &str,
) -> String {
    let mut h = Sha256::new();
    h.update(b"lupum.policy.history.v1\0");
    h.update(version.to_be_bytes());
    h.update(committed_offset.to_be_bytes());
    h.update(reason.as_bytes());
    h.update(b"\0");
    h.update(prev_sha256.as_bytes());
    h.update(b"\0");
    for t in targets {
        h.update(t.route_id.as_bytes());
        h.update(b"|");
        h.update(t.provider.as_bytes());
        h.update(b"|");
        h.update(t.model.as_bytes());
        h.update(b"|");
        h.update(t.max_context_tokens.to_be_bytes());
        h.update(t.cost_in_micro_usd_per_1k.to_be_bytes());
        h.update(t.cost_out_micro_usd_per_1k.to_be_bytes());
        h.update(t.weight.to_be_bytes());
        h.update([u8::from(t.enabled)]);
        h.update(b"\n");
    }
    hex_lower(&h.finalize())
}

/// Builds a newly hashed [`PolicyHistoryRecord`] chained onto `prev_sha256`.
pub(super) fn build_policy_history_record(
    policy: &RoutingPolicy,
    committed_offset: u64,
    reason: impl Into<String>,
    prev_sha256: &str,
) -> PolicyHistoryRecord {
    let reason = reason.into();
    let targets: Vec<PolicyRouteSnapshot> = policy
        .targets
        .iter()
        .map(PolicyRouteSnapshot::from)
        .collect();
    let entry_sha256 = compute_policy_entry_sha256(
        policy.version.get(),
        committed_offset,
        &reason,
        &targets,
        prev_sha256,
    );
    PolicyHistoryRecord {
        version: policy.version.get(),
        committed_offset,
        reason,
        targets,
        prev_sha256: prev_sha256.to_owned(),
        entry_sha256,
    }
}

const POLICY_HEAD_FILE_NAME: &str = "policy.head";
const POLICY_HEAD_MAGIC: &[u8; 8] = b"LOUPPOL1";
const POLICY_HEAD_BODY_BYTES: usize = 8 + 8 + 64; // magic(8) + version(8) + hex_sha256(64)
const POLICY_HEAD_TOTAL_BYTES: usize = POLICY_HEAD_BODY_BYTES + 32; // + SHA-256 trailer

/// Reads and verifies the independent durable `<wal_dir>/policy.head` anchor if present.
pub(super) fn load_durable_policy_head(wal_dir: &Path) -> Result<Option<(u64, String)>, String> {
    let path = wal_dir.join(POLICY_HEAD_FILE_NAME);
    let bytes = match fs::read(&path) {
        Ok(b) => b,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(format!("failed to read {}: {err}", path.display())),
    };
    if bytes.len() != POLICY_HEAD_TOTAL_BYTES {
        return Err(format!(
            "corrupt {POLICY_HEAD_FILE_NAME}: unexpected length {} (expected {POLICY_HEAD_TOTAL_BYTES})",
            bytes.len()
        ));
    }
    let body = &bytes[..POLICY_HEAD_BODY_BYTES];
    let trailer = &bytes[POLICY_HEAD_BODY_BYTES..];
    if &body[0..8] != POLICY_HEAD_MAGIC {
        return Err(format!("corrupt {POLICY_HEAD_FILE_NAME}: invalid magic"));
    }
    if Sha256::digest(body).as_slice() != trailer {
        return Err(format!("corrupt {POLICY_HEAD_FILE_NAME}: SHA-256 mismatch"));
    }
    let version = u64::from_le_bytes(body[8..16].try_into().expect("8-byte version"));
    if version == 0 {
        return Err(format!(
            "corrupt {POLICY_HEAD_FILE_NAME}: version must be >= 1"
        ));
    }
    let sha_hex = std::str::from_utf8(&body[16..80])
        .map_err(|_| format!("corrupt {POLICY_HEAD_FILE_NAME}: non-UTF-8 entry digest"))?;
    if !sha_hex
        .bytes()
        .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    {
        return Err(format!(
            "corrupt {POLICY_HEAD_FILE_NAME}: invalid hex entry digest"
        ));
    }
    Ok(Some((version, sha_hex.to_owned())))
}

/// Atomically persists the independent durable `<wal_dir>/policy.head` anchor.
pub(super) fn persist_policy_head(wal_dir: &Path, rec: &PolicyHistoryRecord) -> Result<(), String> {
    use std::sync::atomic::{AtomicU64, Ordering};

    static HEAD_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

    if rec.version == 0 || rec.entry_sha256.len() != 64 {
        return Err(format!(
            "cannot persist invalid policy head v{} (digest len={})",
            rec.version,
            rec.entry_sha256.len()
        ));
    }
    let mut body = [0u8; POLICY_HEAD_BODY_BYTES];
    body[0..8].copy_from_slice(POLICY_HEAD_MAGIC);
    body[8..16].copy_from_slice(&rec.version.to_le_bytes());
    body[16..80].copy_from_slice(rec.entry_sha256.as_bytes());
    let digest = Sha256::digest(body);

    let target = wal_dir.join(POLICY_HEAD_FILE_NAME);
    let seq = HEAD_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = wal_dir.join(format!(
        "{POLICY_HEAD_FILE_NAME}.tmp.{}.{seq}",
        std::process::id()
    ));
    let write_res = (|| -> Result<(), String> {
        let mut file =
            File::create(&tmp).map_err(|e| format!("failed to create {}: {e}", tmp.display()))?;
        file.write_all(&body)
            .map_err(|e| format!("failed to write {}: {e}", tmp.display()))?;
        file.write_all(&digest)
            .map_err(|e| format!("failed to write {} digest: {e}", tmp.display()))?;
        file.sync_all()
            .map_err(|e| format!("failed to fsync {}: {e}", tmp.display()))?;
        drop(file);
        fs::rename(&tmp, &target).map_err(|e| format!("failed to rename policy head: {e}"))?;
        let dir_handle = File::open(wal_dir).map_err(|e| {
            format!(
                "failed to open WAL directory {} for sync after policy head rename: {e}",
                wal_dir.display()
            )
        })?;
        dir_handle.sync_all().map_err(|e| {
            format!(
                "failed to sync WAL directory {} after policy head rename: {e}",
                wal_dir.display()
            )
        })?;
        Ok(())
    })();
    if let Err(msg) = write_res {
        let _ = fs::remove_file(&tmp);
        return Err(msg);
    }
    Ok(())
}

/// Ensures `<wal_dir>/policy.head` exists and matches `last` (backfilling legacy directories or
/// finishing an interrupted write after `policy.history.jsonl` advanced).
pub(super) fn ensure_policy_head_synced(
    wal_dir: &Path,
    last: &PolicyHistoryRecord,
) -> Result<(), String> {
    match load_durable_policy_head(wal_dir)? {
        Some((ver, sha)) if ver == last.version && sha == last.entry_sha256 => Ok(()),
        _ => persist_policy_head(wal_dir, last),
    }
}

/// Loads and fail-closed verifies `policy.history.jsonl` from `wal_dir` against any durable
/// `policy.head` anchor (returns empty ONLY when both files are absent on fresh initialization).
pub(super) fn load_policy_history(wal_dir: &Path) -> Result<Vec<PolicyHistoryRecord>, String> {
    let durable_head = load_durable_policy_head(wal_dir)?;
    let path = wal_dir.join(POLICY_HISTORY_FILE_NAME);
    let raw = match fs::read_to_string(&path) {
        Ok(s) => s,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            if let Some((head_ver, head_sha)) = durable_head {
                return Err(format!(
                    "durable {POLICY_HISTORY_FILE_NAME} is missing while {POLICY_HEAD_FILE_NAME} records acknowledged policy v{head_ver} ({head_sha})"
                ));
            }
            return Ok(Vec::new());
        }
        Err(err) => return Err(format!("failed to read {}: {err}", path.display())),
    };
    let mut records = Vec::new();
    let mut expected_prev = POLICY_HISTORY_GENESIS_SHA256.to_owned();
    let mut prev_version = 0u64;
    for (idx, line) in raw.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let rec: PolicyHistoryRecord = serde_json::from_str(trimmed)
            .map_err(|e| format!("invalid policy history JSON on line {}: {e}", idx + 1))?;
        if rec.version <= prev_version {
            return Err(format!(
                "non-monotonic policy version {} after {} on line {}",
                rec.version,
                prev_version,
                idx + 1
            ));
        }
        if rec.prev_sha256 != expected_prev {
            return Err(format!(
                "policy history prev_sha256 mismatch on line {}",
                idx + 1
            ));
        }
        let recomputed = compute_policy_entry_sha256(
            rec.version,
            rec.committed_offset,
            &rec.reason,
            &rec.targets,
            &rec.prev_sha256,
        );
        if rec.entry_sha256 != recomputed {
            return Err(format!(
                "policy history entry_sha256 mismatch on line {}",
                idx + 1
            ));
        }
        prev_version = rec.version;
        expected_prev = rec.entry_sha256.clone();
        records.push(rec);
    }
    if records.is_empty() {
        return Err(format!(
            "durable {POLICY_HISTORY_FILE_NAME} exists but is empty"
        ));
    }
    if let Some((head_ver, head_sha)) = durable_head {
        let contains_head = records
            .iter()
            .any(|r| r.version == head_ver && r.entry_sha256 == head_sha);
        let latest_ok = records.last().is_some_and(|r| r.version >= head_ver);
        if !contains_head || !latest_ok {
            return Err(format!(
                "durable {POLICY_HISTORY_FILE_NAME} truncated or diverged: missing acknowledged policy head v{head_ver} ({head_sha})"
            ));
        }
    }
    Ok(records)
}

/// Typed persistence error distinguishing clean pre-rename failures from indeterminate
/// post-rename directory-sync failures where `policy.history.jsonl` may already hold the new
/// entry on disk.
#[derive(Debug)]
pub(super) enum PolicyHistoryPersistError {
    /// Failure occurred before the atomic rename; the previous `policy.history.jsonl` is intact.
    PreRename(String),
    /// Atomic rename succeeded, but opening or syncing the parent directory failed; callers MUST
    /// treat durable state as indeterminate and fail closed until leadership recovery reconciles.
    PostRenameDirSync(String),
}

impl PolicyHistoryPersistError {
    pub(super) fn into_message(self) -> String {
        match self {
            Self::PreRename(msg) | Self::PostRenameDirSync(msg) => msg,
        }
    }
}

#[cfg(test)]
pub(super) fn set_injected_post_rename_dir_sync_failure(dir: Option<std::path::PathBuf>) {
    *injected_post_rename_dir_sync_failure()
        .lock()
        .unwrap_or_else(|e| e.into_inner()) = dir;
}

#[cfg(test)]
fn injected_post_rename_dir_sync_failure() -> &'static std::sync::Mutex<Option<std::path::PathBuf>>
{
    static DIR: std::sync::OnceLock<std::sync::Mutex<Option<std::path::PathBuf>>> =
        std::sync::OnceLock::new();
    DIR.get_or_init(|| std::sync::Mutex::new(None))
}

/// Atomically persists `records` into `<wal_dir>/policy.history.jsonl` via unique temp file +
/// `sync_all` + atomic rename + mandatory parent directory `sync_all`.
pub(super) fn persist_policy_history(
    wal_dir: &Path,
    records: &[PolicyHistoryRecord],
) -> Result<(), PolicyHistoryPersistError> {
    use std::sync::atomic::{AtomicU64, Ordering};

    static POLICY_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

    let target = wal_dir.join(POLICY_HISTORY_FILE_NAME);
    let seq = POLICY_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = wal_dir.join(format!(
        "{POLICY_HISTORY_FILE_NAME}.tmp.{}.{seq}",
        std::process::id()
    ));
    let mut buf = String::new();
    for rec in records {
        let line = serde_json::to_string(rec).map_err(|e| {
            PolicyHistoryPersistError::PreRename(format!(
                "failed to encode policy history record: {e}"
            ))
        })?;
        buf.push_str(&line);
        buf.push('\n');
    }
    let pre_rename_res = (|| -> Result<(), String> {
        let mut file =
            File::create(&tmp).map_err(|e| format!("failed to create {}: {e}", tmp.display()))?;
        file.write_all(buf.as_bytes())
            .map_err(|e| format!("failed to write {}: {e}", tmp.display()))?;
        file.sync_all()
            .map_err(|e| format!("failed to fsync {}: {e}", tmp.display()))?;
        drop(file);
        fs::rename(&tmp, &target).map_err(|e| format!("failed to rename policy history: {e}"))?;
        Ok(())
    })();
    if let Err(msg) = pre_rename_res {
        let _ = fs::remove_file(&tmp);
        return Err(PolicyHistoryPersistError::PreRename(msg));
    }
    #[cfg(test)]
    if injected_post_rename_dir_sync_failure()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .as_deref()
        == Some(wal_dir)
    {
        return Err(PolicyHistoryPersistError::PostRenameDirSync(
            "injected parent directory sync failure after policy history rename".into(),
        ));
    }
    let dir_handle = File::open(wal_dir).map_err(|e| {
        PolicyHistoryPersistError::PostRenameDirSync(format!(
            "failed to open WAL directory {} for sync after policy history rename: {e}",
            wal_dir.display()
        ))
    })?;
    dir_handle.sync_all().map_err(|e| {
        PolicyHistoryPersistError::PostRenameDirSync(format!(
            "failed to sync WAL directory {} after policy history rename: {e}",
            wal_dir.display()
        ))
    })?;
    if let Some(last) = records.last() {
        persist_policy_head(wal_dir, last).map_err(PolicyHistoryPersistError::PostRenameDirSync)?;
    }
    Ok(())
}

/// Reconstructs a validated [`RoutingPolicy`] from a [`PolicyHistoryRecord`].
pub(super) fn routing_policy_from_record(
    rec: &PolicyHistoryRecord,
) -> Result<RoutingPolicy, String> {
    let mut targets = Vec::with_capacity(rec.targets.len());
    for snap in &rec.targets {
        targets.push(snap.to_route_target()?);
    }
    Ok(RoutingPolicy {
        version: PolicyVersion(rec.version),
        targets,
    })
}

/// Deterministically replays and verifies a durable `FilePartitionStorage` WAL directory
/// offline without advancing the durable epoch or mutating on-disk state.
///
/// Verifies every SHA-256 WAL frame, rehydrates committed RLVR episodes, recomputes `lupo`
/// `ExactSum64` GRPO/RLOO advantages, validates `policy.history.jsonl` if present, and emits
/// a certified [`WalReplayReport`].
pub fn replay_wal_directory(
    dir: &Path,
    _optimizer_cfg: OptimizerConfig,
) -> Result<WalReplayReport, String> {
    if !dir.is_dir() {
        return Err(format!("WAL directory `{}` does not exist", dir.display()));
    }
    let snap = FilePartitionStorage::inspect_readonly(dir, 256 * 1024)
        .map_err(|e| format!("failed to inspect/verify WAL at `{}`: {e}", dir.display()))?;
    let partition_id = snap.partition.0;
    let durable_epoch = snap.durable_epoch.get();
    let retention_floor = snap.retention_floor;
    let committed_offset = snap.tail_offset;
    let frames = snap.records;

    let mut episodes = Vec::new();
    let mut verified_passes = 0usize;
    for rec in &frames {
        match episode_frame::decode_frame(rec) {
            Ok(CommittedEpisode { record, .. }) => {
                if record.all_verifiers_passed() {
                    verified_passes += 1;
                }
                episodes.push(record);
            }
            Err(episode_frame::FrameDecodeError::BodyElided) => {
                match episode_frame::decode_verified_pass(rec) {
                    Ok(episode_frame::DecodedVerifiedPass::Known(true)) => {
                        verified_passes += 1;
                    }
                    Ok(
                        episode_frame::DecodedVerifiedPass::Known(false)
                        | episode_frame::DecodedVerifiedPass::HistoricalUnknown,
                    ) => {}
                    Err(err) => {
                        return Err(format!(
                            "corrupt elided episode frame at WAL offset {}: {err}",
                            rec.offset.get()
                        ));
                    }
                }
            }
            Err(
                episode_frame::FrameDecodeError::NotEpisodeRecord
                | episode_frame::FrameDecodeError::Legacy,
            ) => {}
            Err(err) => {
                return Err(format!(
                    "corrupt episode frame at WAL offset {}: {err}",
                    rec.offset.get()
                ));
            }
        }
    }

    let groups_raw = evaluate_episode_groups(&episodes)
        .map_err(|e| format!("lupo advantage replay failed: {e:?}"))?;
    let groups: Vec<WalReplayGroupSummary> = groups_raw
        .into_iter()
        .map(|g| WalReplayGroupSummary {
            task_group: g.task_group.as_str().to_owned(),
            rollout_count: g.advantages.len(),
            total_bps: g.total_bps,
            exact_sq_dev_numerator: g.exact_sq_dev_numerator.to_string(),
            mean_reward: g.mean_reward,
        })
        .collect();

    let (policy_history_entries, policy_history_valid, latest_policy_version, policy_head) =
        match load_policy_history(dir) {
            Ok(history) => {
                let latest_ver = history.last().map(|h| h.version);
                let head = history.last().map_or_else(
                    || POLICY_HISTORY_GENESIS_SHA256.to_owned(),
                    |h| h.entry_sha256.clone(),
                );
                (history.len(), true, latest_ver, head)
            }
            Err(_) => (0, false, None, "invalid".to_owned()),
        };

    let mut digest = Sha256::new();
    digest.update(b"lupum.wal.replay.v1\0");
    digest.update(partition_id.to_be_bytes());
    digest.update(durable_epoch.to_be_bytes());
    digest.update(retention_floor.get().to_be_bytes());
    digest.update(committed_offset.get().to_be_bytes());
    digest.update((frames.len() as u64).to_be_bytes());
    digest.update((episodes.len() as u64).to_be_bytes());
    digest.update((verified_passes as u64).to_be_bytes());
    digest.update(policy_head.as_bytes());
    for g in &groups {
        digest.update(b"\n");
        digest.update(g.task_group.as_bytes());
        digest.update(b":");
        digest.update(g.total_bps.to_be_bytes());
        digest.update(b":");
        digest.update(g.exact_sq_dev_numerator.as_bytes());
    }
    let replay_digest_sha256 = hex_lower(&digest.finalize());

    Ok(WalReplayReport {
        partition_id,
        durable_epoch,
        retention_floor: retention_floor.get(),
        committed_offset: committed_offset.get(),
        frames_verified: frames.len(),
        episodes_rehydrated: episodes.len(),
        verified_passes,
        policy_history_entries,
        policy_history_valid,
        latest_policy_version,
        groups,
        replay_digest_sha256,
    })
}

fn hex_lower(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}
