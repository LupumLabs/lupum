//! Binary SHA-256 framed WAL records, atomic durable metadata/checkpoint/lease codecs,
//! and crash-recovery scanning for [`super::FilePartitionStorage`].

use std::collections::{BTreeMap, VecDeque};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::Path;

use loup::{
    DedupWindow, DurableLogRecord, Epoch, LeaseGeneration, LeaseToken, Offset, PartitionId,
    RecordKind, RecoverySnapshot, RequestId, SessionId, StorageError, Tick, WorkspaceCasTransition,
    WorkspaceVersion,
};
use sha2::{Digest, Sha256};

use super::WalOpenError;
use super::dir_lock::WAL_LOCK_FILE_NAME;
use super::lease_logic::check_workspace_cas;

const WAL_MAGIC: &[u8; 8] = b"LOUPWAL2";
const CHECKPOINT_MAGIC: &[u8; 8] = b"LOUPCKP1";
const EPOCH_META_V2_MAGIC: &[u8; 8] = b"LOUPEPC2";
const LEASE_MAGIC: &[u8; 8] = b"LOUPLSE1";
// magic(8) + partition(4) + offset(8) + epoch(8) + session(8) + request_id(8)
// + kind(1) + ws_cas_flag(1) + ws_expected(8) + ws_next(8) + payload_len(4) = 66 bytes
const WAL_HEADER_BYTES: usize = 8 + 4 + 8 + 8 + 8 + 8 + 1 + 1 + 8 + 8 + 4;
const META_V1_BODY_BYTES: usize = 8 + 8 + 8 + 1 + 8; // 33 bytes (legacy v1 without lease flag)
// magic(8) + epoch(8) + floor(8) + floor_ws(8) + session_tag(1) + session(8) + flags(1) = 42 bytes
const META_V2_BODY_BYTES: usize = 8 + 8 + 8 + 8 + 1 + 8 + 1;
const META_FLAG_LEASE_REQUIRED: u8 = 0x01;
const META_FLAG_WAL_INITIALIZED: u8 = 0x02;
const META_FLAGS_KNOWN: u8 = META_FLAG_LEASE_REQUIRED | META_FLAG_WAL_INITIALIZED;
// magic(8) + epoch(8) + highest_gen(8) + high_water_tick(8) + has_lease(1) + 4*u64(32) = 65 bytes
const LEASE_BODY_BYTES: usize = 8 + 8 + 8 + 8 + 1 + 32;
const SHA256_BYTES: usize = 32;
pub(super) const EPOCH_FILE_NAME: &str = "epoch.meta";
pub(super) const CHECKPOINT_FILE_NAME: &str = "checkpoint.meta";
pub(super) const LEASE_META_FILE_NAME: &str = "lease.meta";
pub(super) const WAL_FILE_NAME: &str = "partition.wal";
pub(super) const POLICY_HISTORY_FILE_NAME: &str = "policy.history.jsonl";
const POLICY_HEAD_FILE_NAME: &str = "policy.head";

/// Returns all existing durable partition artifacts (WAL, checkpoint, lease metadata, policy
/// history sidecar, or interrupted staging temp files) inside `dir`, excluding `wal.lock`.
///
/// Used under `_dir_lock` when `epoch.meta` is absent so `FilePartitionStorage::open` only
/// initializes or completes a positively identified fresh epoch-0 bootstrap and never silently
/// recreates epoch metadata over an established partition whose `epoch.meta` was lost.
pub(super) fn list_existing_durable_partition_artifacts(
    dir: &Path,
) -> Result<Vec<String>, std::io::Error> {
    let mut found = Vec::new();
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let name = entry.file_name();
        let Some(name_str) = name.to_str() else {
            continue;
        };
        if name_str == WAL_LOCK_FILE_NAME {
            continue;
        }
        let is_durable_artifact = name_str == WAL_FILE_NAME
            || name_str == CHECKPOINT_FILE_NAME
            || name_str == LEASE_META_FILE_NAME
            || name_str == POLICY_HISTORY_FILE_NAME
            || name_str == POLICY_HEAD_FILE_NAME
            || name_str.starts_with("partition.wal.")
            || name_str.starts_with("checkpoint.meta.")
            || name_str.starts_with("lease.meta.")
            || name_str.starts_with("epoch.meta.")
            || name_str.starts_with("policy.history.jsonl.")
            || name_str.starts_with("policy.head.");
        if is_durable_artifact {
            found.push(name_str.to_owned());
        }
    }
    found.sort();
    Ok(found)
}
const MAX_CHECKPOINT_BYTES: usize = 16 * 1024 * 1024;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct DurableMeta {
    pub(super) epoch: Epoch,
    pub(super) floor: Offset,
    pub(super) floor_workspace_version: WorkspaceVersion,
    pub(super) compacted_session_floor: Option<SessionId>,
    pub(super) lease_meta_required: bool,
    pub(super) wal_initialized: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct DurableLeaseState {
    pub(super) epoch: Epoch,
    pub(super) active_lease: Option<LeaseToken>,
    pub(super) highest_lease_generation: LeaseGeneration,
    pub(super) lease_high_water_tick: Tick,
}

impl DurableLeaseState {
    pub(super) fn empty_for_epoch(epoch: Epoch, lease_high_water_tick: Tick) -> Self {
        Self {
            epoch,
            active_lease: None,
            highest_lease_generation: LeaseGeneration(0),
            lease_high_water_tick,
        }
    }
}

pub(super) fn write_durable_lease_state(
    dir: &Path,
    state: &DurableLeaseState,
) -> Result<(), StorageError> {
    let tmp_path = dir.join("lease.meta.tmp");
    let final_path = dir.join(LEASE_META_FILE_NAME);
    let mut body = [0u8; LEASE_BODY_BYTES];
    body[0..8].copy_from_slice(LEASE_MAGIC);
    body[8..16].copy_from_slice(&state.epoch.get().to_le_bytes());
    body[16..24].copy_from_slice(&state.highest_lease_generation.get().to_le_bytes());
    body[24..32].copy_from_slice(&state.lease_high_water_tick.get().to_le_bytes());
    if let Some(lease) = state.active_lease {
        body[32] = 1;
        body[33..41].copy_from_slice(&lease.epoch.get().to_le_bytes());
        body[41..49].copy_from_slice(&lease.generation.get().to_le_bytes());
        body[49..57].copy_from_slice(&lease.holder.get().to_le_bytes());
        body[57..65].copy_from_slice(&lease.expires_at.get().to_le_bytes());
    } else {
        body[32] = 0;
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
    if write_res.is_err() {
        let _ = fs::remove_file(&tmp_path);
        return Err(StorageError::IoFailure);
    }
    Ok(())
}

pub(super) fn read_durable_lease_state_file(
    path: &Path,
) -> Result<DurableLeaseState, WalOpenError> {
    let expected_len = LEASE_BODY_BYTES + SHA256_BYTES;
    let (bytes, exceeded) = read_bounded_file(path, expected_len)?;
    if exceeded || bytes.len() != expected_len {
        return Err(WalOpenError::CorruptEpochFile(format!(
            "unexpected lease metadata length {}",
            bytes.len()
        )));
    }
    let body = &bytes[..LEASE_BODY_BYTES];
    let trailer = &bytes[LEASE_BODY_BYTES..];
    if &body[0..8] != LEASE_MAGIC {
        return Err(WalOpenError::CorruptEpochFile(
            "invalid lease metadata magic".to_owned(),
        ));
    }
    if Sha256::digest(body).as_slice() != trailer {
        return Err(WalOpenError::CorruptEpochFile(
            "lease metadata SHA-256 mismatch".to_owned(),
        ));
    }
    let epoch = Epoch(read_u64_le(&body[8..16]));
    let highest_lease_generation = LeaseGeneration(read_u64_le(&body[16..24]));
    let lease_high_water_tick = Tick(read_u64_le(&body[24..32]));
    let active_lease = match body[32] {
        0 => {
            if body[33..65].iter().any(|&b| b != 0) {
                return Err(WalOpenError::CorruptEpochFile(
                    "non-zero active lease payload when has_active_lease == 0".to_owned(),
                ));
            }
            None
        }
        1 => Some(LeaseToken {
            epoch: Epoch(read_u64_le(&body[33..41])),
            generation: LeaseGeneration(read_u64_le(&body[41..49])),
            holder: SessionId(read_u64_le(&body[49..57])),
            expires_at: Tick(read_u64_le(&body[57..65])),
        }),
        flag => {
            return Err(WalOpenError::CorruptEpochFile(format!(
                "invalid lease active flag {flag}"
            )));
        }
    };
    Ok(DurableLeaseState {
        epoch,
        active_lease,
        highest_lease_generation,
        lease_high_water_tick,
    })
}

/// Loads durable lease authority from `<dir>/lease.meta`, reconciling safely with `disk_epoch`.
///
/// Fails closed if `lease.meta` is corrupt, carries an epoch newer than `disk_epoch`, or is
/// missing when `require_present` is `true` (indicating unexpected metadata loss after lease
/// state was already established in the same epoch). If `epoch.meta` advanced past `lease.meta`,
/// prior-epoch leases and generations are cleared while preserving `lease_high_water_tick`.
pub(super) fn load_durable_lease_state_checked(
    dir: &Path,
    disk_epoch: Epoch,
    require_present: bool,
) -> Result<(DurableLeaseState, bool), WalOpenError> {
    let lease_path = dir.join(LEASE_META_FILE_NAME);
    match fs::metadata(&lease_path) {
        Ok(_) => {
            let state = read_durable_lease_state_file(&lease_path)?;
            if state.epoch.0 > disk_epoch.0 {
                return Err(WalOpenError::CorruptEpochFile(format!(
                    "lease.meta epoch {} is newer than durable epoch {}",
                    state.epoch, disk_epoch
                )));
            }
            if state.epoch.0 < disk_epoch.0 {
                return Ok((
                    DurableLeaseState::empty_for_epoch(disk_epoch, state.lease_high_water_tick),
                    true,
                ));
            }
            Ok((state, true))
        }
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            if require_present {
                return Err(WalOpenError::CorruptEpochFile(format!(
                    "missing {LEASE_META_FILE_NAME} after lease authority was established for epoch {disk_epoch}"
                )));
            }
            Ok((
                DurableLeaseState::empty_for_epoch(disk_epoch, Tick(0)),
                false,
            ))
        }
        Err(err) => Err(err.into()),
    }
}

pub(super) struct DiskWalState {
    pub(super) retention_floor: Offset,
    pub(super) tail_offset: Offset,
    pub(super) floor_workspace_version: WorkspaceVersion,
    pub(super) workspace_version: WorkspaceVersion,
    pub(super) durable_checkpoint: Option<RecoverySnapshot>,
    pub(super) compacted_session_floor: Option<SessionId>,
    pub(super) recovered_truncated_bytes: u64,
    pub(super) wal_len: u64,
    pub(super) records: VecDeque<DurableLogRecord>,
}

/// Loads all durable state from on-disk `epoch.meta`, `checkpoint.meta`, and `partition.wal` into
/// a staged snapshot without mutating `FileWalInner` or persisting metadata.
///
/// Validates that the reconstructed WAL tail covers both `min_required_tail` (already acknowledged
/// commits on the calling handle) and any `durable_checkpoint.committed_offset` BEFORE truncating
/// any torn trailing suffix.
pub(super) fn load_disk_wal_state(
    dir: &Path,
    max_record_bytes: usize,
    min_required_tail: Offset,
) -> Result<DiskWalState, StorageError> {
    let epoch_path = dir.join(EPOCH_FILE_NAME);
    let meta = read_durable_meta(&epoch_path).map_err(|_| StorageError::IoFailure)?;
    let epoch = meta.epoch;
    let persisted_floor = meta.floor;
    let floor_workspace_version = meta.floor_workspace_version;
    let mut compacted_session_floor = meta.compacted_session_floor;

    let checkpoint_path = dir.join(CHECKPOINT_FILE_NAME);
    let durable_checkpoint = match fs::metadata(&checkpoint_path) {
        Ok(_) => {
            Some(read_durable_checkpoint(&checkpoint_path).map_err(|_| StorageError::IoFailure)?)
        }
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => None,
        Err(_) => return Err(StorageError::IoFailure),
    };

    let required_tail = match &durable_checkpoint {
        Some(ckpt) if ckpt.committed_offset.0 > min_required_tail.0 => ckpt.committed_offset,
        _ => min_required_tail,
    };

    let wal_path = dir.join(WAL_FILE_NAME);
    fs::metadata(&wal_path).map_err(|_| StorageError::IoFailure)?;
    let (
        records,
        retention_floor,
        tail_offset,
        workspace_version,
        recovered_truncated_bytes,
        dropped_session,
        wal_len,
    ) = recover_wal(
        dir,
        &wal_path,
        max_record_bytes,
        epoch,
        persisted_floor,
        floor_workspace_version,
        required_tail,
    )
    .map_err(|_| StorageError::IoFailure)?;

    if let Some(dropped) = dropped_session {
        compacted_session_floor = Some(match compacted_session_floor {
            Some(prev) if prev.0 > dropped.0 => prev,
            _ => dropped,
        });
    }

    Ok(DiskWalState {
        retention_floor,
        tail_offset,
        floor_workspace_version,
        workspace_version,
        durable_checkpoint,
        compacted_session_floor,
        recovered_truncated_bytes,
        wal_len,
        records,
    })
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

pub(super) fn encode_wal_frame(record: &DurableLogRecord) -> Result<Vec<u8>, StorageError> {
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

pub(super) fn sync_dir(dir: &Path) -> std::io::Result<()> {
    let dir_file = File::open(dir)?;
    dir_file.sync_all()
}

pub(super) fn rewrite_wal_atomic(dir: &Path, raw_frames: &[u8]) -> Result<(), StorageError> {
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

pub(super) fn write_durable_meta(
    dir: &Path,
    epoch: Epoch,
    floor: Offset,
    floor_workspace_version: WorkspaceVersion,
    compacted_session_floor: Option<SessionId>,
    lease_meta_required: bool,
    wal_initialized: bool,
) -> Result<(), WalOpenError> {
    let tmp_path = dir.join("epoch.meta.tmp");
    let final_path = dir.join(EPOCH_FILE_NAME);
    let mut body = [0u8; META_V2_BODY_BYTES];
    body[0..8].copy_from_slice(EPOCH_META_V2_MAGIC);
    body[8..16].copy_from_slice(&epoch.get().to_le_bytes());
    body[16..24].copy_from_slice(&floor.get().to_le_bytes());
    body[24..32].copy_from_slice(&floor_workspace_version.get().to_le_bytes());
    match compacted_session_floor {
        Some(sess) => {
            body[32] = 1;
            body[33..41].copy_from_slice(&sess.get().to_le_bytes());
        }
        None => {
            body[32] = 0;
        }
    }
    let mut flags = 0u8;
    if lease_meta_required {
        flags |= META_FLAG_LEASE_REQUIRED;
    }
    if wal_initialized {
        flags |= META_FLAG_WAL_INITIALIZED;
    }
    body[41] = flags;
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

pub(super) fn read_durable_meta(path: &Path) -> Result<DurableMeta, WalOpenError> {
    let v1_len = META_V1_BODY_BYTES + SHA256_BYTES;
    let v2_len = META_V2_BODY_BYTES + SHA256_BYTES;
    let (bytes, exceeded) = read_bounded_file(path, v2_len)?;
    if exceeded {
        return Err(WalOpenError::CorruptEpochFile(format!(
            "unexpected metadata length > {v2_len}"
        )));
    }
    if bytes.len() == v2_len {
        let body = &bytes[..META_V2_BODY_BYTES];
        let trailer = &bytes[META_V2_BODY_BYTES..];
        if &body[0..8] != EPOCH_META_V2_MAGIC {
            return Err(WalOpenError::CorruptEpochFile(
                "invalid epoch metadata v2 magic".into(),
            ));
        }
        let expected = Sha256::digest(body);
        if expected.as_slice() != trailer {
            return Err(WalOpenError::CorruptEpochFile("SHA-256 mismatch".into()));
        }
        let epoch = Epoch(read_u64_le(&body[8..16]));
        let floor = Offset(read_u64_le(&body[16..24]));
        let floor_workspace_version = WorkspaceVersion(read_u64_le(&body[24..32]));
        let compacted_session_floor = match body[32] {
            0 => None,
            1 => Some(SessionId(read_u64_le(&body[33..41]))),
            tag => {
                return Err(WalOpenError::CorruptEpochFile(format!(
                    "invalid session floor tag {tag}"
                )));
            }
        };
        let flags = body[41];
        if flags & !META_FLAGS_KNOWN != 0 {
            return Err(WalOpenError::CorruptEpochFile(format!(
                "unknown epoch metadata flags 0x{flags:02x}"
            )));
        }
        return Ok(DurableMeta {
            epoch,
            floor,
            floor_workspace_version,
            compacted_session_floor,
            lease_meta_required: (flags & META_FLAG_LEASE_REQUIRED) != 0,
            wal_initialized: (flags & META_FLAG_WAL_INITIALIZED) != 0,
        });
    }
    if bytes.len() == v1_len {
        let expected = Sha256::digest(&bytes[..META_V1_BODY_BYTES]);
        if expected.as_slice() != &bytes[META_V1_BODY_BYTES..] {
            return Err(WalOpenError::CorruptEpochFile("SHA-256 mismatch".into()));
        }
        let epoch = Epoch(read_u64_le(&bytes[0..8]));
        let floor = Offset(read_u64_le(&bytes[8..16]));
        let floor_workspace_version = WorkspaceVersion(read_u64_le(&bytes[16..24]));
        let compacted_session_floor = match bytes[24] {
            0 => None,
            1 => Some(SessionId(read_u64_le(&bytes[25..33]))),
            tag => {
                return Err(WalOpenError::CorruptEpochFile(format!(
                    "invalid session floor tag {tag}"
                )));
            }
        };
        return Ok(DurableMeta {
            epoch,
            floor,
            floor_workspace_version,
            compacted_session_floor,
            lease_meta_required: false,
            wal_initialized: true,
        });
    }
    Err(WalOpenError::CorruptEpochFile(format!(
        "unexpected metadata length {}",
        bytes.len()
    )))
}

pub(super) fn write_durable_checkpoint(
    dir: &Path,
    snapshot: &RecoverySnapshot,
) -> Result<(), WalOpenError> {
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

pub(super) fn read_durable_checkpoint(path: &Path) -> Result<RecoverySnapshot, WalOpenError> {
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

pub(super) struct ScannedWalBytes {
    pub(super) records: VecDeque<DurableLogRecord>,
    pub(super) file_expected_offset: Option<u64>,
    skipped_below_floor: bool,
    dropped_session_floor: Option<SessionId>,
    running_ws: WorkspaceVersion,
    pub(super) cursor: usize,
}

pub(super) fn scan_wal_bytes(
    bytes: &[u8],
    max_record_bytes: usize,
    durable_epoch: Epoch,
    persisted_floor: Offset,
    floor_workspace_version: WorkspaceVersion,
) -> Result<ScannedWalBytes, WalOpenError> {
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
            if frame_end < bytes.len() {
                return Err(WalOpenError::CorruptEpochFile(format!(
                    "WAL interior frame at offset {offset} (byte {cursor}) failed SHA-256 verification before {} trailing byte(s); refusing to truncate",
                    bytes.len() - frame_end
                )));
            }
            break;
        }
        if epoch.0 > durable_epoch.0 {
            // A valid checksummed frame newer than `epoch.meta` indicates regressed or corrupted
            // epoch metadata rather than a torn tail; fail closed without truncating the WAL.
            return Err(WalOpenError::CorruptEpochFile(format!(
                "WAL frame at offset {offset} has checksummed epoch {epoch} newer than durable epoch {durable_epoch}"
            )));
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
            Some(_) => {
                if frame_end < bytes.len() {
                    return Err(WalOpenError::CorruptEpochFile(format!(
                        "WAL interior frame at byte {cursor} has non-sequential offset {offset}; refusing to truncate"
                    )));
                }
                break;
            }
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
                if frame_end < bytes.len() {
                    return Err(WalOpenError::CorruptEpochFile(format!(
                        "WAL interior frame at offset {offset} (byte {cursor}) failed workspace CAS continuity; refusing to truncate"
                    )));
                }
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

    // Distinguish an incomplete final torn write from interior corruption preceding an intact
    // committed suffix: if ANY valid checksummed WAL frame exists after the stopped cursor (for
    // example after a corrupted magic, header, payload_len, or checksum), fail closed without
    // truncating the WAL.
    if cursor < bytes.len()
        && let Some(later_offset) = find_valid_checksummed_wal_frame(&bytes[cursor + 1..])
    {
        return Err(WalOpenError::CorruptEpochFile(format!(
            "WAL interior corruption at byte offset {cursor} precedes intact checksummed frame at offset {later_offset}; refusing to truncate"
        )));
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

    Ok(ScannedWalBytes {
        records,
        file_expected_offset,
        skipped_below_floor,
        dropped_session_floor,
        running_ws,
        cursor,
    })
}

/// Scans `tail` for any complete, SHA-256-valid WAL frame (used to distinguish interior frame
/// corruption preceding an intact committed suffix from a genuine incomplete final write).
fn find_valid_checksummed_wal_frame(tail: &[u8]) -> Option<Offset> {
    let min_frame = WAL_HEADER_BYTES + SHA256_BYTES;
    if tail.len() < min_frame {
        return None;
    }
    let last_start = tail.len() - min_frame;
    let mut pos = 0usize;
    while pos <= last_start {
        if &tail[pos..pos + 8] == WAL_MAGIC {
            let header = &tail[pos..pos + WAL_HEADER_BYTES];
            let partition = PartitionId(read_u32_le(&header[8..12]));
            let kind_ok = decode_record_kind(header[44]).is_some();
            let ws_ok = match header[45] {
                0 => read_u64_le(&header[46..54]) == 0 && read_u64_le(&header[54..62]) == 0,
                1 => true,
                _ => false,
            };
            if partition == PartitionId(0) && kind_ok && ws_ok {
                let payload_len = read_u32_le(&header[62..66]) as usize;
                if let Some(body_end) = pos
                    .checked_add(WAL_HEADER_BYTES)
                    .and_then(|n| n.checked_add(payload_len))
                    && let Some(frame_end) = body_end.checked_add(SHA256_BYTES)
                    && frame_end <= tail.len()
                    && Sha256::digest(&tail[pos..body_end]).as_slice() == &tail[body_end..frame_end]
                {
                    return Some(Offset(read_u64_le(&header[12..20])));
                }
            }
        }
        pos += 1;
    }
    None
}

#[allow(clippy::type_complexity)]
pub(super) fn recover_wal(
    dir: &Path,
    wal_path: &Path,
    max_record_bytes: usize,
    durable_epoch: Epoch,
    persisted_floor: Offset,
    floor_workspace_version: WorkspaceVersion,
    min_required_tail: Offset,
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
    // Stage a strictly non-mutating scan first so corruption inside previously acknowledged or
    // checkpointed commits fails closed WITHOUT truncating `partition.wal`.
    let mut readonly_file = File::open(wal_path)?;
    let total_len = readonly_file.metadata()?.len();
    let mut bytes = Vec::with_capacity(total_len.min(64 * 1024 * 1024) as usize);
    readonly_file.read_to_end(&mut bytes)?;
    drop(readonly_file);

    let ScannedWalBytes {
        records,
        file_expected_offset,
        skipped_below_floor,
        dropped_session_floor,
        running_ws,
        cursor,
    } = scan_wal_bytes(
        &bytes,
        max_record_bytes,
        durable_epoch,
        persisted_floor,
        floor_workspace_version,
    )?;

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

    if tail_offset.0 < min_required_tail.0 {
        return Err(WalOpenError::CorruptEpochFile(format!(
            "WAL scan reconstructed tail offset {tail_offset} below required committed offset {min_required_tail}; refusing to truncate committed records"
        )));
    }

    let truncated = (bytes.len() - cursor) as u64;
    if truncated > 0 && !skipped_below_floor {
        let mut file = OpenOptions::new().read(true).write(true).open(wal_path)?;
        file.set_len(cursor as u64)?;
        file.seek(SeekFrom::End(0))?;
        file.sync_all()?;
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
