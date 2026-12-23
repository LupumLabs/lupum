//! Reclaimable per-canonical-directory mutual exclusion paired with OS advisory file locking.
//!
//! Lock ordering across `FilePartitionStorage` is strictly:
//! `WalDirLockGuard` -> `lease_op_lock` -> `FileWalInner` `RwLock`.

use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Condvar, Mutex, OnceLock, Weak};

use loup::StorageError;

pub(super) const WAL_LOCK_FILE_NAME: &str = "wal.lock";

/// Reclaimable per-canonical-directory in-process mutual exclusion primitive (zero unsafe,
/// zero leaked entries after last guard drops) paired with an OS advisory file lock on
/// `<dir>/wal.lock`.
struct DirCondLock {
    locked: Mutex<bool>,
    cv: Condvar,
}

struct OwnedDirMemLock(Arc<DirCondLock>);

impl OwnedDirMemLock {
    fn acquire(lock: Arc<DirCondLock>) -> Self {
        let mut guard = lock
            .locked
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        while *guard {
            guard = lock
                .cv
                .wait(guard)
                .unwrap_or_else(|poisoned| poisoned.into_inner());
        }
        *guard = true;
        drop(guard);
        Self(lock)
    }
}

impl Drop for OwnedDirMemLock {
    fn drop(&mut self) {
        let mut guard = self
            .0
            .locked
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        *guard = false;
        self.0.cv.notify_one();
    }
}

/// Directory-scoped lock combining a reclaimable in-process per-canonical-directory lock with an
/// OS advisory file lock on `<dir>/wal.lock` so independent `FilePartitionStorage::open` handles
/// (in the same process or across processes) strictly serialize all durable WAL mutations,
/// epoch transitions, compaction, and fenced sidecar publication.
pub(super) struct WalDirLockGuard {
    _file: File,
    _mem: OwnedDirMemLock,
}

fn wal_dir_lock(dir: &Path) -> Arc<DirCondLock> {
    static LOCKS: OnceLock<Mutex<BTreeMap<PathBuf, Weak<DirCondLock>>>> = OnceLock::new();
    let key = fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
    let mut map = LOCKS
        .get_or_init(|| Mutex::new(BTreeMap::new()))
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    map.retain(|_, weak| weak.strong_count() > 0);
    if let Some(existing) = map.get(&key).and_then(Weak::upgrade) {
        return existing;
    }
    let fresh = Arc::new(DirCondLock {
        locked: Mutex::new(false),
        cv: Condvar::new(),
    });
    map.insert(key, Arc::downgrade(&fresh));
    fresh
}

pub(super) fn acquire_wal_dir_lock(dir: &Path) -> Result<WalDirLockGuard, StorageError> {
    let mem = OwnedDirMemLock::acquire(wal_dir_lock(dir));
    let lock_path = dir.join(WAL_LOCK_FILE_NAME);
    let file = OpenOptions::new()
        .create(true)
        .read(true)
        .write(true)
        .truncate(false)
        .open(&lock_path)
        .map_err(|_| StorageError::IoFailure)?;
    file.lock().map_err(|_| StorageError::IoFailure)?;
    Ok(WalDirLockGuard {
        _file: file,
        _mem: mem,
    })
}
