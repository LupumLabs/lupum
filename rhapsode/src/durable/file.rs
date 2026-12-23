use alloc::vec::Vec;
use std::fs::{self, File, Metadata, OpenOptions};
use std::io::{self, ErrorKind, Read, Write};
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

use super::{CommitStatus, Store};

const CHECKPOINT: &str = "checkpoint";
const STAGED: &str = ".checkpoint.tmp";
const LOCK: &str = ".lock";

/// A Unix checkpoint store backed by a single directory.
///
/// Use an existing private directory with a durable entry. The storage stack
/// must support durable file and directory sync, exclusive advisory locks
/// across processes, and crash-atomic same-directory replacement. A crash
/// after rename and before directory sync completes must leave the previous
/// synced checkpoint or the complete replacement. Absence is also valid
/// during an interrupted first publication. The caller supplies these
/// provisioning guarantees.
/// Keep the resolved directory path in place while any handle is open. The
/// entries `checkpoint`, `.checkpoint.tmp`, and `.lock` are reserved for this
/// store. All access to the checkpoint must use this store's locking protocol.
#[derive(Debug)]
pub struct FileStore {
    directory: PathBuf,
    directory_file: File,
    max_checkpoint_bytes: usize,
}

impl FileStore {
    /// Opens a checkpoint slot in `directory`, with the given byte limit on
    /// stored and proposed checkpoints.
    ///
    /// Installs the advisory lock file if needed and leaves it in place for
    /// subsequent opens. The checkpoint itself is read by [`Store::load`].
    ///
    /// # Errors
    ///
    /// Fails if the directory cannot be opened or synchronized, or the lock
    /// file cannot be opened, locked, or synchronized.
    pub fn open(directory: &Path, max_checkpoint_bytes: usize) -> io::Result<Self> {
        let directory = fs::canonicalize(directory)?;
        if !fs::metadata(&directory)?.is_dir() {
            return Err(io::Error::new(
                ErrorKind::NotADirectory,
                "checkpoint store requires a directory",
            ));
        }
        let directory_file = File::open(&directory)?;
        let store = Self {
            directory,
            directory_file,
            max_checkpoint_bytes,
        };
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(store.directory.join(LOCK))
        {
            Ok(_) => (),
            Err(error) if error.kind() == ErrorKind::AlreadyExists => (),
            Err(error) => return Err(error),
        }
        let lock = store.lock()?;
        lock.sync_all()?;
        store.directory_file.sync_all()?;
        Ok(store)
    }

    fn lock(&self) -> io::Result<File> {
        let path = self.directory.join(LOCK);
        if regular_slot(&path)?.is_none() {
            return Err(io::Error::new(
                ErrorKind::NotFound,
                "checkpoint lock is missing",
            ));
        }
        // Open a distinct file description for each acquisition. Duplicating a
        // previously used handle would share its lock ownership.
        let file = OpenOptions::new().read(true).write(true).open(path)?;
        file.lock()?;
        Ok(file)
    }

    fn read_checkpoint(&self) -> io::Result<Option<Vec<u8>>> {
        let path = self.directory.join(CHECKPOINT);
        let Some(metadata) = regular_slot(&path)? else {
            return Ok(None);
        };
        let limit = self.max_checkpoint_bytes as u64;
        if metadata.len() > limit {
            return Err(checkpoint_too_large(ErrorKind::InvalidData));
        }
        let file = File::open(path)?;
        let mut bytes = Vec::new();
        file.take(limit.saturating_add(1)).read_to_end(&mut bytes)?;
        if bytes.len() > self.max_checkpoint_bytes {
            return Err(checkpoint_too_large(ErrorKind::InvalidData));
        }
        Ok(Some(bytes))
    }
}

impl Store for FileStore {
    type Error = io::Error;

    fn load(&mut self) -> io::Result<Option<Vec<u8>>> {
        let _lock = self.lock()?;
        let bytes = self.read_checkpoint()?;
        // A published file was synced before rename. Only the directory update
        // can still be pending after an interrupted commit.
        self.directory_file.sync_all()?;
        Ok(bytes)
    }

    fn commit(&mut self, expected: Option<&[u8]>, next: &[u8]) -> io::Result<CommitStatus> {
        let _lock = self.lock()?;
        let current = self.read_checkpoint()?;
        if current.as_deref() != expected {
            // Confirm a competing replacement that may still be pending.
            self.directory_file.sync_all()?;
            return Ok(CommitStatus::Changed);
        }
        if next.len() > self.max_checkpoint_bytes {
            return Err(checkpoint_too_large(ErrorKind::InvalidInput));
        }

        let staged_path = self.directory.join(STAGED);
        if regular_slot(&staged_path)?.is_some() {
            // With the lock held, this is staging left by an interrupted commit.
            fs::remove_file(&staged_path)?;
        }
        let mut staged = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&staged_path)?;
        staged.write_all(next)?;
        staged.sync_all()?;
        fs::rename(staged_path, self.directory.join(CHECKPOINT))?;
        self.directory_file.sync_all()?;
        Ok(CommitStatus::Committed)
    }
}

fn regular_slot(path: &Path) -> io::Result<Option<Metadata>> {
    match fs::symlink_metadata(path) {
        Ok(metadata) if metadata.is_file() && metadata.nlink() == 1 => Ok(Some(metadata)),
        Ok(_) => Err(io::Error::new(
            ErrorKind::InvalidData,
            std::format!("{} must be a single-linked regular file", path.display()),
        )),
        Err(error) if error.kind() == ErrorKind::NotFound => Ok(None),
        Err(error) => Err(error),
    }
}

fn checkpoint_too_large(kind: ErrorKind) -> io::Error {
    io::Error::new(kind, "checkpoint exceeds the configured byte limit")
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::fd::OwnedFd;
    use std::os::unix::fs::{DirBuilderExt, symlink};
    use std::os::unix::net::UnixStream;
    use std::sync::Barrier;
    use std::sync::atomic::{AtomicUsize, Ordering};

    struct Directory(PathBuf);

    impl Directory {
        fn new() -> Self {
            static SERIAL: AtomicUsize = AtomicUsize::new(0);
            let parent = std::env::temp_dir();
            loop {
                let path = parent.join(std::format!(
                    "rhapsode-checkpoints-{}-{}",
                    std::process::id(),
                    SERIAL.fetch_add(1, Ordering::Relaxed)
                ));
                match fs::DirBuilder::new().mode(0o700).create(&path) {
                    Ok(()) => {
                        let directory = Self(path);
                        File::open(&parent).unwrap().sync_all().unwrap();
                        return directory;
                    }
                    Err(error) if error.kind() == ErrorKind::AlreadyExists => (),
                    Err(error) => panic!("cannot create {}: {error}", path.display()),
                }
            }
        }

        fn open(&self, limit: usize) -> FileStore {
            FileStore::open(&self.0, limit).unwrap()
        }
    }

    impl Drop for Directory {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn publish_without_directory_sync(store: &FileStore, bytes: &[u8]) {
        let _lock = store.lock().unwrap();
        let staged_path = store.directory.join(STAGED);
        let mut staged = File::create(&staged_path).unwrap();
        staged.write_all(bytes).unwrap();
        staged.sync_all().unwrap();
        fs::rename(staged_path, store.directory.join(CHECKPOINT)).unwrap();
    }

    #[test]
    fn compares_exact_bytes_across_reopened_handles() {
        let dir = Directory::new();
        let mut store = dir.open(16);
        assert_eq!(store.load().unwrap(), None);
        let inode = fs::metadata(dir.0.join(LOCK)).unwrap().ino();
        assert_eq!(store.commit(None, b"old").unwrap(), CommitStatus::Committed);
        drop(store);

        let mut store = dir.open(16);
        assert_eq!(store.load().unwrap().as_deref(), Some(b"old".as_slice()));
        assert_eq!(
            store.commit(Some(b"Old"), b"new").unwrap(),
            CommitStatus::Changed
        );
        assert_eq!(
            store.commit(Some(b"old"), b"new").unwrap(),
            CommitStatus::Committed
        );
        drop(store);
        assert_eq!(
            dir.open(16).load().unwrap().as_deref(),
            Some(b"new".as_slice())
        );
        assert_eq!(fs::metadata(dir.0.join(LOCK)).unwrap().ino(), inode);
    }

    #[test]
    fn recovers_initialization_with_abandoned_staging() {
        let dir = Directory::new();
        let mut store = dir.open(16);
        let staged_path = dir.0.join(STAGED);
        fs::write(&staged_path, b"partial").unwrap();

        assert_eq!(store.load().unwrap(), None);
        assert_eq!(
            store.commit(Some(b""), b"other").unwrap(),
            CommitStatus::Changed
        );
        assert_eq!(fs::read(&staged_path).unwrap(), b"partial");
        assert_eq!(store.commit(None, b"").unwrap(), CommitStatus::Committed);
        assert!(!staged_path.exists());
        assert_eq!(store.load().unwrap(), Some(Vec::new()));
        assert_eq!(store.commit(None, b"other").unwrap(), CommitStatus::Changed);
    }

    #[test]
    fn resolves_a_visible_rename_after_interruption() {
        let dir = Directory::new();
        let mut store = dir.open(16);
        assert_eq!(store.commit(None, b"old").unwrap(), CommitStatus::Committed);
        publish_without_directory_sync(&store, b"new");

        assert_eq!(store.load().unwrap().as_deref(), Some(b"new".as_slice()));
        assert_eq!(
            store.commit(Some(b"old"), b"other").unwrap(),
            CommitStatus::Changed
        );
    }

    #[test]
    fn every_answer_requires_a_confirmed_directory_state() {
        let dir = Directory::new();
        let first = dir.open(16);
        let mut second = dir.open(16);
        publish_without_directory_sync(&first, b"first");

        let (socket, _peer) = UnixStream::pair().unwrap();
        let unsyncable = File::from(OwnedFd::from(socket));
        let expected_error = unsyncable.sync_all().unwrap_err().raw_os_error();
        let directory = std::mem::replace(&mut second.directory_file, unsyncable);
        for error in [
            second.load().unwrap_err(),
            second.commit(None, b"second").unwrap_err(),
            second.commit(Some(b"first"), b"first").unwrap_err(),
        ] {
            assert_eq!(error.raw_os_error(), expected_error);
        }

        second.directory_file = directory;
        assert_eq!(
            second.commit(None, b"second").unwrap(),
            CommitStatus::Changed
        );
        assert_eq!(second.load().unwrap().as_deref(), Some(b"first".as_slice()));
    }

    #[test]
    fn enforces_bounds_without_replacing_the_head() {
        let dir = Directory::new();
        let mut store = dir.open(3);
        assert_eq!(store.commit(None, b"abc").unwrap(), CommitStatus::Committed);
        assert_eq!(
            store.commit(Some(b"abc"), b"abcd").unwrap_err().kind(),
            ErrorKind::InvalidInput
        );
        let mut smaller_store = dir.open(2);
        assert_eq!(
            smaller_store.load().unwrap_err().kind(),
            ErrorKind::InvalidData
        );
        assert_eq!(
            smaller_store.commit(Some(b"abc"), b"x").unwrap_err().kind(),
            ErrorKind::InvalidData
        );
        assert_eq!(store.load().unwrap().as_deref(), Some(b"abc".as_slice()));
    }

    #[test]
    fn only_one_competing_handle_commits() {
        let dir = Directory::new();
        let mut first = dir.open(16);
        let mut second = dir.open(16);
        let start = Barrier::new(2);
        let outcomes = std::thread::scope(|scope| {
            let first = scope.spawn(|| {
                start.wait();
                first.commit(None, b"first").unwrap()
            });
            let second = scope.spawn(|| {
                start.wait();
                second.commit(None, b"second").unwrap()
            });
            (first.join().unwrap(), second.join().unwrap())
        });
        let winner: &[u8] = match outcomes {
            (CommitStatus::Committed, CommitStatus::Changed) => b"first",
            (CommitStatus::Changed, CommitStatus::Committed) => b"second",
            _ => panic!("expected one initializer to commit, got {outcomes:?}"),
        };
        assert_eq!(first.load().unwrap().as_deref(), Some(winner));
    }

    #[test]
    fn refuses_links_in_reserved_slots() {
        let dir = Directory::new();
        let unrelated = dir.0.join("unrelated");
        fs::write(&unrelated, b"preserve").unwrap();
        let lock_path = dir.0.join(LOCK);
        symlink(&unrelated, &lock_path).unwrap();
        assert_eq!(
            FileStore::open(&dir.0, 16).unwrap_err().kind(),
            ErrorKind::InvalidData
        );
        fs::remove_file(lock_path).unwrap();

        let mut store = dir.open(16);
        let checkpoint_path = dir.0.join(CHECKPOINT);
        symlink(&unrelated, &checkpoint_path).unwrap();
        assert_eq!(store.load().unwrap_err().kind(), ErrorKind::InvalidData);
        assert_eq!(
            store.commit(None, b"new").unwrap_err().kind(),
            ErrorKind::InvalidData
        );
        fs::remove_file(checkpoint_path).unwrap();

        let staged_path = dir.0.join(STAGED);
        fs::hard_link(&unrelated, &staged_path).unwrap();
        assert_eq!(
            store.commit(None, b"new").unwrap_err().kind(),
            ErrorKind::InvalidData
        );
        assert_eq!(fs::read(staged_path).unwrap(), b"preserve");
        assert_eq!(fs::read(unrelated).unwrap(), b"preserve");
        assert_eq!(store.load().unwrap(), None);
    }
}
