use alloc::vec::Vec;
use core::fmt;
use std::fs::{self, File, Metadata, OpenOptions};
use std::io::{self, ErrorKind, Read, Write};
use std::os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};

use super::{CommitStatus, Store};

const CHECKPOINT: &str = "checkpoint";
const STAGED: &str = ".checkpoint.tmp";
const LOCK: &str = ".lock";

// How many bytes an append reads at a time to compare the checkpoint.
const COMPARED: usize = 64 * 1024;

/// A Unix checkpoint store backed by a single directory.
///
/// Use an existing private directory with a durable entry. The storage stack
/// must support durable file and directory sync, exclusive advisory locks
/// across processes, and crash-atomic same-directory replacement. A crash
/// after rename and before directory sync completes must leave the previous
/// synced checkpoint or the complete replacement. Absence is also valid
/// during an interrupted first publication. A synced append must survive at
/// its full length, and an interrupted one must leave the bytes before it
/// intact. The caller supplies these provisioning guarantees.
/// Keep the resolved directory path in place while any handle is open. The
/// entries `checkpoint`, `.checkpoint.tmp`, and `.lock` are reserved for this
/// store. All access to the checkpoint must use this store's locking protocol.
///
/// A writer's first commit replaces the file. Later ones append a record, or
/// replace the file again once its records have grown. A record cut short by a
/// crash was never acknowledged, and is ignored. One that fails a checksum is
/// refused like any damage, because dropping an acknowledged one would issue
/// its dots twice. A file system that lengthens a file before it stores the
/// bytes can leave such a record after a power loss. Then restore the exact
/// latest bytes, or retire the station and carry its peers' history into a new
/// generation. Cut the record off only if its commit is known to have never
/// been acknowledged.
pub struct FileStore {
    directory: PathBuf,
    directory_file: File,
    max_checkpoint_bytes: usize,
    // The file that this handle last wrote, once the synced directory names it.
    // While it is open, no other file can take its inode.
    confirmed: Option<File>,
    // Reusable scratch buffer (up to `COMPARED` bytes) for append prefix checks.
    compare: Vec<u8>,
}

impl fmt::Debug for FileStore {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Omit `compare` so formatting never discloses checkpoint or document bytes.
        f.debug_struct("FileStore")
            .field("directory", &self.directory)
            .field("max_checkpoint_bytes", &self.max_checkpoint_bytes)
            .field("confirmed", &self.confirmed.is_some())
            .finish_non_exhaustive()
    }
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
            confirmed: None,
            compare: Vec::new(),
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
        lock.0.sync_all()?;
        store.directory_file.sync_all()?;
        Ok(store)
    }

    fn lock(&self) -> io::Result<Lock> {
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
        Ok(Lock(file))
    }

    fn read_checkpoint(&self) -> io::Result<Option<(File, Vec<u8>)>> {
        let path = self.directory.join(CHECKPOINT);
        let Some(metadata) = regular_slot(&path)? else {
            return Ok(None);
        };
        let limit = self.max_checkpoint_bytes as u64;
        if metadata.len() > limit {
            return Err(checkpoint_too_large(ErrorKind::InvalidData));
        }
        let expected_len = usize::try_from(metadata.len())
            .map_err(|_| checkpoint_too_large(ErrorKind::InvalidData))?;
        let file = File::open(path)?;
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(expected_len)
            .map_err(|_| io::Error::new(ErrorKind::OutOfMemory, "cannot reserve checkpoint"))?;
        (&file)
            .take(limit.saturating_add(1))
            .read_to_end(&mut bytes)?;
        if bytes.len() > self.max_checkpoint_bytes {
            return Err(checkpoint_too_large(ErrorKind::InvalidData));
        }
        Ok(Some((file, bytes)))
    }

    // Settles what an interrupted commit can leave pending: a rename, or the
    // bytes and length of an append.
    fn confirm(&mut self, current: Option<File>) -> io::Result<()> {
        self.confirmed = None;
        if let Some(file) = current {
            file.sync_all()?;
        }
        self.directory_file.sync_all()
    }

    // Opens the checkpoint for appending if it holds exactly `expected`.
    fn open_unchanged(&mut self, expected: &[u8]) -> io::Result<Option<File>> {
        let path = self.directory.join(CHECKPOINT);
        if regular_slot(&path)?.is_none_or(|slot| slot.len() != expected.len() as u64) {
            return Ok(None);
        }
        let mut file = OpenOptions::new().read(true).write(true).open(path)?;
        let need = expected.len().min(COMPARED);
        if self.compare.len() < need {
            let target = self.max_checkpoint_bytes.min(COMPARED);
            self.compare
                .try_reserve_exact(target - self.compare.len())
                .map_err(|_| {
                    io::Error::new(ErrorKind::OutOfMemory, "cannot reserve compare buffer")
                })?;
            self.compare.resize(target, 0);
        }
        for chunk in expected.chunks(COMPARED) {
            let stored = &mut self.compare[..chunk.len()];
            file.read_exact(stored)?;
            if stored != chunk {
                return Ok(None);
            }
        }
        Ok(Some(file))
    }

    // Replaces the checkpoint. The caller holds the lock.
    fn publish(&mut self, next: &[u8]) -> io::Result<()> {
        self.confirmed = None;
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
        let renamed = staged
            .write_all(next)
            .and_then(|()| staged.sync_all())
            .and_then(|()| fs::rename(&staged_path, self.directory.join(CHECKPOINT)));
        if let Err(error) = renamed {
            // This call created the file. If it cannot be removed, the next
            // commit does so, and the first error is the one to report.
            let _ = fs::remove_file(&staged_path);
            return Err(error);
        }
        self.directory_file.sync_all()?;
        self.confirmed = Some(staged);
        Ok(())
    }
}

impl Store for FileStore {
    type Error = io::Error;

    fn load(&mut self) -> io::Result<Option<Vec<u8>>> {
        let _lock = self.lock()?;
        let (file, bytes) = self.read_checkpoint()?.unzip();
        self.confirm(file)?;
        Ok(bytes)
    }

    fn commit(&mut self, expected: Option<&[u8]>, next: &[u8]) -> io::Result<CommitStatus> {
        let _lock = self.lock()?;
        let (file, bytes) = self.read_checkpoint()?.unzip();
        if bytes.as_deref() != expected {
            self.confirm(file)?;
            return Ok(CommitStatus::Changed);
        }
        if next.len() > self.max_checkpoint_bytes {
            return Err(checkpoint_too_large(ErrorKind::InvalidInput));
        }
        self.publish(next)?;
        Ok(CommitStatus::Committed)
    }

    fn append(&mut self, expected: &[u8], tail: &[u8]) -> io::Result<bool> {
        if expected.len().saturating_add(tail.len()) > self.max_checkpoint_bytes {
            return Ok(false);
        }
        let _lock = self.lock()?;
        // Nothing is written yet, so a commit can report what is wrong here.
        let Ok(Some(file)) = self.open_unchanged(expected) else {
            return Ok(false);
        };
        // A rename that was never synced could take the append with it.
        let id = |file: &File| file.metadata().map(|data| (data.dev(), data.ino()));
        let confirmed = self.confirmed.take();
        if confirmed.as_ref().map(id).transpose()? != Some(id(&file)?) {
            self.directory_file.sync_all()?;
        }
        extend(&file, expected.len() as u64, tail)?;
        self.confirmed = Some(file);
        Ok(true)
    }
}

// Adds a synced tail behind the first `len` bytes, or cuts off what arrived.
fn extend(file: &File, len: u64, tail: &[u8]) -> io::Result<()> {
    let extended = file.write_all_at(tail, len).and_then(|()| file.sync_all());
    if extended.is_err() {
        // Nobody has read the tail yet. Left in place, a later sync could
        // confirm bytes that this one has lost. If it cannot be cut off
        // either, the outcome is whatever the next load finds.
        let _ = file.set_len(len);
    }
    extended
}

/// Exclusive use of the directory until this is dropped.
struct Lock(File);

impl Drop for Lock {
    fn drop(&mut self) {
        // A child forked meanwhile shares this open file, so closing it here
        // would leave the lock with the child. A failed unlock is not reported:
        // the guarded work is already decided, and others at worst keep waiting.
        let _ = self.0.unlock();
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
    use alloc::{string::String, vec};
    use std::os::fd::OwnedFd;
    use std::os::unix::fs::{DirBuilderExt, symlink};
    use std::os::unix::net::UnixStream;
    use std::process::Command;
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

        fn names(&self) -> Vec<String> {
            let mut names: Vec<_> = fs::read_dir(&self.0)
                .unwrap()
                .map(|entry| entry.unwrap().file_name().into_string().unwrap())
                .collect();
            names.sort_unstable();
            names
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
    fn debug_format_omits_compare_buffer_bytes() {
        let dir = Directory::new();
        let mut store = dir.open(1024);
        let head = b"CHECKPOINT_PAYLOAD_MARKER_0123456789";
        assert_eq!(store.commit(None, head).unwrap(), CommitStatus::Committed);
        assert!(store.append(head, b"_TAIL").unwrap());
        let formatted = std::format!("{store:?}");
        assert!(!formatted.contains("CHECKPOINT_PAYLOAD_MARKER"));
        // Verify the byte array itself (ASCII 'C' = 67, 'H' = 72, 'E' = 69) is absent.
        assert!(!formatted.contains("67, 72, 69"));
        assert!(
            formatted.len() < 512,
            "unexpectedly large Debug output: {formatted}"
        );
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

    /// Runs a test again as a child that may only write small files.
    fn rerun_limited(name: &str, dir: &Directory) {
        let child = Command::new("sh")
            .args(["-c", "trap '' XFSZ; ulimit -f 8; exec \"$@\"", "sh"])
            .arg(std::env::current_exe().unwrap())
            .args(["--exact", &std::format!("durable::file::tests::{name}")])
            .env(LIMITED, &dir.0)
            .output()
            .unwrap();
        let report = String::from_utf8_lossy(&child.stdout);
        assert!(report.contains("1 passed"), "{report}");
    }

    const LIMITED: &str = "RHAPSODE_TEST_SIZE_LIMITED";
    // No room for this under any unit that a shell counts blocks in.
    const OVERSIZED: &[u8] = &[7; 1 << 20];

    #[test]
    fn a_failed_write_leaves_no_staging() {
        if let Some(path) = std::env::var_os(LIMITED) {
            let mut store = FileStore::open(Path::new(&path), OVERSIZED.len()).unwrap();
            let error = store.commit(Some(b"old"), OVERSIZED).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::FileTooLarge);
            return;
        }
        let dir = Directory::new();
        let mut store = dir.open(OVERSIZED.len());
        assert_eq!(store.commit(None, b"old").unwrap(), CommitStatus::Committed);
        fs::write(dir.0.join("unrelated"), b"preserve").unwrap();

        rerun_limited("a_failed_write_leaves_no_staging", &dir);
        assert_eq!(dir.names(), [LOCK, CHECKPOINT, "unrelated"]);
        assert_eq!(store.load().unwrap().as_deref(), Some(b"old".as_slice()));
        assert_eq!(
            store.commit(Some(b"old"), OVERSIZED).unwrap(),
            CommitStatus::Committed
        );
    }

    #[test]
    fn a_failed_append_gives_back_its_space() {
        let limit = 2 * OVERSIZED.len();
        if let Some(path) = std::env::var_os(LIMITED) {
            let mut store = FileStore::open(Path::new(&path), limit).unwrap();
            store.commit(None, b"old").unwrap();
            assert!(store.append(b"old", b"+").unwrap());
            let error = store.append(b"old+", OVERSIZED).unwrap_err();
            assert_eq!(error.kind(), ErrorKind::FileTooLarge);
            return;
        }
        let dir = Directory::new();
        rerun_limited("a_failed_append_gives_back_its_space", &dir);
        assert_eq!(fs::read(dir.0.join(CHECKPOINT)).unwrap(), b"old+");
        let mut store = dir.open(limit);
        assert_eq!(store.load().unwrap().as_deref(), Some(b"old+".as_slice()));
    }

    #[test]
    fn an_append_compares_every_byte() {
        // Three reads, the last of a single byte.
        let head = vec![1; 2 * COMPARED + 1];
        let limit = head.len() + 1;
        let dir = Directory::new();
        let (mut store, mut other) = (dir.open(limit), dir.open(limit));
        assert!(!store.append(&head, b"+").unwrap());
        assert!(!dir.0.join(CHECKPOINT).exists());
        store.commit(None, &head).unwrap();

        for at in [0, COMPARED - 1, COMPARED, 2 * COMPARED] {
            let mut expected = head.clone();
            expected[at] = 2;
            assert!(!store.append(&expected, b"+").unwrap(), "{at}");
        }
        assert!(!store.append(&head[1..], b"+").unwrap());
        assert!(!store.append(&[], b"+").unwrap());
        assert!(!store.append(&head, b"++").unwrap());
        assert_eq!(fs::read(dir.0.join(CHECKPOINT)).unwrap(), head);

        assert!(store.append(&head, b"+").unwrap());
        assert!(!other.append(&head, b"-").unwrap());
        let extended = [head.as_slice(), b"+"].concat();
        assert_eq!(other.load().unwrap(), Some(extended));
    }

    #[test]
    fn nothing_that_cannot_be_synced_is_confirmed() {
        let dir = Directory::new();
        let mut store = dir.open(16);
        // The null device takes every write and refuses to sync.
        let null = || OpenOptions::new().write(true).open("/dev/null").unwrap();
        assert!(extend(&null(), 0, b"+").is_err());
        assert!(store.confirm(Some(null())).is_err());
        assert!(store.confirmed.is_none());
        assert!(store.confirm(None).is_ok());
    }

    #[test]
    fn a_failed_rename_leaves_no_staging() {
        let dir = Directory::new();
        let mut store = dir.open(16);
        let checkpoint_path = dir.0.join(CHECKPOINT);
        fs::create_dir(&checkpoint_path).unwrap();
        let _lock = store.lock().unwrap();
        assert_eq!(
            store.publish(b"new").unwrap_err().kind(),
            ErrorKind::IsADirectory
        );
        assert_eq!(dir.names(), [LOCK, CHECKPOINT]);
        assert!(checkpoint_path.is_dir());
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
            second.append(b"first", b"+").unwrap_err(),
            second.commit(Some(b"first"), b"first").unwrap_err(),
            second.append(b"first", b"+").unwrap_err(),
        ] {
            assert_eq!(error.raw_os_error(), expected_error);
        }
        assert_eq!(fs::read(dir.0.join(CHECKPOINT)).unwrap(), b"first");

        second.directory_file = directory;
        assert_eq!(
            second.commit(None, b"second").unwrap(),
            CommitStatus::Changed
        );
        assert_eq!(second.load().unwrap().as_deref(), Some(b"first".as_slice()));
    }

    #[test]
    fn an_append_syncs_the_directory_once_for_each_file() {
        let dir = Directory::new();
        let mut store = dir.open(16);
        let other = dir.open(16);
        store.commit(None, b"a").unwrap();
        let (socket, _peer) = UnixStream::pair().unwrap();
        let unsyncable = File::from(OwnedFd::from(socket));
        let directory = std::mem::replace(&mut store.directory_file, unsyncable);
        assert!(store.append(b"a", b"b").unwrap());
        assert!(store.append(b"ab", b"c").unwrap());

        // Another handle replaced the file with the same bytes.
        publish_without_directory_sync(&other, b"abc");
        store.append(b"abc", b"d").unwrap_err();
        assert_eq!(fs::read(dir.0.join(CHECKPOINT)).unwrap(), b"abc");
        store.directory_file = directory;
        assert!(store.append(b"abc", b"d").unwrap());
        assert_eq!(store.load().unwrap().as_deref(), Some(b"abcd".as_slice()));
    }

    #[test]
    fn only_a_file_of_its_own_is_kept_open() {
        let dir = Directory::new();
        let (mut store, mut other) = (dir.open(16), dir.open(16));
        store.commit(None, b"a").unwrap();
        assert!(store.confirmed.is_some());
        other.commit(Some(b"a"), b"b").unwrap();
        assert_eq!(store.commit(None, b"c").unwrap(), CommitStatus::Changed);
        assert!(store.confirmed.is_none());

        assert!(store.append(b"b", b"c").unwrap());
        assert!(store.confirmed.is_some());
        store.load().unwrap();
        assert!(store.confirmed.is_none());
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

    // A forked child holds such a copy until it exits.
    #[test]
    fn a_copied_lock_descriptor_does_not_keep_the_lock() {
        let dir = Directory::new();
        let store = dir.open(16);
        let lock = store.lock().unwrap();
        let _copy = lock.0.try_clone().unwrap();
        let other = File::open(dir.0.join(LOCK)).unwrap();
        assert!(other.try_lock().is_err());
        drop(lock);
        // Fails at once where a commit would wait for good.
        other.try_lock().unwrap();
        other.unlock().unwrap();
        assert_eq!(
            dir.open(16).commit(None, b"new").unwrap(),
            CommitStatus::Committed
        );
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

    #[test]
    fn durable_text_recovers_after_unsynced_rename_and_dir_sync_faults() {
        use core::num::NonZeroU32;

        use crate::Writer;
        use crate::durable::{DurableError, DurableText, Manifest, OperationId};
        use crate::text::{DocumentId, TextLimits};

        struct DirFaultStore {
            inner: FileStore,
            fail_next_dir_sync: bool,
            fail_all_dir_syncs: bool,
        }

        impl DirFaultStore {
            fn with_dir_fd<T>(
                &mut self,
                break_dir: bool,
                f: impl FnOnce(&mut FileStore) -> T,
            ) -> T {
                if !break_dir {
                    return f(&mut self.inner);
                }
                let (socket, _peer) = UnixStream::pair().unwrap();
                let unsyncable = File::from(OwnedFd::from(socket));
                let saved = std::mem::replace(&mut self.inner.directory_file, unsyncable);
                let result = f(&mut self.inner);
                self.inner.directory_file = saved;
                result
            }
        }

        impl Store for DirFaultStore {
            type Error = io::Error;

            fn load(&mut self) -> io::Result<Option<Vec<u8>>> {
                let fail = self.fail_all_dir_syncs;
                self.with_dir_fd(fail, Store::load)
            }

            fn commit(&mut self, expected: Option<&[u8]>, next: &[u8]) -> io::Result<CommitStatus> {
                let fail = self.fail_all_dir_syncs || std::mem::take(&mut self.fail_next_dir_sync);
                self.with_dir_fd(fail, |store| store.commit(expected, next))
            }

            fn append(&mut self, expected: &[u8], tail: &[u8]) -> io::Result<bool> {
                let fail = self.fail_all_dir_syncs || std::mem::take(&mut self.fail_next_dir_sync);
                self.with_dir_fd(fail, |store| store.append(expected, tail))
            }
        }

        let dir = Directory::new();
        let limits = TextLimits::MAX.with_max_retained(16);
        let manifest = Manifest::empty(DocumentId(7), [(1, 8)].into(), limits, 8).unwrap();
        let id = |n| OperationId::new(NonZeroU32::new(n).unwrap());

        let store = DirFaultStore {
            inner: dir.open(65_536),
            fail_next_dir_sync: false,
            fail_all_dir_syncs: false,
        };
        let mut writer =
            DurableText::create(manifest.clone(), Writer::assume_exclusive(1), store).unwrap();
        writer
            .insert(id(1), writer.view_version(), 0, "ab")
            .unwrap();
        // Reloading drops journal ownership so the next commit performs a full staged rename.
        writer.reload().unwrap();
        let view = writer.view_version();

        // Fail directory sync right after rename completes.
        writer.store.fail_all_dir_syncs = true;
        assert!(matches!(
            writer.replace(id(2), view, 1..2, "🦉"),
            Err(DurableError::OutcomeUnknown(_))
        ));
        assert!(!dir.0.join(STAGED).exists());
        assert_eq!(writer.text(), "ab");
        // While directory sync keeps failing, reload must report LoadFailed and stay inactive.
        assert!(matches!(writer.reload(), Err(DurableError::LoadFailed(_))));
        assert!(matches!(
            writer.replace(id(2), view, 1..2, "🦉"),
            Err(DurableError::Inactive)
        ));

        // Once directory sync works, reload confirms the renamed checkpoint and replay is idempotent.
        writer.store.fail_all_dir_syncs = false;
        writer.reload().unwrap();
        assert_eq!(writer.text(), "a🦉");
        let receipt = writer
            .receipt(id(2), view, &(1..2), "🦉")
            .unwrap()
            .expect("rename landed before directory sync failed");
        assert_eq!(writer.replace(id(2), view, 1..2, "🦉").unwrap(), receipt);
        assert_eq!(writer.view_version().revision, 2);

        // Next commit replaces head cleanly (confirmed inode is now tracked), then another handle
        // replaces the file with identical bytes without directory sync; append must fail before
        // writing when directory sync fails.
        let view3 = writer.view_version();
        let r3 = writer.insert(id(3), view3, 2, "!").unwrap();
        assert_eq!(r3.debit(), 1);
        let bytes = fs::read(dir.0.join(CHECKPOINT)).unwrap();
        let other = dir.open(65_536);
        publish_without_directory_sync(&other, &bytes);

        let view4 = writer.view_version();
        writer.store.fail_next_dir_sync = true;
        assert!(matches!(
            writer.insert(id(4), view4, 3, "?"),
            Err(DurableError::OutcomeUnknown(_))
        ));
        // Nothing was appended before directory sync succeeded.
        assert_eq!(fs::read(dir.0.join(CHECKPOINT)).unwrap(), bytes);
        writer.reload().unwrap();
        assert_eq!(writer.receipt(id(4), view4, &(3..3), "?").unwrap(), None);
        let r4 = writer.insert(id(4), view4, 3, "?").unwrap();
        assert_eq!(writer.insert(id(4), view4, 3, "?").unwrap(), r4);
        assert_eq!(writer.text(), "a🦉!?");
    }
}
