//! Append-only files of JSON records, one per line, that outlive a crash in the middle of a write.

use std::borrow::Cow;
use std::collections::BTreeSet;
use std::fmt;
use std::fs::{self, File, OpenOptions, TryLockError};
use std::io::{self, ErrorKind, Read, Seek, SeekFrom, Write};
use std::ops::{Deref, DerefMut};
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

use anna::log::{End, Reader, Record};
use anna::shape::Shape;
use serde::Serialize;
use sha2::{Digest, Sha256};

pub(crate) use directory::{Directory, Entry, Partial};
pub(crate) use next::{Due, Recorded, Said, Step, is_next};

mod directory;
mod next;

/// The longest record that is written. No [`Recorded::SHAPE`] allows a longer one.
const LONGEST: usize = 1024 * 1024;

/// The longest line that is read, and so how much of a file without newlines is held at once. Older
/// versions wrote all that a request brought, which a configuration file limits to 16 MiB. A program
/// that set a higher limit, or used the ledger by itself, may have written longer lines.
const LONGEST_HELD: usize = 32 * LONGEST;

/// How much of its end a journal is checked for before and after a write, however long its last
/// record is: the caller may hold a lock, on a thread that serves other requests too.
const END: usize = 64 * 1024;

/// The file behind one ledger.
///
/// A record is acknowledged only once it and its newline are synced, so what a crash cuts short was
/// not, and [`Journal::open`] moves it to a file of its own, or leaves it to a person where it cannot
/// tell. The journal is locked while it is read, repaired, or appended to, so no other process's
/// half-written record is taken for one.
///
/// Whoever does not take the lock can still move or replace the files. That is looked for before
/// anything is cut and before a record is acknowledged, but no file system checks and acts in one
/// step, so a replacement in the very moment between the two goes unseen until the next check. Nor is
/// a name synced that such a one gave the same file since this process found it.
///
/// What is on the way to a journal can only be synced if its absolute path, with every link in it
/// followed, is not longer than the system takes. This is looked at when one is opened that has records
/// and may be written to, and else before the first record that is added, and one with a longer path is
/// refused then, even if a shorter one leads there. One that may only be read is replayed all the same.
/// It cannot be looked at while this process works below a directory that it may not pass. A journal
/// takes records then, also later on if it stays open, and they are kept, but it may have to be moved to
/// a shorter path before it can be opened again. One is refused there too if that directory is so many
/// levels up that `../..` and so on is longer than the system takes.
#[derive(Clone, Debug)]
pub(crate) struct Journal {
    path: PathBuf,
    /// [`Recorded::SHAPE`] of its records.
    shape: Shape,
    /// Bytes acknowledged. A file that is longer or shorter, or that ends otherwise, is not the one
    /// this ledger continues.
    len: u64,
    end: Ending,
    /// The file that holds them, kept open so that no other can pass for it. An empty journal has
    /// none, and can still be created or replaced.
    file: Option<Arc<File>>,
    /// Its [`lasting_name`].
    name: Option<PathBuf>,
    /// Whether the directory was synced since the file was created.
    linked: bool,
    closed: Option<Closed>,
}

/// Why a journal takes no more records until it is opened again.
#[derive(Clone, Debug)]
enum Closed {
    /// It is not as this process left it.
    Changed,
    /// Nobody can say whether it holds a record that was refused.
    Uncertain(String),
    /// Its last line has no newline, and could not be given one.
    ReadOnly,
}

impl Journal {
    /// Has `ledger` replay every record, then repairs the end of the file if a crash cut it short.
    ///
    /// An error of the ledger's leaves the file as it is, and so does a part of a record that the ledger
    /// would not have written, as far as that can be told. A whole record is one with or without its
    /// newline, as it was for earlier versions. An error after the repair began leaves every whole
    /// record there, and what a crash left of one there or in its own file, so the next start can
    /// go on from either. A missing file is an empty journal, created by the first append.
    pub(crate) fn open<T: Recorded>(
        path: PathBuf,
        mut ledger: impl FnMut(Step<'_, T>) -> Result<(), String>,
    ) -> Result<Self, String> {
        // Whatever starts such a record can then go on to a whole one that may be written.
        const { assert!(T::SHAPE.longest() <= LONGEST) };
        let failed = |doing| {
            let failed = JournalError::io(&path, doing);
            move |error| failed(error).for_operator()
        };
        let mut journal = Self {
            path: path.clone(),
            shape: T::SHAPE,
            len: 0,
            end: Ending::default(),
            file: None,
            name: None,
            linked: false,
            closed: None,
        };
        let Some((file, writable, name)) = open_for_repair(&path).map_err(failed("open"))? else {
            return Ok(journal);
        };
        // NFS lets only those who may write have a lock to themselves.
        let try_lock = if writable {
            File::try_lock
        } else {
            File::try_lock_shared
        };
        let mut file = lock(file, try_lock).map_err(failed("lock"))?;
        // Until it is known whether it can be replaced.
        journal.name = name;

        let mut verify = |end: &mut Ending, record: Record<'_>, is_ended| {
            // A field that the ledger ignores is not decoded, so nothing else would notice.
            let text = std::str::from_utf8(record.bytes).map_err(|error| {
                let error = format!("line {}: {error}", record.number);
                failed("read")(io::Error::new(ErrorKind::InvalidData, error))
            })?;
            let bytes = text.trim().as_bytes();
            end.go_on(record.bytes);
            end.go_on(b"\n");
            if bytes.is_empty() {
                return Ok(());
            }
            let record = Record { bytes, ..record };
            ledger(Step::Replay { record, is_ended })
        };
        let held = file.metadata().map_err(failed("measure"))?;
        let mut log = Reader::new(LONGEST_HELD);
        let too_long = |error| failed("read")(io::Error::new(ErrorKind::InvalidData, error));
        let mut buffer = vec![0; 64 * 1024];
        let mut len = 0;
        let mut all = Sha256::new();
        loop {
            let read = match file.read(&mut buffer) {
                Ok(0) => break,
                Ok(read) => read,
                Err(error) if error.kind() == ErrorKind::Interrupted => continue,
                Err(error) => return Err(failed("read")(error)),
            };
            len += read as u64;
            if len > held.len() {
                return Err(journal.refusal(&Closed::Changed).for_operator());
            }
            all.update(&buffer[..read]);
            let mut piece = &buffer[..read];
            while let Some(record) = log.next_record(&mut piece).map_err(too_long)? {
                verify(&mut journal.end, record, true)?;
            }
        }

        // What no newline follows, which may be repaired only as it is judged here.
        let mut tail = Vec::new();
        let how = log
            .finish(|bytes| {
                tail = bytes.to_vec();
                T::SHAPE.is_cut_short(bytes)
            })
            .map_err(too_long)?;
        journal.len = len - tail.len() as u64;
        let mut end = journal.end.clone();
        match how {
            End::Unended(record) => verify(&mut end, record, false)?,
            End::Torn { .. } => {
                let unlike = |why| {
                    let error = "its last record is unfinished, but not as a crash leaves one";
                    let error = io::Error::new(ErrorKind::InvalidData, format!("{error}{why}"));
                    failed("read")(error)
                };
                if !is_next(&tail, &mut ledger).map_err(|why| unlike(format!(": {why}")))? {
                    return Err(unlike(String::new()));
                }
            }
            _ => {}
        }
        // Whoever does not take the lock may have changed or replaced the file by now, wherever in
        // it. What was added since may be half of a record that is still being written.
        let all: [u8; 32] = all.finalize().into();
        if len != held.len()
            || digest_of(&mut file, len).map_err(failed("check"))? != all
            || !journal
                .continues(&mut file, &tail)
                .map_err(failed("check"))?
        {
            return Err(journal.refusal(&Closed::Changed).for_operator());
        }
        ledger(Step::Sync)?;
        let kept = journal.to_keep(&file).map_err(failed("open"))?;
        let mut moved = None;
        let is_ended = writable && matches!(how, End::Unended(_));
        match how {
            End::Clean => {}
            End::Torn { .. } if !writable => {
                let error = "its last record is unfinished, and it is read-only";
                return Err(failed("repair")(io::Error::other(error)));
            }
            End::Torn { .. } => {
                let mut options = OpenOptions::new();
                only_for_us(&mut options).map_err(failed("repair"))?;
                // Beside the file itself, should `path` be a link to it.
                let aside = fs::canonicalize(&path)
                    .and_then(|path| Beside::create(&path, "torn", &mut options))
                    .map_err(failed("repair"))?;
                journal
                    .move_tail(&mut file, &tail, &aside, all)
                    .map_err(failed("repair"))?;
                moved = Some((aside.path, tail.len()));
                tail.clear();
            }
            // No record may end up on the same line, nor follow this one if it is cut off.
            End::Unended(_) if !writable => journal.closed = Some(Closed::ReadOnly),
            End::Unended(_) => {
                file.write_all(b"\n").map_err(failed("repair"))?;
                (journal.len, journal.end) = (len + 1, end);
                tail.clear();
            }
        }
        // Even a whole record may not be on disk yet, if the crash came before its sync.
        let synced = if writable { sync(&file) } else { Ok(()) };
        // Even if that failed, as no later start finds what was moved.
        if let Some((kept_in, bytes)) = moved {
            tracing::warn!(
                target: "lupum::journal",
                journal = %path.display(),
                kept_in = %kept_in.display(),
                bytes,
                "moved the last journal record, which a crash left unfinished, out of the journal"
            );
        }
        synced.map_err(failed("sync"))?;
        if !journal
            .continues(&mut file, &tail)
            .map_err(failed("check"))?
        {
            return Err(journal.refusal(&Closed::Changed).for_operator());
        }
        if is_ended {
            tracing::warn!(
                target: "lupum::journal",
                journal = %path.display(),
                "ended the last line of the journal, which a crash left without its newline"
            );
        }
        // Nothing keeps an empty file from being replaced.
        if journal.len > 0 || !tail.is_empty() {
            journal.file = Some(kept);
            // Older versions did not. Whoever may not do it may still read, and every write tries
            // again. But no other error is told twice.
            journal.linked = writable
                && match sync_name(&path) {
                    Err(error) if error.kind() == ErrorKind::PermissionDenied => false,
                    synced => synced.map(|()| true).map_err(failed("sync the name of"))?,
                };
        } else {
            journal.name = None;
        }
        Ok(journal)
    }

    /// Writes `record` and syncs it.
    ///
    /// Each of its fields has to be what the ledger calls due for it, or a start after a crash takes
    /// what is left of it for damage.
    ///
    /// After an error the journal does not hold the record, unless the error is
    /// [`JournalError::Uncertain`].
    pub(crate) fn append(&mut self, record: &impl Serialize) -> Result<(), JournalError> {
        self.append_after(record, |_| Ok(()))
    }

    /// Runs `prepare` with the file locked and checked, then writes `record`. What `prepare` stores
    /// is safe from every other process that locks the journal, and is on disk before the record
    /// if `prepare` syncs it. It is given the file, which must not be among what it replaces.
    pub(crate) fn append_after(
        &mut self,
        record: &impl Serialize,
        prepare: impl FnOnce(&File) -> io::Result<()>,
    ) -> Result<(), JournalError> {
        // Reported here too, because not every caller passes it on.
        self.write(record, prepare)
            .inspect_err(|error| tracing::error!(target: "lupum::journal", "{error:#}"))
    }

    fn write(
        &mut self,
        record: &impl Serialize,
        prepare: impl FnOnce(&File) -> io::Result<()>,
    ) -> Result<(), JournalError> {
        if let Some(why) = &self.closed {
            return Err(self.refusal(why));
        }
        let path = self.path.clone();
        let failed = |doing| JournalError::io(&path, doing);
        let mut line = Line {
            bytes: Vec::new(),
            most: self.shape.longest(),
        };
        let encoded = serde_json::to_writer(&mut line, record);
        let mut line = match encoded {
            Ok(()) if self.shape.is_whole(&line.bytes) => line.bytes,
            Err(error) if !error.is_io() => {
                return Err(failed("encode a record for")(error.into()));
            }
            _ => return Err(JournalError::Unreadable { path }),
        };
        line.push(b'\n');

        match &self.file {
            // Whatever is there instead may not even open.
            Some(kept) => {
                if !self.leads_to(kept).map_err(failed("check"))? {
                    return Err(self.close(Closed::Changed));
                }
            }
            // The last try may have named one that was empty, and so replaced since.
            None => self.name = None,
        }
        let mut options = to_append();
        let file = match open_regular(&options, self.name.as_deref().unwrap_or(&path)) {
            // A vanished file must not start over unnoticed.
            Err(error) if error.kind() == ErrorKind::NotFound && self.file.is_none() => {
                create_directory(&parent_of(&path)).map_err(failed("create the directory of"))?;
                // Only a new file, and so not one that a link leads to.
                options.create_new(true).open(&path)
            }
            file => file,
        };
        let file = match (file, &self.file) {
            // It may have gone only after it was checked.
            (Err(_), Some(kept)) if matches!(self.leads_to(kept), Ok(false)) => {
                return Err(self.close(Closed::Changed));
            }
            (file, _) => file.map_err(failed("open"))?,
        };
        let mut file = lock(file, File::try_lock).map_err(failed("lock"))?;
        if !self.continues(&mut file, b"").map_err(failed("check"))? {
            return Err(self.close(Closed::Changed));
        }
        if !self.linked {
            sync_name(&path).map_err(failed("sync the name of"))?;
        }
        let kept = match &self.file {
            Some(kept) => Arc::clone(kept),
            None => {
                // From here on, so that no copy passes for it while it gets its first record.
                self.name = lasting_name(&path).map_err(failed("open"))?;
                self.to_keep(&file).map_err(failed("open"))?
            }
        };
        prepare(&file).map_err(failed("store what a record names in"))?;
        // That may have taken long, and whoever does not take the lock did not wait.
        if !self.continues(&mut file, b"").map_err(failed("check"))? {
            return Err(self.close(Closed::Changed));
        }

        let written = write_and_sync(&mut file, &line);
        self.settle(&mut file, &line, written)?;
        // Only now, as an empty file may be removed and created again before the next try.
        self.linked = true;
        self.file = Some(kept);
        Ok(())
    }

    /// Opens `file`, which is locked, once more. A duplicate would keep the lock if unlocking failed.
    fn to_keep(&self, file: &File) -> io::Result<Arc<File>> {
        let kept = open_regular(&to_read(), self.name.as_deref().unwrap_or(&self.path))?;
        if !is_same(&kept.metadata()?, &file.metadata()?) {
            return Err(io::Error::other("it was replaced meanwhile"));
        }
        Ok(Arc::new(kept))
    }

    /// Whether `file` still has the journal's name, is the one this process left, and ends as it
    /// did but for `more` after that. If so, leaves it positioned at its end. Changes further back
    /// are left to the ledger, which verifies every record when it opens.
    fn continues(&self, file: &mut File, more: &[u8]) -> io::Result<bool> {
        let len = self.len + more.len() as u64;
        if !self.is_in_place(file, len)? {
            return Ok(false);
        }
        let last = self.end.last();
        file.seek(SeekFrom::Start(self.len - last.len() as u64))?;
        let mut held = Vec::new();
        file.take((last.len() + more.len()) as u64 + 1)
            .read_to_end(&mut held)?;
        #[cfg(test)]
        tests::has_read();
        // Once more, as that takes longer the more there is after the last record.
        Ok(held.strip_prefix(last) == Some(more) && self.is_in_place(file, len)?)
    }

    /// Whether `file` still has the journal's name and that length, and is the one this process left.
    fn is_in_place(&self, file: &File, len: u64) -> io::Result<bool> {
        let found = file.metadata()?;
        let is_kept = match &self.file {
            Some(kept) => is_same(&kept.metadata()?, &found),
            None => true,
        };
        Ok(found.len() == len && is_kept && self.leads_to(file)?)
    }

    /// Whether the journal's path still leads to `file`.
    fn leads_to(&self, file: &File) -> io::Result<bool> {
        if !leads_to(&self.path, file)? {
            return Ok(false);
        }
        match &self.name {
            Some(name) => Ok(fs::canonicalize(&self.path)? == *name),
            None => Ok(true),
        }
    }

    /// Cuts `more`, which follows the last record, unless anything is not as this process left it.
    /// An error means that it was not cut, so syncing is left to the caller.
    fn cut(&self, file: &mut File, more: &[u8]) -> io::Result<()> {
        if !self.continues(file, more)? {
            return Err(io::Error::other("it was changed meanwhile"));
        }
        // A file that may only be appended to cannot even be cut where it ends.
        if more.is_empty() {
            return Ok(());
        }
        file.set_len(self.len)
    }

    /// Moves `tail`, which follows the last record, to `aside`, so that a person can still look at
    /// it. The file has to have the digest `all` until then.
    fn move_tail(
        &self,
        file: &mut File,
        tail: &[u8],
        aside: &Beside,
        all: [u8; 32],
    ) -> io::Result<()> {
        // It may have the name of another journal, which takes no lock before it has a file, and may
        // have written to it by now.
        let locked = lock(aside.file.try_clone()?, File::try_lock)?;
        if locked.metadata()?.len() > 0 {
            return Err(io::Error::other("something else was written to its copy"));
        }
        let copy = || {
            let mut copy = Vec::with_capacity(tail.len() + 1);
            (&aside.file).rewind()?;
            let mut held = (&aside.file).take(tail.len() as u64 + 1);
            held.read_to_end(&mut copy).map(|_| copy)
        };
        let mut is_copied = false;
        let mut moved = || {
            (&aside.file).write_all(tail)?;
            sync(&aside.file)?;
            // Not merely if possible: a power cut could then cost the tail both of its places.
            sync_directory(&parent_of(&aside.path))?;
            // Nor may anything on the way there be lost, whoever made it.
            sync_ways_to([&*aside.path], |error| {
                error.kind() == ErrorKind::ReadOnlyFilesystem
            })?;
            // Both may have been changed, moved or replaced meanwhile. What was replayed has to be
            // there still, wherever in the file, and something has to keep the tail. What takes
            // longest comes first.
            let len = self.len + tail.len() as u64;
            let is_unchanged = digest_of(file, len)? == all;
            if copy()? != tail {
                return Err(io::Error::other("its copy was changed meanwhile"));
            }
            in_place(&aside.path, &aside.file)?;
            is_copied = true;
            if !is_unchanged || !self.is_in_place(file, len)? {
                return Err(io::Error::other("it was changed meanwhile"));
            }
            file.set_len(self.len)
        };
        moved().map_err(|error| {
            // Every further start would leave another copy, but it may be the only one by now.
            if matches!(self.continues(file, tail), Ok(true)) {
                // Whatever else is in it is not this journal's to remove.
                if copy().is_ok_and(|copy| tail.starts_with(&copy)) {
                    aside.discard();
                }
                return error;
            }
            let was = if is_copied {
                "was"
            } else {
                "may not have been"
            };
            let path = aside.path.display();
            io::Error::new(
                error.kind(),
                format!("{error}; its unfinished end {was} copied to {path}"),
            )
        })
    }

    /// Counts `line` as acknowledged if it was `written` and is there, and takes back as much of it
    /// as was written if not. If neither can be said for sure, the next start may or may not find
    /// it, so nothing may follow it.
    fn settle(
        &mut self,
        file: &mut File,
        line: &[u8],
        written: Result<(), Unwritten>,
    ) -> Result<(), JournalError> {
        let why = match written {
            // The record before it is looked at once more, as this one may build on it.
            Ok(()) => match self.continues(file, line) {
                Ok(true) => {
                    self.len += line.len() as u64;
                    self.end.go_on(line);
                    return Ok(());
                }
                Ok(false) => "it was changed or replaced as it was written".into(),
                Err(error) => error.to_string(),
            },
            Err(Unwritten { part, error }) => {
                match self.cut(file, &line[..part]).and_then(|()| sync(file)) {
                    Ok(()) => return Err(JournalError::io(&self.path, "append to")(error)),
                    Err(undo) => format!("{error}, and taking it back failed: {undo}"),
                }
            }
        };
        Err(self.close(Closed::Uncertain(why)))
    }

    fn close(&mut self, why: Closed) -> JournalError {
        let refusal = self.refusal(&why);
        self.closed = Some(why);
        refusal
    }

    fn refusal(&self, why: &Closed) -> JournalError {
        let path = self.path.clone();
        match why {
            Closed::Changed => JournalError::Changed { path },
            Closed::ReadOnly => {
                JournalError::io(&path, "append to")(ErrorKind::PermissionDenied.into())
            }
            Closed::Uncertain(why) => JournalError::Uncertain {
                path,
                why: why.clone(),
            },
        }
    }
}

/// A record as it is encoded, which fails as soon as it is too long to be one.
struct Line {
    bytes: Vec<u8>,
    most: usize,
}

impl Write for Line {
    fn write(&mut self, more: &[u8]) -> io::Result<usize> {
        if more.len() > self.most - self.bytes.len() {
            return Err(ErrorKind::FileTooLarge.into());
        }
        self.bytes.extend_from_slice(more);
        Ok(more.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Has a file that is written anew, with what another holds or should hold, created with permissions
/// for nobody else: whether they could read the other is more than its own tell.
#[cfg(unix)]
pub(crate) fn only_for_us(options: &mut OpenOptions) -> io::Result<()> {
    std::os::unix::fs::OpenOptionsExt::mode(options, 0o600);
    Ok(())
}

/// Nobody can be kept out here, so nothing is written anew.
#[cfg(not(unix))]
pub(crate) fn only_for_us(_: &mut OpenOptions) -> io::Result<()> {
    Err(io::Error::other(
        "a crash left it unfinished, or it was changed, and it has to be repaired by hand",
    ))
}

/// A new file beside another, and the name it was given.
pub(crate) struct Beside {
    pub(crate) path: PathBuf,
    pub(crate) file: File,
}

impl Beside {
    /// Creates `<path>.<kind>-1`, or the next number that is free, or `lupum.<kind>-` and a number if
    /// that would be too long for a name. Nothing that is already there is written to, not even
    /// through a link.
    pub(crate) fn create(path: &Path, kind: &str, options: &mut OpenOptions) -> io::Result<Self> {
        let (mut count, short) = (1, parent_of(path).join("lupum"));
        let mut stem = path;
        loop {
            let mut name = stem.as_os_str().to_owned();
            name.push(format!(".{kind}-{count}"));
            match options.read(true).write(true).create_new(true).open(&name) {
                Err(error) if error.kind() == ErrorKind::AlreadyExists => count += 1,
                Err(error) if error.kind() == ErrorKind::InvalidFilename && stem != short => {
                    stem = &short;
                }
                created => {
                    let (path, file) = (PathBuf::from(name), created?);
                    return Ok(Self { path, file });
                }
            }
        }
    }

    /// Removes it, but nothing that has taken its name since.
    pub(crate) fn discard(&self) {
        if in_place(&self.path, &self.file).is_ok() {
            let _ = fs::remove_file(&self.path);
        }
    }
}

/// Whether `path` leads to `file`, which having opened or locked `file` does not ensure.
pub(crate) fn leads_to(path: &Path, file: &File) -> io::Result<bool> {
    match has(fs::metadata(path), file) {
        // No kind of error says that a link leads to itself.
        Err(_) if matches!(way_to(path), Ok(None)) => Ok(false),
        told => told,
    }
}

/// The name that `path` leads to, where nothing can take that from a file that is open. Nothing
/// else tells the file from a copy there.
fn lasting_name(path: &Path) -> io::Result<Option<PathBuf>> {
    if cfg!(unix) {
        Ok(None)
    } else {
        fs::canonicalize(path).map(Some)
    }
}

/// Fails unless `path` is itself a name of `file`, and not of a link to it.
pub(crate) fn in_place(path: &Path, file: &File) -> io::Result<()> {
    if has(fs::symlink_metadata(path), file)? {
        Ok(())
    } else {
        Err(io::Error::other("another file took its place"))
    }
}

/// Whether what was `found` under a name is `file`.
fn has(found: io::Result<fs::Metadata>, file: &File) -> io::Result<bool> {
    match found {
        Err(error) if matches!(error.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => {
            Ok(false)
        }
        found => {
            let found = found?;
            Ok(found.is_file() && is_same(&found, &file.metadata()?))
        }
    }
}

/// Opens it, going by [`to_read`], but not if it is none, such as a pipe, reading which may never
/// end.
pub(crate) fn open_regular(options: &OpenOptions, path: &Path) -> io::Result<File> {
    ensure_regular(options.open(path)?)
}

fn ensure_regular(file: File) -> io::Result<File> {
    if file.metadata()?.is_file() {
        Ok(file)
    } else {
        Err(io::Error::other("it is not a regular file"))
    }
}

/// Whether both describe one file, given that at least one of them is open.
fn is_same(one: &fs::Metadata, other: &fs::Metadata) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        (one.dev(), one.ino()) == (other.dev(), other.ino())
    }
    // Files have no number elsewhere that the standard library would tell, so this only makes it
    // likely. See [`lasting_name`].
    #[cfg(not(unix))]
    {
        matches!((one.created(), other.created()), (Ok(one), Ok(other)) if one == other)
            && one.len() == other.len()
    }
}

/// How to open a journal to read and append to it. Some are protected so that nothing else can be
/// done to them.
fn to_append() -> OpenOptions {
    let mut options = to_read();
    // Windows could neither lock nor shorten a file that it opened to append to.
    if cfg!(windows) {
        options.write(true);
    } else {
        options.append(true);
    }
    options
}

/// How to open a journal to read it.
pub(crate) fn to_read() -> OpenOptions {
    let mut options = OpenOptions::new();
    options.read(true);
    // Opening a pipe would wait for whoever has its other end. This does nothing to a file.
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::custom_flags(&mut options, libc::O_NONBLOCK);
    // Others may read and write the file while it is open, but not remove, rename or replace it.
    #[cfg(windows)]
    std::os::windows::fs::OpenOptionsExt::share_mode(&mut options, 0b11);
    options
}

/// The directory that `path` is an entry of.
fn parent_of(path: &Path) -> Cow<'_, Path> {
    match path.parent() {
        // Such as `..` or the working directory, whose name is not in the path.
        parent
            if path.file_name().is_none() && (parent.is_some() || path.as_os_str().is_empty()) =>
        {
            let above = path.join("..");
            // It is longer than `path`, and may be too long where that is not.
            if !fs::symlink_metadata(&above).is_err_and(|error| is_too_long(&error)) {
                return above.into();
            }
            let names = way_to(path).ok().flatten().map(|way| way.names);
            let real = names.and_then(|mut names| names.pop());
            let real = real.filter(|real| real.file_name().is_some());
            let real = real.or_else(|| fs::canonicalize(path).ok());
            real.map_or(above, |real| parent_of(&real).into_owned())
                .into()
        }
        Some(parent) if parent.as_os_str().is_empty() => Path::new(".").into(),
        parent => parent.unwrap_or(path).into(),
    }
}

/// `number`, if a record may have it. None may have the greatest, so that every record has a next one
/// and no number is used twice.
pub(crate) fn usable_number(number: u64) -> Result<u64, String> {
    if number == u64::MAX {
        return Err(format!(
            "no record may have the number {number}, as none could come after it"
        ));
    }
    Ok(number)
}

/// [`usable_number`] for a new record. Reported here too, because not every caller passes it on.
pub(crate) fn next_number(number: u64) -> Result<u64, String> {
    usable_number(number).inspect_err(
        |error| tracing::error!(target: "lupum::journal", "cannot add a record: {error}"),
    )
}

/// Opens for writing if possible, and says whether it was, and the [`lasting_name`]. A read-only
/// journal can still be read, though not repaired.
fn open_for_repair(path: &Path) -> io::Result<Option<(File, bool, Option<PathBuf>)>> {
    for _ in 0..3 {
        let opened = lasting_name(path).and_then(|name| {
            let at = name.as_deref().unwrap_or(path);
            let (file, writable) = match open_regular(&to_append(), at) {
                Err(error) if is_denied(&error) => (open_regular(&to_read(), at)?, false),
                opened => (opened?, true),
            };
            Ok((file, writable, name))
        });
        match opened {
            Err(error) if error.kind() == ErrorKind::NotFound => {
                if is_absent(path)? {
                    return Ok(None);
                }
            }
            opened => return opened.map(Some),
        }
    }
    Err(io::Error::other("it comes and goes"))
}

/// Whether nothing has the name of a file that could not be found, although it could be created. If
/// something does, another process has created it since.
fn is_absent(path: &Path) -> io::Result<bool> {
    for name in path.ancestors() {
        match fs::symlink_metadata(name) {
            Err(error) if error.kind() == ErrorKind::NotFound => {}
            // As one to a drive that is not there.
            Ok(found) if found.is_symlink() && !name.try_exists()? => {
                return Err(io::Error::other(format!(
                    "{} is a link to what does not exist",
                    name.display()
                )));
            }
            Ok(_) if name == path => return Ok(false),
            // Only Windows says that nothing is found below a file.
            Ok(_) if !fs::metadata(name)?.is_dir() => return Err(ErrorKind::NotADirectory.into()),
            found => return found.map(|_| true),
        }
    }
    Ok(true)
}

/// A locked file, unlocked when this is dropped.
struct Locked(File);

impl Drop for Locked {
    /// Closing the file is not enough: a child process that is just being started has a copy of it
    /// until it runs its own program, and so would keep the lock.
    fn drop(&mut self) {
        #[cfg(test)]
        if tests::UNLOCKING_FAILS.get() {
            return;
        }
        let _ = self.0.unlock();
    }
}

impl Deref for Locked {
    type Target = File;

    fn deref(&self) -> &File {
        &self.0
    }
}

impl DerefMut for Locked {
    fn deref_mut(&mut self) -> &mut File {
        &mut self.0
    }
}

/// Locks `file` with `try_lock`, either alone or together with others that only read it. Waits for
/// nobody: whoever has it is likely to write more, which a start would not know of, and the caller may
/// have other requests to serve.
fn lock(
    file: File,
    try_lock: impl FnOnce(&File) -> Result<(), TryLockError>,
) -> io::Result<Locked> {
    match try_lock(&file) {
        Ok(()) => Ok(Locked(file)),
        Err(TryLockError::WouldBlock) => Err(io::Error::new(
            ErrorKind::WouldBlock,
            "it is in use, by another process or by this one",
        )),
        Err(TryLockError::Error(error)) => Err(error),
    }
}

/// Why a line is not in a file for good, and how many bytes of it were written.
struct Unwritten {
    part: usize,
    error: io::Error,
}

/// As opposed to `write_all`, tells how far it got. Someone else may have written the same.
fn write_and_sync(file: &mut File, line: &[u8]) -> Result<(), Unwritten> {
    let mut part = 0;
    while part < line.len() {
        let error = match file.write(&line[part..]) {
            Ok(0) => ErrorKind::WriteZero.into(),
            Ok(more) => {
                part += more;
                continue;
            }
            Err(error) if error.kind() == ErrorKind::Interrupted => continue,
            Err(error) => error,
        };
        return Err(Unwritten { part, error });
    }
    sync(file).map_err(|error| Unwritten { part, error })
}

pub(crate) fn sync(file: &File) -> io::Result<()> {
    #[cfg(test)]
    tests::is_synced(file)?;
    file.sync_all()
}

/// Like [`sync`], but on macOS much faster, as the drive may keep it in memory until the next one.
pub(crate) fn hand_to_drive(file: &File) -> io::Result<()> {
    #[cfg(test)]
    tests::is_synced(file)?;
    #[cfg(unix)]
    let handed = rustix::io::retry_on_intr(|| rustix::fs::fsync(file)).map_err(io::Error::from);
    #[cfg(not(unix))]
    let handed = file.sync_all();
    match handed {
        Err(error) if is_unsupported(&error) => Ok(()),
        handed => handed,
    }
}

/// Whatever ends with the last [`END`] bytes of a journal, or with all if there are fewer.
#[derive(Clone, Default)]
struct Ending(Vec<u8>);

impl Ending {
    fn last(&self) -> &[u8] {
        &self.0[self.0.len().saturating_sub(END)..]
    }

    fn go_on(&mut self, more: &[u8]) {
        self.0
            .extend_from_slice(&more[more.len().saturating_sub(END)..]);
        // Not each time, or a journal of short lines would have all of it moved for every one.
        if self.0.len() > 2 * END {
            self.0.drain(..self.0.len() - END);
        }
    }
}

/// Without the bytes, which may be of records that the ledger itself no longer shows.
impl fmt::Debug for Ending {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} bytes", self.last().len())
    }
}

/// The digest of the first `len` bytes of a file, so that this ends however fast it grows.
fn digest_of(file: &mut File, len: u64) -> io::Result<[u8; 32]> {
    file.rewind()?;
    let mut digest = Sha256::new();
    io::copy(&mut file.take(len), &mut digest)?;
    #[cfg(test)]
    tests::has_read();
    Ok(digest.finalize().into())
}

/// Creates `directory` and whatever is missing above it, and syncs each entry as it is made. The
/// first directory that is there has to be synced too, unless nobody could have made it who may do no
/// more than this process.
pub(crate) fn create_directory(directory: &Path) -> io::Result<()> {
    let failed = |doing: &'static str, directory: &Path| {
        let directory = directory.display().to_string();
        move |error: io::Error| {
            io::Error::new(error.kind(), format!("cannot {doing} {directory}: {error}"))
        }
    };
    let unsynced = |made: &Path| failed("sync", &parent_of(made));
    let mut missing = Vec::new();
    for directory in directory.ancestors() {
        // The last one of a relative path is empty.
        let here = directory.as_os_str().is_empty().then_some(Path::new("."));
        let directory = here.unwrap_or(directory);
        match fs::metadata(directory) {
            Err(error) if error.kind() == ErrorKind::NotFound => missing.push(directory),
            Ok(found) if !found.is_dir() => return Err(ErrorKind::NotADirectory.into()),
            found => {
                found.map_err(failed("look at", directory))?;
                sync_entry_of(directory).map_err(unsynced(directory))?;
                break;
            }
        }
    }
    for directory in missing.iter().rev() {
        // It was there before what it follows.
        if directory.ends_with("..") {
            continue;
        }
        match fs::create_dir(directory) {
            Err(error) if error.kind() == ErrorKind::AlreadyExists && directory.is_dir() => {}
            made => made.map_err(failed("create", directory))?,
        }
        sync_directory_if_possible(&parent_of(directory)).map_err(unsynced(directory))?;
    }
    match missing.first() {
        // As it was there, it is held to the same as at the next start, when nothing is missing.
        Some(directory) if directory.ends_with("..") => {
            sync_entry_of(directory).map_err(unsynced(directory))
        }
        _ => Ok(()),
    }
}

/// Makes sure that a journal, or what is beside it, can be found after a power cut, as far as this
/// process may. Whoever made any directory above it may have died before they could, and nothing tells
/// how many they made.
pub(crate) fn sync_name(path: &Path) -> io::Result<()> {
    sync_names([path])
}

/// The same for many, with each directory synced only once.
pub(crate) fn sync_names<'a>(paths: impl IntoIterator<Item = &'a Path>) -> io::Result<()> {
    // Such as a directory for everyone's files. This process made nothing in it that is on the way, or
    // `create_directory` would have failed.
    sync_ways_to(paths, is_denied)
}

/// Syncs the directory of every name on the way to `paths`, and those above them unless one of these
/// fails with an error that `is_fine`, or lets this process neither look nor make anything there. One
/// that denies it keeps none of the others from being synced.
fn sync_ways_to<'a>(
    paths: impl IntoIterator<Item = &'a Path>,
    is_fine: fn(&io::Error) -> bool,
) -> io::Result<()> {
    let (mut names, mut above) = (Vec::new(), Vec::new());
    for path in paths {
        let way = match std::path::absolute(path).and_then(|path| way_to(&path)) {
            // This process may work below a directory that it may not pass, where only a relative path
            // leads anywhere.
            Err(error) if path.is_relative() && is_fine(&error) => {
                if above.is_empty() {
                    above = names_above(is_fine)?;
                }
                way_to(path)?
            }
            way => way?,
        };
        let way = way.ok_or_else(leads_nowhere)?;
        // A second try would pass by one that is left again and that the first could not sync.
        names.extend(way.left.into_iter().chain(way.names));
    }
    let mut synced = BTreeSet::new();
    // First what has to be, as a link may lead back to a directory above it.
    let mut denied = None;
    for name in &names {
        if synced.insert(parent_of(name)) {
            match sync_entry_of(name) {
                Err(error) if is_denied(&error) => denied = Some(error),
                synced => synced?,
            }
        }
    }
    let mut passed = BTreeSet::new();
    for name in names.iter().chain(&above) {
        // Whatever is above one that was passed was passed too.
        for entry in name.ancestors().take_while(|entry| passed.insert(*entry)) {
            let directory = parent_of(entry);
            if synced.insert(directory.clone()) {
                match sync_entry_of(entry) {
                    Err(error) if is_fine(&error) => warn_unsynced(&directory),
                    synced => synced?,
                }
            }
        }
    }
    denied.map_or(Ok(()), Err)
}

/// The relative paths of the directories above the working directory whose own entries this process
/// can reach, up to the root or to a directory that fails with an error that `is_fine`.
fn names_above(is_fine: fn(&io::Error) -> bool) -> io::Result<Vec<PathBuf>> {
    let (mut names, mut here) = (Vec::new(), PathBuf::from(".."));
    loop {
        let next = here.join("..");
        let above = match fs::metadata(&next) {
            Err(error) if is_fine(&error) => {
                warn_unsynced(&next);
                return Ok(names);
            }
            found => found?,
        };
        // The root is in itself.
        if is_same(&above, &fs::metadata(&here)?) {
            return Ok(names);
        }
        names.push(std::mem::replace(&mut here, next));
    }
}

/// What has to be there for a path to lead where it does. No name in it has a link above it.
#[derive(Debug)]
struct Way {
    /// Every link, wherever it is, and last the name that they lead to.
    names: Vec<PathBuf>,
    /// The directories that `..` leaves again.
    left: Vec<PathBuf>,
}

/// The way to `path`, or `None` if there are more links on it than any system follows, as when one
/// leads to itself.
fn way_to(path: &Path) -> io::Result<Option<Way>> {
    let (mut names, mut left) = (Vec::new(), Vec::new());
    let (mut here, mut rest) = (PathBuf::new(), path.to_owned());
    loop {
        let mut parts = rest.components();
        let Some(part) = parts.next() else {
            names.push(here);
            return Ok(Some(Way { names, left }));
        };
        if part == Component::ParentDir {
            // The root is in itself.
            if here.has_root() && here.file_name().is_none() {
                rest = parts.as_path().to_owned();
                continue;
            }
            left.push(here.clone());
            // Without it, as it is no link, or the path could become too long.
            if here.file_name().is_some() {
                here.pop();
                rest = parts.as_path().to_owned();
                continue;
            }
        }
        here.push(part);
        // The name of a drive alone leads to no file that could be looked at.
        let is_link = !matches!(part, Component::Prefix(_))
            && fs::symlink_metadata(&here)?.file_type().is_symlink();
        if !is_link {
            rest = parts.as_path().to_owned();
            continue;
        }
        if names.len() == 64 {
            return Ok(None);
        }
        let target = fs::read_link(&here)?.join(parts);
        names.push(here.clone());
        here.pop();
        rest = target;
    }
}

fn leads_nowhere() -> io::Error {
    io::Error::other("its links lead nowhere")
}

/// Whether `path` is a link that leads to `name` in `directory`. An error if it cannot be followed to
/// its end, as while a drive on the way is not connected.
pub(crate) fn leads_by(path: &Path, directory: &fs::Metadata, name: &str) -> io::Result<bool> {
    for passed in way_to(path)?.ok_or_else(leads_nowhere)?.names {
        // Some file systems find a name in either case, and a directory by more than one path.
        if passed
            .file_name()
            .is_some_and(|it| it.eq_ignore_ascii_case(name))
            && is_same(&fs::metadata(parent_of(&passed))?, directory)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Makes sure that `path` can be found after a power cut. Whoever made it may have died before they
/// could.
pub(crate) fn sync_entry_of(path: &Path) -> io::Result<()> {
    let directory = &*parent_of(path);
    match sync_directory_if_possible(directory) {
        // As the parent of a home directory may be. But whoever can make files where they cannot
        // look may have made this one too.
        Err(error) if error.kind() == ErrorKind::PermissionDenied => {
            // Nobody takes a directory for a journal, and it is only removed if it is empty.
            let probe = directory.join(format!(".lupum.probe-{}", std::process::id()));
            match fs::create_dir(&probe) {
                Err(refused) if is_denied(&refused) => {
                    warn_unsynced(directory);
                    Ok(())
                }
                made => {
                    if made.is_ok() {
                        let _ = fs::remove_dir(&probe);
                    }
                    Err(error)
                }
            }
        }
        synced => synced,
    }
}

fn is_too_long(error: &io::Error) -> bool {
    error.kind() == ErrorKind::InvalidFilename
}

/// Whether nobody could do this who may do no more than this process.
pub(crate) fn is_denied(error: &io::Error) -> bool {
    matches!(
        error.kind(),
        ErrorKind::PermissionDenied | ErrorKind::ReadOnlyFilesystem
    )
}

fn warn_unsynced(directory: &Path) {
    tracing::warn!(
        target: "lupum::journal",
        directory = %directory.display(),
        "may not sync this directory, so a power cut soon after what leads to a journal was made in \
         it could still lose that"
    );
}

/// Syncs `directory`, or does nothing where that cannot be done, as nothing else can be done there.
pub(crate) fn sync_directory_if_possible(directory: &Path) -> io::Result<()> {
    match sync_directory(directory) {
        Err(error) if is_unsupported(&error) => Ok(()),
        synced => synced,
    }
}

/// Fails with an error that [`is_unsupported`] on Windows, which cannot open a directory to sync
/// it, and on some file systems elsewhere.
fn sync_directory(directory: &Path) -> io::Result<()> {
    #[cfg(test)]
    before_syncing(directory);
    open_directory(directory)?.sync_all()
}

#[cfg(test)]
fn before_syncing(directory: &Path) {
    tests::SYNCED.with_borrow_mut(|synced| synced.push(directory.to_owned()));
    if let Some(meanwhile) = tests::BEFORE_SYNCING.take() {
        meanwhile(directory);
    }
}

#[cfg(test)]
fn before_opening(directory: &Path) {
    if let Some(meanwhile) = tests::BEFORE_OPENING.take() {
        meanwhile(directory);
    }
}

fn open_directory(directory: &Path) -> io::Result<File> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        // Nor does this wait for a pipe that took its place.
        let mut options = OpenOptions::new();
        options
            .read(true)
            .custom_flags(libc::O_DIRECTORY | libc::O_NONBLOCK);
        options.open(directory)
    }
    #[cfg(not(unix))]
    {
        let _ = directory;
        Err(ErrorKind::Unsupported.into())
    }
}

fn is_unsupported(error: &io::Error) -> bool {
    /// `ENOTSUP`, which Apple's systems tell apart from the error that has a kind.
    const UNSUPPORTED: i32 = 45;

    let is_apples = cfg!(target_vendor = "apple") && error.raw_os_error() == Some(UNSUPPORTED);
    is_apples
        || matches!(
            error.kind(),
            ErrorKind::InvalidInput | ErrorKind::Unsupported
        )
}

/// Why a journal could not be read, repaired, or appended to.
#[derive(Debug)]
pub(crate) enum JournalError {
    /// The operating system refused.
    Io {
        path: PathBuf,
        doing: &'static str,
        source: io::Error,
    },
    /// A new record could not be told apart from damage after a crash.
    Unreadable { path: PathBuf },
    /// The file does not end as this process left it.
    Changed { path: PathBuf },
    /// Nobody can say whether the last record is in the file.
    Uncertain { path: PathBuf, why: String },
}

impl JournalError {
    fn path(&self) -> &Path {
        match self {
            Self::Io { path, .. }
            | Self::Unreadable { path }
            | Self::Changed { path }
            | Self::Uncertain { path, .. } => path,
        }
    }

    fn io(path: &Path, doing: &'static str) -> impl FnOnce(io::Error) -> Self + use<> {
        let path = path.to_owned();
        move |source| Self::Io {
            path,
            doing,
            source,
        }
    }
}

/// Callers of the gateway may see this. What names the file, or could quote anything, is only there as
/// `{:#}`, for its operator.
impl fmt::Display for JournalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io { doing, source, .. } if f.alternate() || source.get_ref().is_none() => {
                write!(f, "failed to {doing} the journal: {source}")
            }
            Self::Io { doing, source, .. } => {
                write!(f, "failed to {doing} the journal: {}", source.kind())
            }
            Self::Unreadable { .. } => f.write_str(
                "refused a record that the journal could not recover after a crash; \
                 a text or list in it may be too long",
            ),
            Self::Changed { .. } => f.write_str(
                "the journal does not end as this process left it; restart to read it again",
            ),
            Self::Uncertain { .. } => f.write_str(
                "the journal may or may not hold its last record; restart to read it again",
            ),
        }?;
        if !f.alternate() {
            return Ok(());
        }
        if let Self::Uncertain { why, .. } = self {
            write!(f, ": {why}")?;
        }
        write!(f, " ({})", self.path().display())
    }
}

impl std::error::Error for JournalError {}

impl JournalError {
    /// With its paths and causes, for a start that fails, which only the operator sees. Whoever calls
    /// a running gateway is told no more than its [`fmt::Display`].
    pub(crate) fn for_operator(&self) -> String {
        format!("{self:#}")
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use std::cell::Cell;
    #[cfg(unix)]
    use std::os::unix::fs::symlink;
    #[cfg(windows)]
    use std::os::windows::fs::symlink_file as symlink;
    use std::time::{Duration, Instant};

    use anna::shape::Field;
    use serde::Deserialize;
    use serde::de::{self, IntoDeserializer};
    use serde::ser::{SerializeSeq, Serializer};
    use serde_json::json;

    use super::*;

    /// The names of the variants of `T`, an enum that holds no data.
    pub(crate) fn names_of<T: Deserialize<'static>>() -> &'static [&'static str] {
        /// The error for a name that is none of these.
        #[derive(Debug)]
        struct Names(&'static [&'static str]);

        impl fmt::Display for Names {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "none of {:?}", self.0)
            }
        }

        impl std::error::Error for Names {}

        impl de::Error for Names {
            fn custom<M: fmt::Display>(_: M) -> Self {
                Self(&[])
            }

            fn unknown_variant(_: &str, names: &'static [&'static str]) -> Self {
                Self(names)
            }
        }

        T::deserialize("".into_deserializer()).map_or_else(|Names(names)| names, |_| &[])
    }

    /// Leaves the journal at `path` as a crash during its last write could have, and checks that
    /// the ledger behind it reopens, takes another record, and reopens again. `reopen_and_append`
    /// does the first two and returns how many records the ledger then holds. It must notice if the
    /// first of the texts `changed` becomes the second in the last record, or if its `number` is not
    /// the next.
    pub(crate) fn assert_outlives_a_crash<T: Recorded>(
        path: &Path,
        number: &str,
        changed: (&str, &str),
        mut reopen_and_append: impl FnMut() -> Result<u64, String>,
    ) {
        let last_fields = T::FIELDS.iter().rev().zip(T::SEALS.iter().rev());
        for (field, seal) in last_fields {
            assert!(field.name() == *seal && field.is_always_there(), "{seal}");
        }
        let whole = fs::read(path).unwrap();
        let records = whole.iter().filter(|&&byte| byte == b'\n').count() as u64;
        let kept = whole[..whole.len() - 1]
            .iter()
            .rposition(|&byte| byte == b'\n')
            .map_or(0, |newline| newline + 1);
        let last = whole.len() - kept;
        let line = &whole[kept..];
        let value = T::FIELDS[0].name().len() + "{\"\":".len();
        let is_text = line[value] == b'"';
        for written in 1..last {
            let torn = T::SHAPE.is_cut_short(&line[..written]);
            assert_eq!(torn, written < last - 1, "{written} of {last} bytes");
        }
        // Nor is one that is not the next.
        let number = find(line, &format!("\"{number}\":")) + number.len() + "\"\":".len();
        let digits = line[number..]
            .iter()
            .take_while(|byte| byte.is_ascii_digit());
        let rest = number + digits.count();
        let next: u64 = std::str::from_utf8(&line[number..rest])
            .unwrap()
            .parse()
            .unwrap();
        for wrong in [0, next - 1, next + 1, next * 10, u64::MAX] {
            for end in [rest, rest + 1, last - 2] {
                let wrong = wrong.to_string();
                let tail = [&whole[..kept + number], wrong.as_bytes(), &line[rest..end]].concat();
                fs::write(path, &tail).unwrap();
                assert!(reopen_and_append().is_err(), "{wrong} and not {next}");
                assert_eq!(fs::read(path).unwrap(), tail);
            }
        }
        let set_aside = path.with_extension("jsonl.torn-1");
        // Every other way to cut it is left to the ledger's own tests. Each of these syncs often.
        for written in [0, last / 2, last - 2, last - 1] {
            fs::write(path, &whole[..kept + written]).unwrap();
            let _ = fs::remove_file(&set_aside);
            if cfg!(not(unix)) && (1..last - 1).contains(&written) {
                assert!(reopen_and_append().is_err());
                assert_eq!(fs::read(path).unwrap(), whole[..kept + written]);
                continue;
            }
            // Only a record without its last byte, or missing altogether, is lost.
            let held = if written < last - 1 {
                records - 1
            } else {
                records
            };
            assert_eq!(
                reopen_and_append(),
                Ok(held + 1),
                "{written} of {last} bytes"
            );
            assert_eq!(
                reopen_and_append(),
                Ok(held + 2),
                "{written} of {last} bytes"
            );
            // What is lost from the journal can still be looked at, and nothing else is there.
            let torn = (1..last - 1).contains(&written);
            assert_eq!(
                fs::read(&set_aside).ok(),
                torn.then(|| line[..written].to_vec())
            );
        }
        // A record that was changed is not taken for one that a crash cut short, if its seals show
        // it. Nor are seals that were.
        let (at, (from, to)) = (kept + find(line, changed.0), changed);
        let changed = [&whole[..at], to.as_bytes(), &whole[at + from.len()..]].concat();
        let overlong = [&whole[..whole.len() - 3], b"0"].concat();
        let after = |name: &str| kept + find(line, &format!("\"{name}\":")) + name.len() + 3;
        let resealed = T::SEALS.iter().flat_map(|seal| {
            let at = after(seal) + 1;
            let mut resealed = whole.clone();
            resealed[at] ^= 1;
            [at + 1, whole.len() - 2, whole.len() - 1, whole.len()]
                .map(|end| resealed[..end].to_vec())
        });
        let changed = (0..20)
            .map(|cut| changed[..changed.len() - cut].to_vec())
            .chain(resealed)
            .chain([overlong])
            .filter(|end| !T::SEALS.is_empty() || !end.starts_with(&whole[..kept + value]));
        // Nor is one that is spaced as no writer spaces it.
        let spaced = [
            value - 1,
            line.iter().position(|&byte| byte == b',').unwrap() + 1,
        ]
        .map(|at| {
            [
                &whole[..kept + at],
                b" ",
                &whole[kept + at..whole.len() - 2],
            ]
            .concat()
        });
        // Nor is one with another field than was due, whatever the last one is.
        let text = std::str::from_utf8(line).unwrap();
        let present = T::FIELDS
            .iter()
            .filter(|field| text.contains(&format!("\"{}\":", field.name())));
        let present: Vec<_> = present.map(|field| (after(field.name()), field)).collect();
        let renamed = present.iter().flat_map(|&(at, _)| {
            let mut renamed = whole.clone();
            renamed[at - 3] ^= 1;
            [at - 2, at, whole.len() - 2].map(|end| renamed[..end].to_vec())
        });
        // Nor is one without a field that is always there.
        let skipped = present
            .windows(2)
            .filter(|pair| pair[0].1.is_always_there());
        let skipped = skipped.map(|pair| {
            let name = |(at, field): (usize, &Field)| at - field.name().len() - "\"\":".len();
            [&whole[..name(pair[0])], &whole[name(pair[1])..pair[1].0]].concat()
        });
        // Zeros may be what a crash or damage left, and stay for a person to look at.
        let zeroed = [&whole[..kept + last / 2], &[0; 16]].concat();
        let first = [
            "false", "tru", "nul", "-", "-1", "1.", "1.5", "1e", "1E+", "\"", "\"1",
        ];
        let wrong = first
            .iter()
            .filter(|first| !(is_text && first.starts_with('"')))
            .map(|first| [&whole[..kept + value], first.as_bytes()].concat());
        let damaged = changed.chain(spaced).chain(renamed).chain(skipped);
        for damaged in damaged.chain(wrong).chain([zeroed]) {
            fs::write(path, &damaged).unwrap();
            assert!(reopen_and_append().is_err());
            assert_eq!(fs::read(path).unwrap(), damaged);
        }
    }

    fn find(line: &[u8], text: &str) -> usize {
        let found = std::str::from_utf8(line).unwrap().find(text);
        found.unwrap_or_else(|| panic!("no {text} in the last record"))
    }

    /// Whether a crash can leave the first `cut` bytes of `line` where `ledger` writes the next `T`.
    pub(crate) fn can_be_left<T: Recorded>(
        line: &[u8],
        cut: usize,
        ledger: impl FnMut(Step<'_, T>) -> Result<(), String>,
    ) -> bool {
        is_next(&line[..cut], ledger) == Ok(true)
    }

    /// A line that ends with the name of the field `until`, and that a crash can leave at every byte
    /// where `ledger` writes the next `T`. `seed` decides which. Fails if there is no way on.
    pub(crate) fn grown<T: Recorded>(
        mut seed: u64,
        until: &str,
        mut ledger: impl FnMut(Step<'_, T>) -> Result<(), String>,
    ) -> String {
        // Those of an em space among them.
        let bytes: Vec<u8> = (b' '..=b'~').chain(*b"\xc3\xa9\xa1\xe2\x80\x83").collect();
        let mut line = vec![b'{'];
        while !line.ends_with(format!("\"{until}\":").as_bytes()) {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            let first = (seed >> 33) as usize % bytes.len();
            let mut next = bytes[first..].iter().chain(&bytes[..first]);
            line.push(0);
            let found = next.find(|&&byte| {
                *line.last_mut().unwrap() = byte;
                can_be_left(&line, line.len(), &mut ledger)
            });
            assert!(found.is_some(), "stuck: {}", String::from_utf8_lossy(&line));
        }
        String::from_utf8(line).unwrap()
    }

    /// What `check` returns, unless it takes forever.
    #[cfg(unix)]
    pub(crate) fn in_time(check: impl FnOnce() -> bool + Send + 'static) -> bool {
        let (tell, told) = std::sync::mpsc::channel();
        std::thread::spawn(move || tell.send(check()));
        told.recv_timeout(Duration::from_secs(60)).unwrap()
    }

    pub(crate) fn temporary_dir(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("lupum-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    thread_local! {
        /// The directories that this test had synced.
        pub(crate) static SYNCED: std::cell::RefCell<Vec<PathBuf>> = const {
            std::cell::RefCell::new(Vec::new())
        };
        pub(super) static UNLOCKING_FAILS: Cell<bool> = const { Cell::new(false) };
        /// Is called whenever this test has read what it checks, which may take long.
        static AFTER_READING: std::cell::RefCell<Option<Box<dyn FnMut()>>> = const {
            std::cell::RefCell::new(None)
        };
        /// Is called once, before this test syncs the next directory.
        pub(crate) static BEFORE_SYNCING: Cell<Option<fn(&Path)>> = const { Cell::new(None) };
        /// How this test has the next sync of a file fail.
        pub(crate) static SYNC_FAILS: Cell<Option<ErrorKind>> = const { Cell::new(None) };
        /// How opening the next directory to hold fails.
        pub(crate) static HOLDING_FAILS: Cell<Option<ErrorKind>> = const { Cell::new(None) };
        /// The same, before a file is opened in a [`Directory`].
        pub(crate) static BEFORE_OPENING: Cell<Option<fn(&Path)>> = const { Cell::new(None) };
        /// How long each file was as this test had it synced, and after how many of those.
        pub(crate) static SYNCED_FILES: std::cell::RefCell<Vec<(u64, usize)>> = const {
            std::cell::RefCell::new(Vec::new())
        };
    }

    pub(super) fn is_synced(file: &File) -> io::Result<()> {
        let synced = (file.metadata()?.len(), SYNCED.with_borrow(Vec::len));
        SYNCED_FILES.with_borrow_mut(|files| files.push(synced));
        SYNC_FAILS.take().map_or(Ok(()), |kind| Err(kind.into()))
    }

    pub(super) fn has_read() {
        AFTER_READING.with_borrow_mut(|call| call.as_mut().map(|call| call()));
    }

    /// Six bytes each at most, and so as many as fit with the rest.
    const LONGEST_NOTE: usize = LONGEST / 6 - 8;

    #[derive(Deserialize, Serialize)]
    struct Entry {
        id: u64,
        #[serde(default)]
        note: String,
    }

    impl Recorded for Entry {
        const FIELDS: &'static [Field] = &[
            Field::always("id", Shape::COUNT),
            Field::sometimes("note", Shape::text(LONGEST_NOTE)),
        ];
        const SEALS: &'static [&'static str] = &[];
    }

    fn append(journal: &mut Journal, record: &serde_json::Value) -> Result<(), String> {
        journal.append(record).map_err(|error| error.for_operator())
    }

    fn open(path: &Path) -> Result<(Journal, Vec<u64>), String> {
        let mut records = Vec::new();
        let journal = Journal::open::<Entry>(path.to_owned(), |step| {
            let record = match step {
                Step::Replay { record, .. } => record,
                Step::Field(name, _, due) => {
                    if name == "id" {
                        *due = Due::one_of([records.last().map_or(1, |id| id + 1)]);
                    }
                    return Ok(());
                }
                Step::Seal(_) | Step::Sync => return Ok(()),
            };
            let entry: Entry = serde_json::from_slice(record.bytes).map_err(|e| e.to_string())?;
            assert!(entry.note.is_empty() || entry.note.len() > 2);
            records.push(entry.id);
            Ok(())
        })?;
        Ok((journal, records))
    }

    #[test]
    fn a_journal_outlives_a_crash() {
        let path = temporary_dir("journal-crash")
            .join("new")
            .join("journal.jsonl");
        let mut journal = open(&path).unwrap().0;
        for id in 1..=2 {
            journal.append(&json!({ "id": id, "note": "é\n" })).unwrap();
        }
        assert_outlives_a_crash::<Entry>(&path, "id", ("id", "no"), || {
            let (mut journal, records) = open(&path)?;
            let next = records.last().map_or(1, |id| id + 1);
            append(&mut journal, &json!({ "id": next, "note": "é\n" }))?;
            let held = fs::read(&path).unwrap();
            let line = held.split_inclusive(|&byte| byte == b'\n').next_back();
            let line = line.unwrap();
            for cut in 1..line.len() - 1 {
                assert!(can_be_left::<Entry>(line, cut, |step| {
                    if let Step::Field("id", _, due) = step {
                        *due = Due::one_of([next]);
                    }
                    Ok(())
                }));
            }
            Ok(records.len() as u64 + 1)
        });
    }

    #[test]
    fn the_end_of_many_short_lines_is_kept_without_moving_it_for_each() {
        let lines: Vec<u8> = (0..5 * END).map(|at| (at % 251) as u8).collect();
        let (mut end, mut moved) = (Ending::default(), 0);
        for (at, line) in lines.chunks(1).enumerate() {
            let before = end.0.len();
            end.go_on(line);
            if end.0.len() != before + 1 {
                moved += end.0.len();
            }
            assert_eq!(end.last().len(), END.min(at + 1));
        }
        assert!(lines.ends_with(end.last()) && end.0.len() <= 2 * END);
        assert!(moved <= lines.len(), "{moved} bytes moved");
        // A line that is longer than what is kept replaces all of it.
        let long = vec![b'x'; 3 * END];
        end.go_on(&long);
        assert!(end.last().len() == END && long.ends_with(end.last()));
        assert_eq!(format!("{end:?}"), "65536 bytes");
    }

    #[test]
    #[cfg(unix)] // Windows refuses to replace it.
    fn a_journal_that_no_longer_ends_as_it_was_left_takes_no_more_records() {
        let path = temporary_dir("journal-changed").join("journal.jsonl");
        let mut first = open(&path).unwrap().0;
        let mut second = first.clone();
        first.append(&json!({ "id": 1 })).unwrap();
        let refused = |journal: &mut Journal| {
            let found = fs::read(&path).unwrap();
            let refused = journal.append(&json!({ "id": 2 }));
            assert!(matches!(refused, Err(JournalError::Changed { .. })));
            assert_eq!(fs::read(&path).unwrap(), found);
        };
        // Another writer went first; then the file is exchanged for one of the same length, by
        // name and in place.
        refused(&mut second);
        let other = path.with_extension("other");
        fs::write(&other, "{\"id\":7}\n").unwrap();
        fs::rename(&other, &path).unwrap();
        refused(&mut first);
        // Only another start reads it again, even if it ends as it should once more.
        fs::write(&path, "{\"id\":1}\n").unwrap();
        refused(&mut first);
        let mut first = open(&path).unwrap().0;
        first.append(&json!({ "id": 2 })).unwrap();
        for shorter in ["", "{\"id\":1}\n", "{\"id\":1}\n{\"id"] {
            fs::write(&path, shorter).unwrap();
            refused(&mut first.clone());
        }
        fs::write(&path, "{\"id\":1}\n{\"id\":7}\n").unwrap();
        refused(&mut first);
        fs::write(&path, "{\"id\":1}\n{\"id\":2}\n").unwrap();
        refused(&mut first);

        // Neither the length nor the last record tells this file from the one that was left.
        fs::write(&path, "{\"id\":1}\n{\"id\":3}\n").unwrap();
        for opened in [true, false] {
            let mut first = open(&path).unwrap().0;
            if !opened {
                fs::remove_file(&path).unwrap();
                first = open(&path).unwrap().0;
                first.append(&json!({ "id": 1 })).unwrap();
                first.append(&json!({ "id": 3 })).unwrap();
            }
            fs::write(&other, "{\"id\":7}\n{\"id\":3}\n").unwrap();
            let continues = |path: &Path| {
                first
                    .continues(&mut File::open(path).unwrap(), b"")
                    .unwrap()
            };
            assert!(continues(&path) && !continues(&other));
            fs::rename(&other, &path).unwrap();
            assert!(!continues(&path));
            refused(&mut first);
        }

        // The last record is all there, but on the same line as the one before.
        fs::write(&path, "{\"id\":1}\n{\"id\":3}\n").unwrap();
        let mut joined = open(&path).unwrap().0;
        fs::write(&path, "{\"id\":1} {\"id\":3}\n").unwrap();
        refused(&mut joined);

        // Blank lines after the last record do not hide a change to it.
        fs::write(&path, "{\"id\":1}\n\n \n").unwrap();
        let mut spaced = open(&path).unwrap().0;
        fs::write(&path, "{\"id\":7}\n\n \n").unwrap();
        refused(&mut spaced);

        // How far back a change is noticed does not depend on how long the last record is.
        let long = format!("{{\"id\":1,\"note\":\"{}\"}}\n", "x".repeat(3 * END));
        for (at, is_noticed) in [(long.len() - END - 1, false), (long.len() - END, true)] {
            fs::write(&path, &long).unwrap();
            let mut long_one = open(&path).unwrap().0;
            let mut changed = long.clone().into_bytes();
            changed[at] = b'y';
            fs::write(&path, changed).unwrap();
            if is_noticed {
                refused(&mut long_one);
            } else {
                long_one.append(&json!({ "id": 2 })).unwrap();
            }
        }

        // Nor may the next record start on a line that something is on already, if only a space.
        fs::write(&path, "{\"id\":1}\n\n").unwrap();
        let mut unended = open(&path).unwrap().0;
        fs::write(&path, "{\"id\":1}\n ").unwrap();
        refused(&mut unended);

        // Not even its own file is welcome back once something else was there.
        let mut first = open(&path).unwrap().0;
        fs::rename(&path, &other).unwrap();
        fs::create_dir(&path).unwrap();
        let displaced = first.append(&json!({ "id": 2 }));
        assert!(matches!(displaced, Err(JournalError::Changed { .. })));
        fs::remove_dir(&path).unwrap();
        fs::rename(&other, &path).unwrap();
        refused(&mut first);
        #[cfg(unix)]
        {
            let mut first = open(&path).unwrap().0;
            fs::rename(&path, &other).unwrap();
            symlink(&path, &path).unwrap();
            let displaced = first.append(&json!({ "id": 2 }));
            assert!(matches!(displaced, Err(JournalError::Changed { .. })));
            fs::remove_file(&path).unwrap();
            fs::rename(&other, &path).unwrap();
            refused(&mut first);
        }

        let mut first = open(&path).unwrap().0;
        fs::remove_file(&path).unwrap();
        let gone = first.append(&json!({ "id": 2 }));
        assert!(matches!(gone, Err(JournalError::Changed { .. })));
        assert!(!path.exists(), "a vanished journal must not start over");
    }

    #[test]
    #[cfg(unix)]
    fn a_line_that_is_not_there_for_good_is_known_to_be_there_or_not() {
        // A socket takes what it is given, but cannot be synced.
        let (socket, _other_end) = std::os::unix::net::UnixStream::pair().unwrap();
        let mut file = File::from(std::os::fd::OwnedFd::from(socket.try_clone().unwrap()));
        let mut written = || write_and_sync(&mut file, b"line\n").map_err(|error| error.part);
        assert_eq!(written(), Err(5));
        // Unlike a closed reader, of which a process that is just being started has a copy.
        socket.shutdown(std::net::Shutdown::Write).unwrap();
        assert_eq!(written(), Err(0));
    }

    fn full_after(part: usize) -> Result<(), Unwritten> {
        let error = ErrorKind::StorageFull.into();
        Err(Unwritten { part, error })
    }

    #[test]
    fn a_failed_write_is_taken_back_or_closes_the_journal() {
        let path = temporary_dir("journal-failed-write").join("journal.jsonl");
        let mut journal = open(&path).unwrap().0;
        journal.append(&json!({ "id": 1 })).unwrap();
        let whole = fs::read(&path).unwrap();

        // Nothing has to be cut if nothing was written, so not every handle has to be able to.
        #[cfg(unix)] // On Windows this one could not be synced either.
        {
            let mut unable = File::open(&path).unwrap();
            let unwritten = journal.settle(&mut unable, b"{\"id\":2}\n", full_after(0));
            assert!(matches!(unwritten, Err(JournalError::Io { .. })));
        }

        let fail_partway = |journal: &mut Journal, settled_by: &mut File| {
            let whole = fs::read(&path).unwrap();
            fs::write(&path, [&whole[..], b"{\"id\":2"].concat()).unwrap();
            journal.settle(settled_by, b"{\"id\":2}\n", full_after(7))
        };

        let mut writable = to_append().open(&path).unwrap();
        let taken_back = fail_partway(&mut journal, &mut writable);
        assert!(matches!(taken_back, Err(JournalError::Io { .. })));
        assert_eq!(fs::read(&path).unwrap(), whole);
        journal.append(&json!({ "id": 3 })).unwrap();
        assert_eq!(open(&path).unwrap().1, [1, 3]);

        // This handle cannot shorten the file. Even once someone else has, the journal stays shut.
        let mut journal = open(&path).unwrap().0;
        let stuck = fail_partway(&mut journal, &mut File::open(&path).unwrap());
        // Not because it is not as this process left it.
        assert!(matches!(
            stuck,
            Err(JournalError::Uncertain { why, .. }) if !why.contains("changed")
        ));
        let held = "{\"id\":1}\n{\"id\":3}\n";
        assert_eq!(
            fs::read_to_string(&path).unwrap(),
            format!("{held}{{\"id\":2")
        );
        fs::write(&path, held).unwrap();
        let after = journal.append(&json!({ "id": 4 }));
        assert!(matches!(after, Err(JournalError::Uncertain { .. })));
        assert_eq!(open(&path).unwrap().1, [1, 3]);

        // Nor is anything cut that another process wrote, even if it is the same, or a file
        // lengthened that it cut.
        for (written, now) in [
            (9, "{\"id\":1}\n{\"id\":2}\n{\"id\":7}\n"),
            (7, "{\"id\":1}\n{\"id\":7"),
            (0, "{\"id\":1}\n{\"id\":2}\n"),
            (0, "{\"id"),
        ] {
            fs::write(&path, &whole).unwrap();
            let mut journal = open(&path).unwrap().0;
            fs::write(&path, now).unwrap();
            let stuck = journal.settle(&mut writable, b"{\"id\":2}\n", full_after(written));
            assert!(matches!(stuck, Err(JournalError::Uncertain { .. })));
            assert_eq!(fs::read_to_string(&path).unwrap(), now);
        }
    }

    #[test]
    fn an_end_that_no_record_goes_on_from_is_damage() {
        use crate::ethos::EthosDeedRecord;

        let digest = "0123456789abcdef".repeat(4);
        let deed = |end: &str| {
            let start = "{\"deed_id\":1,\"agent_id\":\"a\",\"matter\":\"";
            EthosDeedRecord::SHAPE.is_cut_short([start, end].concat().as_bytes())
        };
        let aims = "\",\"declared_aim\":\"courage\",\"realized_leader\":\"courage\"";
        let reply = format!("{aims},\"deliberation_kind\":\"deliberated\",\"response_to_seal\":\"");
        let found = format!("{reply}{digest}\",\"misalignment_findings\":[{{\"category\":\"");
        for end in [
            "",
            "courage \\u00",
            "\",\"declared_aim\":\"",
            "\",\"declared_aim\":\"cour",
            "\",\"declared_aim\":\"courage\"",
            "\",\"episode_id\":1",
            &reply,
            &format!("{reply}{digest}"),
            &format!("{found}aim_realization_divergence\",\"severity\":\"hi"),
        ] {
            assert!(deed(end), "{end}");
        }
        for end in [
            "courage \\x",
            "\",\"declared_aim\":\"bogus",
            "\",\"declared_aim\":\"high",
            "\",\"declared_aim\":nul",
            "\",\"episode_id\":nul",
            "\",\"episode_id\":\"",
            "\",\"episode_id\":-",
            "\",\"episode_id\":1.",
            "\",\"realized_leader\":\"",
            &format!("{reply}xyz"),
            &format!("{reply}{}", digest.to_uppercase()),
            &format!("{reply}{digest}0"),
            &format!("{found}cour"),
            &format!("{found}aim_realization_divergence\",\"row\":\""),
        ] {
            assert!(!deed(end), "{end}");
        }
    }

    #[test]
    fn a_record_that_was_not_written_after_the_last_one_is_not_acknowledged() {
        let path = temporary_dir("journal-gap").join("journal.jsonl");
        // As a write leaves it, and as it does if the file was changed, emptied or cut just before.
        for (before, acknowledged) in [
            ("{\"id\":1}\n", true),
            ("{\"id\":7}\n", false),
            ("\0\0\0\0\0\0\0\0\0", false),
        ] {
            fs::write(&path, "{\"id\":1}\n").unwrap();
            let mut journal = open(&path).unwrap().0;
            let mut file = to_read().open(&path).unwrap();
            fs::write(&path, format!("{before}{{\"id\":2}}\n")).unwrap();
            let settled = journal.settle(&mut file, b"{\"id\":2}\n", Ok(()));
            assert_eq!(settled.is_ok(), acknowledged);
            let next = journal.append(&json!({ "id": 3 }));
            assert_eq!(next.is_ok(), acknowledged);
            assert_eq!(
                matches!(next, Err(JournalError::Uncertain { .. })),
                !acknowledged
            );
        }
    }

    /// Bytes that look torn need not be: older or newer versions may write other fields.
    #[cfg(unix)] // Nothing is repaired elsewhere.
    #[test]
    fn what_a_repair_removes_can_still_be_looked_at() {
        use std::os::unix::fs::PermissionsExt;

        let dir = temporary_dir("journal-set-aside");
        let path = dir.join("journal.jsonl");
        let aside = |count| path.with_extension(format!("jsonl.torn-{count}"));
        let read = |path: &Path| fs::read_to_string(path).unwrap();
        for (count, tail) in [(1, "{\"id\":2,\"note\":\"a"), (2, "{\"id\":2,\"no")] {
            fs::write(&path, format!("{{\"id\":1}}\n{tail}")).unwrap();
            assert_eq!(open(&path).unwrap().1, [1]);
            assert_eq!(read(&aside(count)), tail);
        }

        // Nothing already there is written to, whatever its name leads to.
        symlink(&path, aside(3)).unwrap();
        symlink(dir.join("nowhere"), aside(4)).unwrap();
        fs::write(&path, "{\"id\":1}\n{\"id\"").unwrap();
        assert_eq!(open(&path).unwrap().1, [1]);
        assert_eq!(read(&path), "{\"id\":1}\n");
        assert!(!dir.join("nowhere").exists());
        assert_eq!(read(&aside(5)), "{\"id\"");
        let mode = fs::metadata(aside(5)).unwrap().permissions().mode();
        assert_eq!(mode & 0o777, 0o600);

        // If the copy cannot be synced, the journal keeps it all and no copy piles up.
        let torn = "{\"id\":1}\n{\"id\"";
        fs::write(&path, torn).unwrap();
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o300)).unwrap();
        let unsynced = File::open(&dir).is_err();
        assert_eq!(open(&path).is_err(), unsynced);
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
        if unsynced {
            assert_eq!(read(&path), torn);
            assert!(!aside(6).exists());
        }
    }

    #[cfg(unix)]
    #[test]
    fn a_directory_whose_entry_cannot_be_synced_is_refused_every_time() {
        use std::os::unix::fs::PermissionsExt;

        let dir = temporary_dir("journal-parents");
        let (outer, inner) = (dir.join("outer"), dir.join("outer").join("inner"));
        create_directory(&inner).unwrap();
        create_directory(&inner).unwrap();
        fs::remove_dir(&inner).unwrap();
        // Directories can be made in this one, but it cannot be opened to be synced.
        fs::set_permissions(&outer, fs::Permissions::from_mode(0o300)).unwrap();
        let unsynced = File::open(&outer).is_err();
        for _ in 0..2 {
            let refused = create_directory(&inner)
                .err()
                .map(|error| error.to_string());
            assert_eq!(refused.is_some(), unsynced);
            let told = format!("cannot sync {}: ", outer.display());
            assert!(refused.is_none_or(|refused| refused.starts_with(&told)));
        }
        // One that is there may have been left by a crash before it was synced, but not if nobody
        // here can make any.
        fs::set_permissions(&outer, fs::Permissions::from_mode(0o700)).unwrap();
        create_directory(&inner).unwrap();
        fs::set_permissions(&outer, fs::Permissions::from_mode(0o300)).unwrap();
        assert_eq!(create_directory(&inner).is_err(), unsynced);
        fs::set_permissions(&outer, fs::Permissions::from_mode(0o100)).unwrap();
        create_directory(&inner).unwrap();
        create_directory(&inner.join("new/../next")).unwrap();
        assert!(inner.join("next").is_dir());
        fs::set_permissions(&outer, fs::Permissions::from_mode(0o700)).unwrap();
        // However long its name is.
        let long = outer.join("d".repeat(255));
        create_directory(&long).unwrap();
        fs::set_permissions(&outer, fs::Permissions::from_mode(0o300)).unwrap();
        assert_eq!(create_directory(&long).is_err(), unsynced);
        fs::set_permissions(&outer, fs::Permissions::from_mode(0o700)).unwrap();
        assert_eq!(fs::read_dir(&outer).unwrap().count(), 2);
        // Nothing is made where it cannot be seen what is missing, or where a file is.
        fs::set_permissions(&outer, fs::Permissions::from_mode(0o000)).unwrap();
        assert_eq!(create_directory(&inner.join("deep")).is_err(), unsynced);
        fs::set_permissions(&outer, fs::Permissions::from_mode(0o700)).unwrap();
        assert_eq!(inner.join("deep").exists(), !unsynced);
        fs::write(outer.join("file"), "").unwrap();
        assert!(create_directory(&outer.join("file")).is_err());
        assert!(create_directory(&outer.join("file/inner")).is_err());
    }

    #[cfg(unix)]
    #[test]
    fn what_a_new_directory_leads_back_to_is_held_to_the_same_at_every_start() {
        use std::os::unix::fs::PermissionsExt;

        let outer = temporary_dir("journal-led-back").join("outer");
        let kept = outer.join("a/b");
        create_directory(&kept).unwrap();
        // This is `outer/a`, whose entry cannot be synced, as `outer` cannot be opened. But one can be
        // made in it.
        let back = kept.join("new/../..");
        fs::set_permissions(&outer, fs::Permissions::from_mode(0o300)).unwrap();
        let unsynced = File::open(&outer).is_err();
        for is_made in [false, true, true] {
            assert_eq!(kept.join("new").exists(), is_made);
            assert_eq!(create_directory(&back).is_err(), unsynced);
        }
        // Where nobody here can make one, it is as good as synced.
        for mode in [0o100, 0o700] {
            fs::remove_dir(kept.join("new")).unwrap();
            fs::set_permissions(&outer, fs::Permissions::from_mode(mode)).unwrap();
            for _ in 0..2 {
                create_directory(&back).unwrap();
            }
        }
        // `outer/a/b` is only passed, and what is made in it can be synced.
        fs::remove_dir(kept.join("new")).unwrap();
        fs::set_permissions(&outer, fs::Permissions::from_mode(0o300)).unwrap();
        for _ in 0..2 {
            create_directory(&kept.join("new/../../next")).unwrap();
        }
        fs::set_permissions(&outer, fs::Permissions::from_mode(0o700)).unwrap();
        assert!(outer.join("a/next").is_dir());
    }

    #[cfg(unix)]
    #[test]
    fn what_a_path_only_passes_through_has_to_be_synced_before_a_record_but_not_to_replay() {
        use std::os::unix::fs::PermissionsExt;

        let dir = temporary_dir("journal-passed");
        let outer = dir.join("outer");
        fs::create_dir_all(dir.join("inner/state")).unwrap();
        fs::create_dir(&outer).unwrap();
        symlink(dir.join("inner"), outer.join("link")).unwrap();
        let linked = outer.join("link/state/linked.jsonl");
        fs::write(&linked, "{\"id\":1}\n").unwrap();
        let passed = outer.join("new/../../passed.jsonl");
        // Directories can be made in this one, but it cannot be opened to be synced.
        fs::set_permissions(&outer, fs::Permissions::from_mode(0o300)).unwrap();
        let unsynced = File::open(&outer).is_err();
        let made = create_directory(passed.parent().unwrap());
        assert_eq!(made.is_err(), unsynced);
        assert!(outer.join("new").is_dir());
        for (path, held) in [(&passed, &[][..]), (&linked, &[1]), (&passed, &[])] {
            if !unsynced {
                continue;
            }
            create_directory(path.parent().unwrap()).unwrap();
            let (mut journal, ids) = open(path).unwrap();
            assert_eq!(ids, held);
            assert!(journal.append(&json!({ "id": 2 })).is_err());
        }
        fs::set_permissions(&outer, fs::Permissions::from_mode(0o700)).unwrap();
        for (path, held) in [(&passed, &[][..]), (&linked, &[1])] {
            takes_one_more(path, held);
        }
    }

    #[test]
    fn only_the_operator_is_told_where_the_journal_is() {
        let path = temporary_dir("journal-path").join("journal.jsonl");
        let mut journal = open(&path).unwrap().0;
        let error = journal.append(&json!({ "name": 1 })).unwrap_err();
        assert!(!error.to_string().contains("journal-path"));
        assert!(error.for_operator().contains("journal-path"));
    }

    /// A crash may have come before the first writer could sync the directory, so a journal that
    /// already has records proves nothing about it.
    #[cfg(unix)]
    #[test]
    fn nothing_is_acknowledged_before_the_directory_is_synced() {
        use std::os::unix::fs::PermissionsExt;

        let dir = temporary_dir("journal-directory");
        let path = dir.join("journal.jsonl");
        for held in ["", "{\"id\":1}\n"] {
            fs::write(&path, held).unwrap();
            // Files can be written in this directory, but it cannot be opened to be synced.
            fs::set_permissions(&dir, fs::Permissions::from_mode(0o300)).unwrap();
            let mut journal = open(&path).unwrap().0;
            let unsynced = File::open(&dir).is_err();
            let refused = journal.append(&json!({ "id": 2 })).is_err();
            fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
            assert_eq!(refused, unsynced);
            if refused {
                assert_eq!(fs::read_to_string(&path).unwrap(), held);
                journal.append(&json!({ "id": 2 })).unwrap();
            }
            assert_eq!(open(&path).unwrap().1.last(), Some(&2));
        }
    }

    #[test]
    fn what_a_record_names_is_stored_first_or_the_record_is_not_written() {
        let path = temporary_dir("journal-prepare").join("journal.jsonl");
        let mut journal = open(&path).unwrap().0;
        let failed =
            journal.append_after(&json!({ "id": 1 }), |_| Err(ErrorKind::StorageFull.into()));
        assert!(failed.is_err());
        assert_eq!(fs::read(&path).unwrap(), b"");
        let prepared = journal.append_after(&json!({ "id": 1 }), |_| {
            assert_eq!(fs::metadata(&path).unwrap().len(), 0);
            let other = File::open(&path).unwrap();
            assert!(matches!(other.try_lock(), Err(TryLockError::WouldBlock)));
            Ok(())
        });
        assert!(prepared.is_ok());
        assert_eq!(open(&path).unwrap().1, [1]);
    }

    #[test]
    #[cfg(unix)] // Windows lets nobody else write to a locked file.
    fn a_record_is_written_only_after_what_was_there_before_its_objects_were_stored() {
        let path = temporary_dir("journal-prepared").join("journal.jsonl");
        fs::write(&path, "{\"id\":1}\n").unwrap();
        for held in ["", "{\"id\":7}\n"] {
            let mut journal = open(&path).unwrap().0;
            let changed = journal.append_after(&json!({ "id": 2 }), |_| fs::write(&path, held));
            assert!(matches!(changed, Err(JournalError::Changed { .. })));
            assert!(journal.append(&json!({ "id": 2 })).is_err());
            assert_eq!(fs::read_to_string(&path).unwrap(), held);
            fs::write(&path, "{\"id\":1}\n").unwrap();
        }
    }

    #[cfg(unix)] // Nothing is repaired elsewhere.
    #[test]
    fn a_journal_with_the_longest_name_there_can_be_is_repaired_too() {
        let dir = temporary_dir("journal-name");
        let path = dir.join("j".repeat(255));
        for count in 1..3 {
            fs::write(&path, "{\"id\":1}\n{\"id\"").unwrap();
            assert_eq!(open(&path).unwrap().1, [1]);
            let torn = dir.join(format!("lupum.torn-{count}"));
            assert_eq!(fs::read_to_string(torn).unwrap(), "{\"id\"");
        }
    }

    #[test]
    fn a_record_that_could_not_be_recovered_is_never_written() {
        let path = temporary_dir("journal-unreadable").join("journal.jsonl");
        let mut journal = open(&path).unwrap().0;
        let refused = journal.append(&json!({ "name": 1 }));
        assert!(matches!(refused, Err(JournalError::Unreadable { .. })));
        assert!(!path.exists());
    }

    #[test]
    fn only_the_operator_is_told_what_could_be_anything() {
        let path = temporary_dir("journal-private").join("journal.jsonl");
        let mut journal = open(&path).unwrap().0;
        let secret = "not for callers";
        let mut refused = vec![
            journal
                .append_after(&json!({ "id": 1 }), |_| Err(io::Error::other(secret)))
                .unwrap_err(),
            JournalError::Uncertain {
                path: path.clone(),
                why: secret.into(),
            },
        ];
        for error in &refused {
            assert!(format!("{error:#}").contains(secret));
        }
        // What the system says is the same for everyone.
        let full = io::Error::from_raw_os_error(28);
        let told = full.to_string();
        refused.push(JournalError::io(&path, "append to")(full));
        assert!(refused[2].to_string().contains(&told));
        refused.push(JournalError::Unreadable { path: path.clone() });
        refused.push(JournalError::Changed { path: path.clone() });
        let name = path.display().to_string();
        for error in refused {
            assert!(!error.to_string().contains(secret), "{error}");
            assert!(!error.to_string().contains(&name), "{error}");
            assert!(format!("{error:#}").contains(&name));
        }
    }

    /// A list that goes on until it cannot be written, and counts how far it got.
    struct Endless<'a>(&'a Cell<usize>);

    impl Serialize for Endless<'_> {
        fn serialize<S: Serializer>(&self, to: S) -> Result<S::Ok, S::Error> {
            let mut list = to.serialize_seq(None)?;
            loop {
                list.serialize_element("")?;
                self.0.set(self.0.get() + 1);
            }
        }
    }

    #[test]
    fn a_record_that_is_too_long_is_neither_written_nor_held() {
        let path = temporary_dir("journal-long").join("journal.jsonl");
        let record = |len: usize| json!({ "id": 1, "note": "\u{1}".repeat(len) });
        let [longest, longer] = [LONGEST_NOTE, LONGEST_NOTE + 1].map(record);
        open(&path).unwrap().0.append(&longest).unwrap();
        let (mut journal, ids) = open(&path).unwrap();
        assert_eq!(ids, [1]);
        let encoded = Cell::new(0);
        for refused in [journal.append(&longer), journal.append(&Endless(&encoded))] {
            assert!(matches!(refused, Err(JournalError::Unreadable { .. })));
        }
        assert!(encoded.get() <= LONGEST / 2);
        journal.append(&json!({ "id": 2 })).unwrap();
        assert_eq!(open(&path).unwrap().1, [1, 2]);

        // Nor is one repaired. What is whole may be another version's.
        let [longest, longer] = [longest, longer].map(|record| record.to_string());
        let older = json!({ "id": 1, "note": "x".repeat(LONGEST) }).to_string();
        let too_long = " ".repeat(LONGEST_HELD - 7) + "{\"id\":1}";
        let but_its = |last: usize, of: &str| of[..of.len() - last].to_owned();
        for (held, is_open) in [
            (format!("{too_long}\n{{\"id\":2}}\n"), false),
            (format!("{older}\n{{\"id\":2}}\n"), true),
            (older[..LONGEST].to_owned(), false),
            (format!("{longer}\n"), true),
            (but_its(1, &longer), false),
            (but_its(1, &longest), cfg!(unix)),
        ] {
            fs::write(&path, &held).unwrap();
            assert_eq!(open(&path).is_ok(), is_open);
            assert!(is_open || fs::read_to_string(&path).unwrap() == held);
        }
    }

    #[test]
    fn a_journal_that_another_process_has_is_refused_at_once() {
        let path = temporary_dir("journal-busy").join("journal.jsonl");
        let mut journal = open(&path).unwrap().0;
        journal.append(&json!({ "id": 1 })).unwrap();
        let other = File::open(&path).unwrap();
        other.lock().unwrap();
        assert!(open(&path).is_err_and(|error| error.contains("in use")));
        let busy = journal.append(&json!({ "id": 2 }));
        assert!(matches!(
            busy,
            Err(JournalError::Io { source, .. }) if source.kind() == ErrorKind::WouldBlock
        ));
        // Closing it might not do, if a child process is just being started.
        other.unlock().unwrap();
        journal.append(&json!({ "id": 2 })).unwrap();
        assert_eq!(open(&path).unwrap().1, [1, 2]);
    }

    #[test]
    fn a_record_still_being_written_is_not_taken_for_a_torn_one() {
        let path = temporary_dir("journal-locked").join("journal.jsonl");
        let mut writer = File::create(&path).unwrap();
        writer.lock().unwrap();
        writer.write_all(b"{\"id\":").unwrap();
        assert!(open(&path).is_err_and(|error| error.contains("in use")));
        writer.write_all(b"1}\n").unwrap();
        writer.unlock().unwrap();
        assert_eq!(open(&path).unwrap().1, [1]);
    }

    #[test]
    #[cfg(unix)]
    fn a_file_that_never_ends_is_not_read_to_its_end() {
        assert!(in_time(|| digest_of(
            &mut File::open("/dev/zero").unwrap(),
            9
        )
        .is_ok()));
    }

    #[test]
    fn a_read_only_journal_can_be_read_but_not_repaired() {
        let dir = temporary_dir("journal-read-only");
        let path = dir.join("journal.jsonl");
        let read_only = |read_only| {
            let mut permissions = fs::metadata(&path).unwrap().permissions();
            permissions.set_readonly(read_only);
            fs::set_permissions(&path, permissions).unwrap();
        };
        for (held, readable) in [
            ("{\"id\":1}\n \n", true),
            ("{\"id\":1}\n{\"id", false),
            ("{\"id\":1}\n{\"id\":2,\"note\":\"\"", false),
            ("{\"id\":1}\n{\"id\":2}", true),
            ("{\"id\":1}", true),
        ] {
            fs::write(&path, held).unwrap();
            read_only(true);
            // Someone who may write to it anyway, such as root, repairs it.
            let repairs = OpenOptions::new().write(true).open(&path).is_ok();
            // Others may read it at the same time.
            let other = File::open(&path).unwrap();
            if !repairs {
                other.lock_shared().unwrap();
            }
            let opened = open(&path);
            other.unlock().unwrap();
            assert_eq!(opened.is_ok(), readable || repairs);
            if let Ok((journal, _)) = &opened {
                assert!(journal.file.is_some(), "{held}");
                assert!(!cfg!(windows) || fs::remove_file(&path).is_err());
            }
            read_only(false);
            if !repairs {
                // Nor does it take a record on the same line, should it become writable, or one
                // that would follow a record which is no longer there.
                if let Ok((journal, _)) = opened
                    && !held.ends_with('\n')
                {
                    for now in [held, "{\"id\":1}\n"] {
                        fs::write(&path, now).unwrap();
                        let refused = journal.clone().append(&json!({ "id": 3 }));
                        let doing = "append to";
                        assert!(
                            matches!(refused, Err(JournalError::Io { doing: it, .. }) if it == doing)
                        );
                    }
                    fs::write(&path, held).unwrap();
                }
                assert_eq!(fs::read_to_string(&path).unwrap(), held);
                assert_eq!(
                    fs::read_dir(&dir).unwrap().count(),
                    1,
                    "nothing is set aside"
                );
            }
        }
    }

    #[test]
    #[cfg(unix)]
    fn a_journal_that_may_only_be_appended_to_or_not_listed_takes_records() {
        use std::os::unix::fs::PermissionsExt;

        let dir = temporary_dir("journal-protected");
        let path = dir.join("journal.jsonl");
        fs::write(&path, "{\"id\":1}\n").unwrap();
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o100)).unwrap();
        let unlisted =
            open(&path).and_then(|(mut journal, _)| append(&mut journal, &json!({ "id": 2 })));
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
        unlisted.unwrap();
        // Elsewhere only root can protect a file so.
        if cfg!(target_os = "macos") {
            let flag = |flag| {
                let mut command = std::process::Command::new("/usr/bin/chflags");
                assert!(command.arg(flag).arg(&path).status().unwrap().success());
            };
            flag("uappnd");
            let shortened = OpenOptions::new().write(true).open(&path).is_ok();
            let appended =
                open(&path).and_then(|(mut journal, _)| append(&mut journal, &json!({ "id": 3 })));
            flag("nouappnd");
            assert!(!shortened);
            appended.unwrap();
            assert_eq!(open(&path).unwrap().1, [1, 2, 3]);
        }
    }

    #[test]
    #[cfg(unix)]
    fn a_pipe_is_not_waited_for() {
        let path = temporary_dir("journal-pipe").join("journal.jsonl");
        let mut journal = open(&path).unwrap().0;
        for mode in ["600", "400"] {
            let mut command = std::process::Command::new("mkfifo");
            let made = command.arg("-m").arg(mode).arg(&path).status().unwrap();
            assert!(made.success());
            let opened = path.clone();
            assert!(in_time(move || open(&opened).is_err()));
            // Not every system refuses to lock one.
            assert!(open_regular(&to_read(), &path).is_err());
            let directory = path.clone();
            assert!(in_time(move || sync_directory(&directory).is_err()));
            let mut journal = journal.clone();
            assert!(in_time(move || {
                journal.append(&json!({ "id": 1 })).is_err()
            }));
            fs::remove_file(&path).unwrap();
        }
        journal.append(&json!({ "id": 1 })).unwrap();
    }

    #[test]
    fn text_that_is_not_text_is_damage_wherever_it_is() {
        let path = temporary_dir("journal-utf8").join("journal.jsonl");
        for end in ["\n", ""] {
            let line = [b"{\"id\":1,\"ignored\":\"\xff\"}", end.as_bytes()].concat();
            fs::write(&path, &line).unwrap();
            assert!(open(&path).is_err());
            assert_eq!(fs::read(&path).unwrap(), line);
        }
    }

    #[test]
    #[cfg(unix)] // Windows refuses to replace it.
    fn a_record_in_a_file_that_was_replaced_is_not_acknowledged() {
        for replaced in [true, false] {
            let path = temporary_dir("journal-replaced").join("journal.jsonl");
            let mut journal = open(&path).unwrap().0;
            journal.append(&json!({ "id": 1 })).unwrap();
            let elsewhere = path.with_extension("elsewhere");
            let result = journal.append_after(&json!({ "id": 2 }), |_| {
                fs::rename(&path, &elsewhere)?;
                if replaced {
                    fs::copy(&elsewhere, &path)?;
                }
                Ok(())
            });
            assert!(matches!(result, Err(JournalError::Changed { .. })));
            assert_eq!(fs::read_to_string(&elsewhere).unwrap(), "{\"id\":1}\n");
            let _ = fs::rename(&elsewhere, &path);
            let refused = journal.append(&json!({ "id": 3 }));
            assert!(matches!(refused, Err(JournalError::Changed { .. })));
        }
    }

    #[test]
    #[cfg(unix)] // Windows refuses to replace either.
    fn what_changes_while_a_journal_is_checked_is_noticed() {
        let path = temporary_dir("journal-checked").join("journal.jsonl");
        let mut journal = open(&path).unwrap().0;
        journal.append(&json!({ "id": 1 })).unwrap();
        let (replaced, elsewhere) = (path.clone(), path.with_extension("elsewhere"));
        AFTER_READING.set(Some(Box::new(move || {
            if fs::read_to_string(&replaced).unwrap().ends_with("2}\n") {
                fs::rename(&replaced, &elsewhere).unwrap();
                fs::write(&replaced, "{\"id\":1}\n").unwrap();
            }
        })));
        let result = journal.append(&json!({ "id": 2 }));
        AFTER_READING.set(None);
        assert!(matches!(result, Err(JournalError::Uncertain { .. })));

        // Nothing is cut whose copy is gone by then, or says anything else, or more. No other
        // journal can have done that.
        let torn = "{\"id\":1}\n{\"id\"";
        let copy = path.with_extension("jsonl.torn-1");
        for becomes in [None, Some("theirs"), Some("{\"id\"s"), Some("")] {
            fs::write(&path, torn).unwrap();
            let changed = copy.clone();
            AFTER_READING.set(Some(Box::new(move || {
                if fs::read(&changed).is_ok_and(|held| held == b"{\"id\"") {
                    assert!(File::open(&changed).unwrap().try_lock().is_err());
                    match becomes {
                        Some(becomes) => fs::write(&changed, becomes).unwrap(),
                        None => fs::remove_file(&changed).unwrap(),
                    }
                }
            })));
            let opened = open(&path);
            AFTER_READING.set(None);
            assert!(opened.is_err());
            assert_eq!(fs::read_to_string(&path).unwrap(), torn);
            // What someone else wrote to it stays.
            let left = fs::read_to_string(&copy).ok();
            assert_eq!(left.as_deref(), becomes.filter(|it| !it.is_empty()));
            let _ = fs::remove_file(&copy);
        }
    }

    #[test]
    fn a_child_process_does_not_keep_the_lock() {
        let path = temporary_dir("journal-child").join("journal.jsonl");
        let open = || to_append().create(true).open(&path).unwrap();
        let lock = |file| lock(file, File::try_lock);
        let held = lock(open()).unwrap();
        // What a child process inherits while it is started.
        let copy = held.try_clone().unwrap();
        assert!(lock(open()).is_err());
        drop(held);
        assert!(lock(open()).is_ok());
        drop(copy);
    }

    #[test]
    fn a_lock_that_cannot_be_released_ends_with_its_file() {
        let path = temporary_dir("journal-unlocking").join("journal.jsonl");
        let deadline = Instant::now() + Duration::from_secs(60);
        // A child process that another test is just starting may have a copy of it until then.
        let soon = |is_done: &mut dyn FnMut() -> bool| {
            while !is_done() {
                assert!(Instant::now() < deadline);
                std::thread::sleep(Duration::from_millis(5));
            }
        };
        UNLOCKING_FAILS.set(true);
        let mut journal = open(&path).unwrap().0;
        journal.append(&json!({ "id": 1 })).unwrap();
        let mut opened = None;
        soon(&mut || {
            opened = open(&path).ok();
            opened.is_some()
        });
        soon(&mut || File::open(&path).unwrap().try_lock().is_ok());
        UNLOCKING_FAILS.set(false);
    }

    #[test]
    #[cfg(unix)] // Windows refuses to replace it.
    fn a_file_that_is_replaced_while_it_is_read_is_not_continued() {
        let path = temporary_dir("journal-displaced").join("journal.jsonl");
        let aside = path.with_extension("aside");
        for held in ["{\"id\":1}\n", "{\"id\":1}"] {
            fs::write(&path, held).unwrap();
            let result = Journal::open::<Entry>(path.clone(), |_| {
                fs::rename(&path, &aside).unwrap();
                fs::write(&path, "{\"id\":2}\n").unwrap();
                Ok(())
            });
            assert!(result.is_err());
            // It is no longer this journal's to repair.
            assert_eq!(fs::read_to_string(&aside).unwrap(), held);
        }
    }

    #[test]
    #[cfg(unix)] // Windows lets nobody write to it meanwhile.
    fn a_record_that_changes_after_it_was_replayed_is_noticed() {
        let path = temporary_dir("journal-stale").join("journal.jsonl");
        for held in [
            "{\"id\":1}\n{\"id\":2}\n",
            "{\"id\":1}\n{\"id\":2}\n{\"id\"",
        ] {
            fs::write(&path, held).unwrap();
            let changed = held.replacen('1', "7", 1);
            let result = Journal::open::<Entry>(path.clone(), |step| {
                if let Step::Replay { record, .. } = step
                    && record.number == 2
                {
                    fs::write(&path, &changed).unwrap();
                }
                Ok(())
            });
            assert!(result.unwrap_err().contains("does not end as"));
            // Nor is anything repaired after what was not replayed.
            assert_eq!(fs::read_to_string(&path).unwrap(), changed);
        }
    }

    #[test]
    fn a_name_that_cannot_be_looked_at_is_not_taken_for_one_that_is_no_link() {
        let dir = temporary_dir("journal-unlooked");
        let missing = way_to(&dir.join("missing")).unwrap_err();
        assert_eq!(missing.kind(), ErrorKind::NotFound);
        assert!(sync_name(&dir.join("missing")).is_err());
        #[cfg(unix)]
        {
            let link = dir.join("link");
            symlink(&link, &link).unwrap();
            assert!(matches!(way_to(&link), Ok(None)));
            assert!(sync_name(&link).is_err());
        }
    }

    #[test]
    #[cfg(unix)] // Windows refuses to replace either.
    fn nothing_is_cut_from_a_journal_that_was_replaced_meanwhile() {
        let path = temporary_dir("journal-cut").join("journal.jsonl");
        fs::write(&path, "{\"id\":1}\n").unwrap();
        let journal = open(&path).unwrap().0;
        fs::write(&path, "{\"id\":1}\n{\"id\"").unwrap();
        let mut displaced = to_append().open(&path).unwrap();
        let all = Sha256::digest("{\"id\":1}\n{\"id\"").into();
        let mut move_tail =
            |aside: &Beside| journal.move_tail(&mut displaced, b"{\"id\"", aside, all);
        let aside = || Beside::create(&path, "torn", &mut OpenOptions::new()).unwrap();
        let copy = path.with_extension("jsonl.torn-1");

        // What took the copy's name is not this journal's to remove.
        let displaced_copy = aside();
        fs::remove_file(&copy).unwrap();
        fs::write(&copy, "theirs").unwrap();
        assert!(move_tail(&displaced_copy).is_err());
        assert_eq!(fs::read_to_string(&copy).unwrap(), "theirs");
        fs::remove_file(&copy).unwrap();

        // Nor is what another journal wrote to it, or is about to write.
        let theirs = aside();
        let mut other = open(&copy).unwrap().0;
        other.append(&json!({ "id": 2 })).unwrap();
        assert!(move_tail(&theirs).is_err());
        other.append(&json!({ "id": 3 })).unwrap();
        assert_eq!(open(&copy).unwrap().1, [2, 3]);
        fs::remove_file(&copy).unwrap();
        let theirs = aside();
        let other = File::open(&copy).unwrap();
        other.lock().unwrap();
        assert!(move_tail(&theirs).is_err());
        assert_eq!(fs::read(&copy).unwrap(), b"");
        fs::remove_file(&copy).unwrap();

        // Nor is a link to the copy a copy.
        let moved_copy = aside();
        let elsewhere = path.with_extension("elsewhere");
        fs::rename(&copy, &elsewhere).unwrap();
        symlink(&elsewhere, &copy).unwrap();
        assert!(move_tail(&moved_copy).is_err());
        fs::remove_file(&copy).unwrap();

        fs::remove_file(&path).unwrap();
        let copied = |moved: io::Result<()>| {
            let error = moved.unwrap_err().to_string();
            error.contains("its unfinished end was copied to")
        };
        assert!(copied(move_tail(&aside())));
        fs::write(&path, "{\"id\":2}\n").unwrap();
        assert!(copied(move_tail(&aside())));
        // It is not said to be where it could not be copied to.
        let uncopied = Beside {
            path: elsewhere.clone(),
            file: File::open(&elsewhere).unwrap(),
        };
        assert!(!copied(move_tail(&uncopied)));
        assert_eq!(displaced.metadata().unwrap().len(), 14);
        // The copies stay, now that the journal does not hold what they do.
        for kept in [copy, path.with_extension("jsonl.torn-2")] {
            assert_eq!(fs::read(kept).unwrap(), b"{\"id\"");
        }
    }

    #[test]
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    fn nothing_is_cut_from_a_journal_where_a_power_cut_could_take_the_copy() {
        let path = temporary_dir("journal-unsynced").join("journal.jsonl");
        fs::write(&path, "{\"id\":1}\n").unwrap();
        let journal = open(&path).unwrap().0;
        fs::write(&path, "{\"id\":1}\n{\"id\"").unwrap();
        // Neither directory can be synced.
        let unsynced = Path::new(if cfg!(target_os = "macos") {
            "/dev"
        } else {
            "/proc"
        });
        assert!(sync_directory_if_possible(unsynced).is_ok());
        let aside = Beside {
            path: unsynced.join("journal.jsonl.torn-1"),
            file: File::create(path.with_extension("copy")).unwrap(),
        };
        let mut file = to_append().open(&path).unwrap();
        let all = Sha256::digest("{\"id\":1}\n{\"id\"").into();
        let kept = journal.move_tail(&mut file, b"{\"id\"", &aside, all);
        assert!(is_unsupported(&kept.unwrap_err()));
        assert_eq!(fs::read_to_string(&path).unwrap(), "{\"id\":1}\n{\"id\"");
    }

    #[test]
    fn only_what_was_judged_is_repaired() {
        let path = temporary_dir("journal-judged").join("journal.jsonl");
        let torn = "{\"id\":1}\n{\"id\"";
        let all = Sha256::digest(torn).into();
        // Another process changed it after the end was read, if only what is before the end.
        for now in [
            "{\"id\":1} {\"id\"",
            "{\"id\":7}\n{\"id\"",
            "{\"id\":1}\n{\"id\":2}\n",
            "{\"id\":1}\n{\"no\"",
            "{\"id\":1}\n",
            "",
        ] {
            fs::write(&path, "{\"id\":1}\n").unwrap();
            let journal = open(&path).unwrap().0;
            fs::write(&path, now).unwrap();
            let mut file = to_append().open(&path).unwrap();
            let aside = Beside::create(&path, "torn", &mut OpenOptions::new()).unwrap();
            let refused = journal.move_tail(&mut file, b"{\"id\"", &aside, all);
            assert_eq!(fs::read_to_string(&path).unwrap(), now);
            // By now, only the copy may hold it.
            assert_eq!(fs::read(&aside.path).unwrap(), b"{\"id\"");
            let named = aside.path.display().to_string();
            assert!(refused.unwrap_err().to_string().contains(&named));
        }

        // Even if that is further back than the last record.
        fs::write(&path, "{\"id\":7}\n{\"id\":2}\n").unwrap();
        let journal = open(&path).unwrap().0;
        let now = "{\"id\":7}\n{\"id\":2}\n{\"id\"";
        fs::write(&path, now).unwrap();
        let mut file = to_append().open(&path).unwrap();
        let aside = Beside::create(&path, "torn", &mut OpenOptions::new()).unwrap();
        let read = Sha256::digest(now.replace('7', "1")).into();
        let refused = journal.move_tail(&mut file, b"{\"id\"", &aside, read);
        assert!(refused.is_err());
        assert_eq!(fs::read_to_string(&path).unwrap(), now);
        assert!(!aside.path.exists());

        // Nor is anything cut whose copy would not be all there is in its file.
        fs::write(&path, "{\"id\":1}\n").unwrap();
        let journal = open(&path).unwrap().0;
        fs::write(&path, torn).unwrap();
        let aside = Beside::create(&path, "torn", &mut OpenOptions::new()).unwrap();
        fs::write(&aside.path, "longer than that").unwrap();
        let mut file = to_append().open(&path).unwrap();
        assert!(
            journal
                .move_tail(&mut file, b"{\"id\"", &aside, all)
                .is_err()
        );
        assert_eq!(fs::read_to_string(&path).unwrap(), torn);
        assert_eq!(fs::read(&aside.path).unwrap(), b"longer than that");
    }

    /// Nothing is acknowledged, and nothing is taken away, before what holds it is synced.
    #[test]
    #[cfg(unix)] // Windows has nothing repaired.
    fn every_change_is_synced_as_it_is_made() {
        let dir = temporary_dir("journal-synced");
        let path = dir.join("journal.jsonl");
        let synced = || {
            SYNCED.take();
            SYNCED_FILES
                .take()
                .iter()
                .map(|it| it.0)
                .collect::<Vec<_>>()
        };
        let mut journal = open(&path).unwrap().0;
        assert!(synced().is_empty());
        for (id, len) in [(1, 9), (2, 18)] {
            journal.append(&json!({ "id": id })).unwrap();
            assert_eq!(synced(), [len]);
        }
        // An older version may have died before that.
        let mut journal = open(&path).unwrap().0;
        assert_eq!(synced(), [18]);
        let part = [&fs::read(&path).unwrap()[..], b"{\"id\""].concat();
        fs::write(&path, part).unwrap();
        let mut file = to_append().open(&path).unwrap();
        let undone = journal.settle(&mut file, b"{\"id\":3}\n", full_after(5));
        assert!(undone.is_err());
        assert_eq!(synced(), [18]);

        fs::write(&path, "{\"id\":1}\n{\"id\":2}").unwrap();
        open(&path).unwrap();
        assert_eq!(synced(), [18]);
        // The copy, then its name and every directory above it, and only then the journal without what
        // was copied.
        fs::write(&path, "{\"id\":1}\n{\"id\"").unwrap();
        open(&path).unwrap();
        let dir = fs::canonicalize(&dir).unwrap();
        let above = dir.ancestors().count();
        assert_eq!(SYNCED_FILES.take(), [(5, 0), (9, 1 + above)]);
        assert!(
            SYNCED.take()[1..=above]
                .iter()
                .map(|it| &**it)
                .eq(dir.ancestors())
        );
    }

    #[test]
    #[cfg(unix)]
    fn what_cannot_be_looked_at_is_not_taken_for_gone_or_for_acknowledged() {
        let path = temporary_dir("journal-unseen").join("journal.jsonl");
        let mut journal = open(&path).unwrap().0;
        journal.append(&json!({ "id": 1 })).unwrap();
        let file = File::open(&path).unwrap();
        assert!(has(Err(ErrorKind::PermissionDenied.into()), &file).is_err());
        // This handle cannot read what it wrote.
        let mut blind = OpenOptions::new().append(true).open(&path).unwrap();
        blind.write_all(b"{\"id\":2}\n").unwrap();
        let unsure = journal.settle(&mut blind, b"{\"id\":2}\n", Ok(()));
        assert!(matches!(unsure, Err(JournalError::Uncertain { .. })));
    }

    #[test]
    #[cfg(unix)]
    fn a_journal_behind_a_link_that_leads_nowhere_is_not_missing() {
        let dir = temporary_dir("journal-unplugged");
        symlink(dir.join("drive"), dir.join("state")).unwrap();
        let path = dir.join("state/lupum/journal.jsonl");
        assert!(
            open(&path)
                .unwrap_err()
                .contains("a link to what does not exist")
        );
        fs::create_dir(dir.join("drive")).unwrap();
        open(&path).unwrap().0.append(&json!({ "id": 1 })).unwrap();
        assert!(dir.join("drive/lupum/journal.jsonl").exists());
    }

    #[test]
    #[cfg(unix)]
    fn a_directory_above_that_may_not_be_synced_does_not_stop_a_journal() {
        use std::os::unix::fs::PermissionsExt;

        let shared = temporary_dir("journal-shared");
        let path = shared.join("mine/state/journal.jsonl");
        fs::create_dir_all(parent_of(&path)).unwrap();
        for (id, mode) in [(1, 0o300), (2, 0o100)] {
            fs::set_permissions(&shared, fs::Permissions::from_mode(mode)).unwrap();
            let appended =
                open(&path).and_then(|(mut journal, _)| append(&mut journal, &json!({ "id": id })));
            fs::set_permissions(&shared, fs::Permissions::from_mode(0o700)).unwrap();
            assert_eq!(appended, Ok(()));
        }
    }

    #[test]
    #[cfg(unix)]
    fn an_end_is_not_moved_to_where_a_power_cut_could_lose_it() {
        use std::os::unix::fs::PermissionsExt;

        let shared = temporary_dir("journal-shared-end");
        let path = shared.join("mine/state/journal.jsonl");
        let aside = path.with_extension("jsonl.torn-1");
        fs::create_dir_all(parent_of(&path)).unwrap();
        // Whoever may make something there without looking may have made what leads to the journal.
        for (mode, may_move) in [(0o300, false), (0o100, true)] {
            fs::write(&path, "{\"id\":1}\n{\"id\"").unwrap();
            fs::set_permissions(&shared, fs::Permissions::from_mode(mode)).unwrap();
            // Nothing is denied to root.
            let may_move = may_move || File::open(&shared).is_ok();
            let opened = open(&path);
            fs::set_permissions(&shared, fs::Permissions::from_mode(0o700)).unwrap();
            assert_eq!(opened.is_ok(), may_move);
            assert_eq!(aside.exists(), may_move);
            let left = if may_move { "" } else { "{\"id\"" };
            let held = fs::read_to_string(&path).unwrap();
            assert_eq!(held, format!("{{\"id\":1}}\n{left}"));
            let _ = fs::remove_file(&aside);
        }
    }

    #[test]
    #[cfg(unix)]
    fn a_link_that_leads_back_up_does_not_excuse_the_directory_of_a_journal() {
        use std::os::unix::fs::PermissionsExt;

        let shared = temporary_dir("journal-back");
        fs::create_dir(shared.join("mine")).unwrap();
        symlink(&shared, shared.join("mine/back")).unwrap();
        fs::set_permissions(&shared, fs::Permissions::from_mode(0o300)).unwrap();
        // Nothing is denied to root.
        let is_denied = File::open(&shared).is_err();
        let appended = open(&shared.join("mine/back/journal.jsonl"))
            .and_then(|(mut journal, _)| append(&mut journal, &json!({ "id": 1 })));
        fs::set_permissions(&shared, fs::Permissions::from_mode(0o700)).unwrap();
        assert_eq!(appended.is_err(), is_denied);
    }

    #[test]
    #[cfg(unix)] // Windows lets nobody else write to a locked file.
    fn a_journal_that_was_changed_while_it_was_read_is_refused_and_left_alone() {
        let path = temporary_dir("journal-unlocked").join("journal.jsonl");
        for (held, becomes) in [
            ("{\"id\":1}\n", "{\"id\":1}\n{\"id\""),
            ("{\"id\":1}\n", "{\"id\":1}\n{\"id\":2}"),
            ("{\"id\":1}\n", "{\"id"),
            ("{\"id\":1}\n\n", "{\"id"),
            ("{\"id\":1}", "{\"id"),
            ("{\"id\":1}", "{\"id\":1,\"no\""),
            ("{\"id\":1}\n{\"id\"", "{\"id"),
            ("{\"id\":1}\n{\"id\"", "{\"id\":1}\n{\"no\""),
        ] {
            fs::write(&path, held).unwrap();
            let result = Journal::open::<Entry>(path.clone(), |_| {
                fs::write(&path, becomes).unwrap();
                Ok(())
            });
            assert!(result.is_err());
            assert_eq!(fs::read_to_string(&path).unwrap(), becomes);
            assert!(!path.with_extension("jsonl.torn-1").exists());
        }
    }

    #[test]
    fn a_journal_that_was_created_meanwhile_is_not_missing() {
        let path = temporary_dir("journal-created").join("journal.jsonl");
        assert!(is_absent(&path).unwrap());
        assert!(open_for_repair(&path).unwrap().is_none());
        fs::write(&path, "").unwrap();
        assert!(!is_absent(&path).unwrap());
        assert!(open_for_repair(&path).unwrap().is_some());
        // Nor is one that cannot be there.
        for below in [path.join("inner"), path.join("inner/journal.jsonl")] {
            assert!(is_absent(&below).is_err());
            assert!(open(&below).is_err());
        }
    }

    #[test]
    fn blank_lines_at_the_end_are_checked_but_not_kept() {
        let path = temporary_dir("journal-blank").join("journal.jsonl");
        // Blank as earlier versions saw it, too.
        let blank = "\n".repeat(100_000) + "\u{a0}\n";
        fs::write(&path, format!("{{\"id\":1}}\n{blank}")).unwrap();
        let mut journal = open(&path).unwrap().0;
        journal.append(&json!({ "id": 2 })).unwrap();
        assert_eq!(open(&path).unwrap().1, [1, 2]);

        fs::write(&path, format!("{{\"id\":1}}\n{blank}")).unwrap();
        let mut journal = open(&path).unwrap().0;
        let other = format!("{}{{\"id\":3}}\n", &blank[9..]);
        fs::write(&path, format!("{{\"id\":1}}\n{other}")).unwrap();
        let refused = journal.append(&json!({ "id": 2 }));
        assert!(matches!(refused, Err(JournalError::Changed { .. })));
    }

    #[test]
    fn a_directory_that_a_crash_left_unsynced_is_synced_before_it_is_used() {
        // Not a link, unlike what leads to it on some systems.
        let dir = fs::canonicalize(temporary_dir("journal-interrupted")).unwrap();
        let synced = || SYNCED.take();
        let (outer, inner) = (dir.join("outer"), dir.join("outer").join("inner"));

        fs::create_dir(&outer).unwrap();
        synced();
        create_directory(&inner).unwrap();
        assert_eq!(synced(), [dir.clone(), outer.clone()]);
        create_directory(&inner).unwrap();
        assert_eq!(synced(), std::slice::from_ref(&outer));

        let mut journal = open(&inner.join("journal.jsonl")).unwrap().0;
        assert!(synced().is_empty());
        journal.append(&json!({ "id": 1 })).unwrap();
        journal.append(&json!({ "id": 2 })).unwrap();
        // Once before the file is created, and once with it in place: then everything above it, as
        // whoever made any of it may have died too.
        let above: Vec<_> = inner.ancestors().map(Path::to_owned).collect();
        assert!(above.contains(&dir) && above.len() > 3);
        assert_eq!(synced(), [vec![outer], above.clone()].concat());
        // An older version may have acknowledged a record without that.
        let mut journal = open(&inner.join("journal.jsonl")).unwrap().0;
        assert_eq!(synced(), above);
        journal.append(&json!({ "id": 3 })).unwrap();
        assert!(synced().is_empty());
    }

    #[test]
    fn a_directory_is_synced_until_the_journal_is_in_it() {
        let path = temporary_dir("journal-linked").join("journal.jsonl");
        let mut journal = open(&path).unwrap().0;
        let failed = journal.append_after(&json!({ "id": 1 }), |_| Err(io::Error::other("no")));
        assert!(failed.is_err() && path.exists() && !journal.linked);
        fs::remove_file(&path).unwrap();
        journal.append(&json!({ "id": 1 })).unwrap();
        assert!(journal.linked);
        assert_eq!(open(&path).unwrap().1, [1]);
    }

    #[test]
    #[cfg(unix)]
    fn a_journal_behind_a_link_is_continued_but_not_created() {
        use std::os::unix::fs::PermissionsExt;

        let dir = temporary_dir("journal-link");
        let (path, away) = (dir.join("journal.jsonl"), dir.join("away"));
        let target = away.join("target.jsonl");
        fs::create_dir(&away).unwrap();
        let mut early = open(&path).unwrap().0;
        symlink(&target, &path).unwrap();
        assert!(early.append(&json!({ "id": 1 })).is_err());
        assert!(
            open(&path)
                .unwrap_err()
                .contains("a link to what does not exist")
        );
        assert!(!target.exists());

        // Its own directory is the one to sync, and this one cannot be opened for that.
        fs::write(&target, "").unwrap();
        fs::set_permissions(&away, fs::Permissions::from_mode(0o300)).unwrap();
        let unsynced = File::open(&away).is_err();
        assert_eq!(early.append(&json!({ "id": 1 })).is_err(), unsynced);
        fs::set_permissions(&away, fs::Permissions::from_mode(0o700)).unwrap();
        if unsynced {
            early.append(&json!({ "id": 1 })).unwrap();
        }
        assert_eq!(fs::read_to_string(&target).unwrap(), "{\"id\":1}\n");

        // What a crash left unfinished stays beside the file it was in.
        fs::write(&target, "{\"id\":1}\n{\"id\"").unwrap();
        assert_eq!(open(&path).unwrap().1, [1]);
        let torn = away.join("target.jsonl.torn-1");
        assert_eq!(fs::read_to_string(torn).unwrap(), "{\"id\"");
    }

    /// A link, the file it leads to, and a copy that nothing but its name tells from that, if one may
    /// make links here.
    fn linked_and_copied(name: &str, held: &str) -> Option<[PathBuf; 3]> {
        let dir = temporary_dir(name);
        let [path, own, copy] = ["link", "own", "copy"].map(|name| dir.join(name));
        fs::write(&own, held).unwrap();
        fs::copy(&own, &copy).unwrap();
        #[cfg(windows)]
        {
            use std::os::windows::fs::FileTimesExt;
            let created = fs::metadata(&own).unwrap().created().unwrap();
            let copy = OpenOptions::new().write(true).open(&copy).unwrap();
            copy.set_times(fs::FileTimes::new().set_created(created))
                .unwrap();
        }
        let linked = symlink(&own, &path);
        assert!(linked.is_ok() || cfg!(windows));
        linked.is_ok().then_some([path, own, copy])
    }

    #[test]
    fn a_link_that_leads_to_a_copy_is_noticed_before_anything_is_written() {
        let Some([path, own, copy]) = linked_and_copied("journal-copy", "{\"id\":1}\n") else {
            return;
        };
        let lead_to = |target| {
            fs::remove_file(&path).unwrap();
            symlink(target, &path).unwrap();
        };
        let swapped = Journal::open::<Entry>(path.clone(), |_| {
            lead_to(&copy);
            Ok(())
        });
        assert!(swapped.is_err());
        lead_to(&own);
        let mut journal = open(&path).unwrap().0;
        journal.append(&json!({ "id": 2 })).unwrap();
        fs::write(&copy, fs::read(&own).unwrap()).unwrap();
        lead_to(&copy);
        let refused = journal.append(&json!({ "id": 3 }));
        assert!(matches!(refused, Err(JournalError::Changed { .. })));
        for either in [own, copy] {
            assert_eq!(open(&either).unwrap().1, [1, 2]);
        }
    }

    #[test]
    fn a_link_that_leads_elsewhere_as_the_first_record_is_written_is_noticed() {
        let Some([path, own, copy]) = linked_and_copied("journal-first", "") else {
            return;
        };
        let lead_to = |target| {
            fs::remove_file(&path)?;
            symlink(target, &path)
        };
        let mut journal = open(&path).unwrap().0;
        // A try that failed does not tie it to a file that it wrote nothing to.
        let failed = journal.append_after(&json!({ "id": 1 }), |_| Err(ErrorKind::Other.into()));
        assert!(matches!(failed, Err(JournalError::Io { .. })));
        lead_to(&copy).unwrap();
        let refused = journal.append_after(&json!({ "id": 1 }), |_| lead_to(&own));
        assert!(matches!(refused, Err(JournalError::Changed { .. })));
        for either in [own, copy] {
            assert!(fs::read(&either).unwrap().is_empty());
        }
    }

    #[cfg(unix)]
    #[test]
    fn every_link_on_the_way_to_a_journal_is_synced_like_the_journal() {
        use std::os::unix::fs::PermissionsExt;

        let dir = temporary_dir("journal-links");
        let names = ["first", "second", "third", "state", "volume/data/audit"];
        let [first, second, third, state, audit] = names.map(|name| {
            fs::create_dir_all(dir.join(name)).unwrap();
            dir.join(name)
        });
        let path = first.join("journal.jsonl");
        fs::write(third.join("journal"), "").unwrap();
        symlink("../third/journal", second.join("link")).unwrap();
        symlink(second.join("link"), &path).unwrap();
        // A link above the directory that the journal is in.
        fs::write(audit.join("journal"), "").unwrap();
        symlink("../volume/data", state.join("current")).unwrap();
        let data = dir.join("volume/data");
        for (path, on_the_way) in [
            (path, [&dir, &first, &second, &third].to_vec()),
            (
                state.join("current/audit/journal"),
                [&dir, &state, &data, &audit].to_vec(),
            ),
        ] {
            let mut journal = open(&path).unwrap().0;
            SYNCED.take();
            journal.append(&json!({ "id": 1 })).unwrap();
            let synced = SYNCED.take();
            let synced: Vec<_> = synced
                .iter()
                .map(|it| fs::canonicalize(it).unwrap())
                .collect();
            for directory in on_the_way {
                assert!(synced.contains(&fs::canonicalize(directory).unwrap()));
            }
            // What several of them are in is synced once.
            let once: std::collections::BTreeSet<_> = synced.iter().collect();
            assert!(synced.len() < once.len() + 3, "{synced:?}");
        }
        // One that may not be synced is an error, but keeps none of the others from it.
        let may = |mode| fs::set_permissions(&second, fs::Permissions::from_mode(mode)).unwrap();
        may(0o300);
        let is_denied = File::open(&second).is_err();
        SYNCED.take();
        let refused = sync_name(&first.join("journal.jsonl")).is_err();
        may(0o700);
        assert_eq!(refused, is_denied);
        let mut synced = SYNCED.take().into_iter();
        let third = fs::canonicalize(&third).unwrap();
        assert!(synced.any(|it| fs::canonicalize(it).unwrap() == third));
    }

    /// Runs this test again in a process that works in `directory`, as only one of its own can, and
    /// that has `value` in the environment as `name`. Fails with what it printed.
    #[cfg(unix)]
    pub(crate) fn run_again_in(directory: &Path, name: &str, value: &Path) -> Result<(), String> {
        let test = std::thread::current().name().unwrap().to_owned();
        let ran = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", &test])
            .env(name, value)
            .current_dir(directory)
            .output()
            .map_err(|error| error.to_string())?;
        let said = String::from_utf8_lossy(&ran.stdout);
        if ran.status.success() && said.contains("1 passed") {
            Ok(())
        } else {
            Err(said.into_owned())
        }
    }

    #[cfg(unix)]
    #[test]
    fn a_journal_below_a_directory_that_may_not_be_passed_takes_records() {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};

        const CLOSED: &str = "LUPUM_TEST_CLOSED_ABOVE_JOURNAL";
        let allow = |directory: &Path, mode| {
            fs::set_permissions(directory, fs::Permissions::from_mode(mode)).unwrap();
        };
        // The other process is told which one to close.
        let Some(closed) = std::env::var_os(CLOSED) else {
            let closed = fs::canonicalize(temporary_dir("journal-below")).unwrap();
            let work = closed.join("outer/inner/work");
            fs::create_dir_all(&work).unwrap();
            let ran = run_again_in(&work, CLOSED, &closed);
            allow(&closed, 0o700);
            ran.unwrap();
            assert!(work.join("data/journal.jsonl").is_file());
            return;
        };
        assert_eq!(fs::canonicalize("../../..").unwrap(), closed);
        fs::create_dir("../sibling").unwrap();
        let node = |path: &Path| fs::metadata(path).unwrap().ino();
        let reachable = ["data", ".", "..", "../.."].map(Path::new);
        allow(Path::new(&closed), 0o000);
        for id in [1, 2] {
            SYNCED.take();
            let (mut journal, held) = open(Path::new("data/journal.jsonl")).unwrap();
            assert_eq!(held.len(), id - 1);
            journal.append(&json!({ "id": id })).unwrap();
            let synced = SYNCED.take();
            for directory in reachable {
                let is_it =
                    |it: &PathBuf| fs::metadata(it).is_ok_and(|it| it.ino() == node(directory));
                assert!(synced.iter().any(is_it), "{directory:?}: {synced:?}");
            }
        }
        // A link here leads on from here, without a `.` before it that could make the path too long.
        std::os::unix::fs::symlink("data", "link").unwrap();
        let way = way_to(Path::new("link/journal.jsonl")).unwrap().unwrap();
        assert_eq!(way.names, ["link", "data/journal.jsonl"].map(Path::new));
        // What a path leaves by `..` has to be synced here too.
        let beside = Path::new("../sibling/journal.jsonl");
        takes_one_more(beside, &[]);
        allow(Path::new(".."), 0o300);
        let unsynced = File::open("..").is_err();
        let mut journal = open(beside).unwrap().0;
        assert_eq!(journal.append(&json!({ "id": 2 })).is_err(), unsynced);
        allow(Path::new(".."), 0o700);
    }

    #[cfg(unix)]
    #[test]
    fn a_journal_with_the_longest_path_there_can_be_takes_records() {
        // It may be behind a link.
        let dir = fs::canonicalize(temporary_dir("journal-far")).unwrap();
        for held in [&[][..], &[1]] {
            takes_one_more(&longest_in(&dir), held);
        }
    }

    /// The longest path there can be to a journal below `dir`, which is not empty.
    #[cfg(unix)]
    fn longest_in(dir: &Path) -> PathBuf {
        // Without the zero at its end.
        let longest = libc::PATH_MAX as usize - 1;
        let mut path = dir.as_os_str().to_owned();
        while path.len() + "/d/../j".len() < longest {
            let left = longest - path.len() - "/d/../j".len() - 1;
            // No name may have more than 255 bytes, nor may a single one be left for a separator.
            let len = if left > 200 { 100 } else { left.max(1) };
            path.push(format!("/{}", "a".repeat(len)));
        }
        fs::create_dir_all(Path::new(&path).join("d")).unwrap();
        path.push("/d/../j");
        assert_eq!(path.len(), longest);
        path.into()
    }

    #[cfg(unix)]
    fn takes_one_more(path: &Path, held: &[u64]) {
        let (mut journal, ids) = open(path).unwrap();
        assert_eq!(ids, held);
        journal.append(&json!({ "id": held.len() + 1 })).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn a_way_does_not_grow_where_a_link_leads_above_the_root() {
        let dir = fs::canonicalize(temporary_dir("journal-root")).unwrap();
        let link = dir.join("link");
        let above = format!("/{}{}", "../".repeat(300), dir.display());
        std::os::unix::fs::symlink(above, &link).unwrap();
        let far = longest_in(&dir);
        takes_one_more(&far, &[]);
        let way = way_to(&link.join(far.strip_prefix(&dir).unwrap()))
            .unwrap()
            .unwrap();
        assert_eq!(way.names, [link, dir.join(fs::canonicalize(&far).unwrap())]);
    }

    #[cfg(unix)]
    #[test]
    fn a_journal_too_far_below_for_its_whole_path_is_refused() {
        const FAR: &str = "LUPUM_TEST_FAR_BELOW";
        let path = Path::new("b").join("b".repeat(200)).join("journal.jsonl");
        if std::env::var_os(FAR).is_some() {
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(&path, "{\"id\":1}\n").unwrap();
            assert!(open(&path).is_err());
            assert_eq!(fs::read_to_string(&path).unwrap(), "{\"id\":1}\n");
            return;
        }
        let mut work = fs::canonicalize(temporary_dir("journal-too-far")).unwrap();
        while work.as_os_str().len() + 150 < libc::PATH_MAX as usize {
            work.push("a".repeat(100));
        }
        fs::create_dir_all(&work).unwrap();
        run_again_in(&work, FAR, &work).unwrap();
    }

    #[test]
    fn every_path_has_a_directory_to_sync() {
        for (path, directory) in [
            ("a/b", "a"),
            ("a", "."),
            ("/a", "/"),
            ("/", "/"),
            ("", ".."),
            (".", "./.."),
            ("..", "../.."),
            ("a/..", "a/../.."),
            ("a/.", "."),
        ] {
            assert_eq!(parent_of(Path::new(path)), Path::new(directory), "{path}");
        }
    }
}
