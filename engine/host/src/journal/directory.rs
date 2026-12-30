//! A directory that is held open, so that nothing is done in another one that took its name.

use std::ffi::{OsStr, OsString};
use std::fs::{self, File};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

#[cfg(unix)]
use rustix::fs::{AtFlags, Dir, FileType, Mode, OFlags, fstat, openat, renameat, statat, unlinkat};
#[cfg(unix)]
use rustix::io::{Errno, retry_on_intr};

use super::{is_denied, is_unsupported, leads_by, open_regular, to_read};

/// A directory, found once and used from then on, whatever its path leads to by then.
///
/// This tells of a directory that was moved, as by a person who restores a backup. It is no defense
/// against a process that replaces it at the worst moment.
///
/// Elsewhere than on Unix nothing opens a file by a directory that is open. But Windows lets nobody
/// rename or remove one that is, nor what it is in, so there the path without links stays its own.
#[derive(Clone)]
pub(crate) struct Directory {
    pub(crate) path: PathBuf,
    #[cfg(unix)]
    found: fs::Metadata,
    #[cfg(not(unix))]
    real: PathBuf,
    /// Not every directory can be opened. One that cannot is only read from, by its path.
    held: Option<Arc<File>>,
}

/// What has a name in a [`Directory`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Entry {
    File,
    /// A link that leads to no directory.
    Link,
    Other,
}

impl Directory {
    pub(crate) fn hold(path: &Path) -> io::Result<Self> {
        #[cfg(unix)]
        {
            let held = unless_refused(super::open_directory(path))?;
            Ok(Self {
                path: path.to_owned(),
                found: match &held {
                    Some(held) => held.metadata()?,
                    None => fs::metadata(path)?,
                },
                held: held.map(Arc::new),
            })
        }
        #[cfg(not(unix))]
        {
            let real = fs::canonicalize(path)?;
            Ok(Self {
                path: path.to_owned(),
                held: unless_refused(hold_open(&real))?.map(Arc::new),
                real,
            })
        }
    }

    /// Fails if its path leads to another one now.
    pub(crate) fn ensure_in_place(&self) -> io::Result<()> {
        #[cfg(unix)]
        let is_in_place = super::is_same(&self.found, &fs::metadata(&self.path)?);
        #[cfg(not(unix))]
        let is_in_place = self.real == fs::canonicalize(&self.path)?;
        if is_in_place {
            Ok(())
        } else {
            Err(io::Error::other(
                "another directory took its place since the gateway started",
            ))
        }
    }

    /// Fails unless it is held, without which nothing may be changed in it.
    pub(crate) fn held(&self) -> io::Result<&File> {
        if let Some(held) = &self.held {
            return Ok(held);
        }
        #[cfg(unix)]
        super::open_directory(&self.path)?;
        #[cfg(not(unix))]
        hold_open(&self.real)?;
        Err(io::Error::other(
            "it could not be opened when the gateway started",
        ))
    }

    /// Syncs it, or does nothing where that cannot be done.
    pub(crate) fn sync_if_possible(&self) -> io::Result<()> {
        #[cfg(test)]
        super::before_syncing(&self.path);
        if cfg!(not(unix)) {
            return Ok(());
        }
        match self.held().and_then(File::sync_all) {
            Err(error) if is_unsupported(&error) => Ok(()),
            synced => synced,
        }
    }

    /// Opens a regular file to read it.
    pub(crate) fn open(&self, name: &str) -> io::Result<File> {
        #[cfg(test)]
        super::before_opening(&self.path);
        #[cfg(unix)]
        if let Some(held) = &self.held {
            // The same as `to_read`.
            let flags = OFlags::RDONLY | OFlags::NONBLOCK | OFlags::CLOEXEC;
            let opened = retry_on_intr(|| openat(held, name, flags, Mode::empty()))?;
            return super::ensure_regular(File::from(opened));
        }
        open_regular(&to_read(), &self.path_of(name))
    }

    /// Opens a regular file to read it, and to sync it, for which Windows has to be able to write.
    pub(crate) fn open_to_sync(&self, name: &str) -> io::Result<File> {
        if cfg!(windows) {
            open_regular(to_read().write(true), &self.path_of(name))
        } else {
            self.open(name)
        }
    }

    /// What `name` is, if there is anything that has it.
    pub(crate) fn entry(&self, name: &str) -> io::Result<Option<Entry>> {
        #[cfg(unix)]
        let (kind, is_directory) = {
            let held = self.held()?;
            let found = match statat(held, name, AtFlags::SYMLINK_NOFOLLOW) {
                Err(Errno::NOENT) => return Ok(None),
                found => FileType::from_raw_mode(found?.st_mode),
            };
            let kind = (found.is_file(), found.is_symlink());
            let is_directory = match statat(held, name, AtFlags::empty()) {
                Err(Errno::NOENT | Errno::NOTDIR | Errno::LOOP) => false,
                found => FileType::from_raw_mode(found?.st_mode).is_dir(),
            };
            (kind, is_directory)
        };
        #[cfg(not(unix))]
        let (kind, is_directory) = {
            let path = self.path_of(name);
            let found = match fs::symlink_metadata(&path) {
                Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
                found => found?,
            };
            ((found.is_file(), found.is_symlink()), path.is_dir())
        };
        Ok(Some(match kind {
            (true, _) => Entry::File,
            (_, true) if !is_directory => Entry::Link,
            _ => Entry::Other,
        }))
    }

    /// Fails unless `name` is itself a name of `file`, and not of a link to it.
    pub(crate) fn ensure_names(&self, name: &str, file: &File) -> io::Result<()> {
        #[cfg(unix)]
        {
            if self.has(name, AtFlags::SYMLINK_NOFOLLOW, file)? {
                Ok(())
            } else {
                Err(io::Error::other("another file took its place"))
            }
        }
        #[cfg(not(unix))]
        super::in_place(&self.path_of(name), file)
    }

    /// Whether `name` leads to `file`.
    pub(crate) fn leads_to(&self, name: &str, file: &File) -> io::Result<bool> {
        #[cfg(unix)]
        {
            self.has(name, AtFlags::empty(), file)
        }
        #[cfg(not(unix))]
        super::leads_to(&self.path_of(name), file)
    }

    #[cfg(unix)]
    fn has(&self, name: &str, flags: AtFlags, file: &File) -> io::Result<bool> {
        match statat(self.held()?, name, flags) {
            // The last one says that a link leads to itself.
            Err(Errno::NOENT | Errno::NOTDIR | Errno::LOOP) => Ok(false),
            found => {
                let (found, file) = (found?, fstat(file)?);
                Ok(FileType::from_raw_mode(found.st_mode).is_file()
                    && (found.st_dev, found.st_ino) == (file.st_dev, file.st_ino))
            }
        }
    }

    /// Creates `<name>.partial-1`, or the next number that is free. Nothing that is already there is
    /// written to, not even through a link. If it is `private`, nobody else may read it.
    pub(crate) fn create_partial(&self, name: &str, private: bool) -> io::Result<Partial<'_>> {
        self.held()?;
        let mut count = 1;
        loop {
            let partial = format!("{name}.partial-{count}");
            match self.create_new(&partial, private) {
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => count += 1,
                created => {
                    return Ok(Partial {
                        directory: self,
                        file: created?,
                        name: partial,
                    });
                }
            }
        }
    }

    fn create_new(&self, name: &str, private: bool) -> io::Result<File> {
        #[cfg(unix)]
        {
            let held = self.held()?;
            let flags = OFlags::RDWR | OFlags::CREATE | OFlags::EXCL | OFlags::CLOEXEC;
            let mode = Mode::from_raw_mode(if private { 0o600 } else { 0o666 });
            Ok(retry_on_intr(|| openat(held, name, flags, mode))?.into())
        }
        #[cfg(not(unix))]
        {
            let mut options = fs::OpenOptions::new();
            if private {
                super::only_for_us(&mut options)?;
            }
            let options = options.read(true).write(true).create_new(true);
            options.open(self.path_of(name))
        }
    }

    /// The names of all links in it.
    pub(crate) fn links(&self) -> io::Result<Vec<OsString>> {
        let mut links = Vec::new();
        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStrExt;
            let held = self.held()?;
            for entry in Dir::read_from(held)? {
                let entry = entry?;
                let kind = match entry.file_type() {
                    // Some file systems do not tell.
                    FileType::Unknown => {
                        let found = statat(held, entry.file_name(), AtFlags::SYMLINK_NOFOLLOW)?;
                        FileType::from_raw_mode(found.st_mode)
                    }
                    kind => kind,
                };
                if kind.is_symlink() {
                    links.push(OsStr::from_bytes(entry.file_name().to_bytes()).to_owned());
                }
            }
        }
        #[cfg(not(unix))]
        for entry in fs::read_dir(&self.real)? {
            let entry = entry?;
            if entry.file_type()?.is_symlink() {
                links.push(entry.file_name());
            }
        }
        Ok(links)
    }

    /// Whether the link `other` leads to `name` in it. An error if it cannot be followed to its end.
    /// This goes by paths, so the directory has to be in place after it too.
    pub(crate) fn link_leads_by(&self, other: &OsStr, name: &str) -> io::Result<bool> {
        #[cfg(unix)]
        let (here, directory) = (&self.path, &self.found);
        // Its length may have changed since.
        #[cfg(not(unix))]
        let (here, directory) = (&self.real, &fs::metadata(&self.real)?);
        leads_by(&here.join(other), directory, name)
    }

    /// The path of an entry, for messages, and where it can only be opened by that.
    pub(crate) fn path_of(&self, name: &str) -> PathBuf {
        #[cfg(unix)]
        let here = &self.path;
        #[cfg(not(unix))]
        let here = &self.real;
        here.join(name)
    }
}

/// `None` if this process may never open it. Any other failure may pass, and is one.
fn unless_refused(opened: io::Result<File>) -> io::Result<Option<File>> {
    #[cfg(test)]
    let opened = super::tests::HOLDING_FAILS
        .take()
        .map_or(opened, |kind| Err(kind.into()));
    match opened {
        Err(error) if is_denied(&error) || is_unsupported(&error) => Ok(None),
        opened => opened.map(Some),
    }
}

/// Opens a directory so that nobody can rename or remove it meanwhile.
#[cfg(windows)]
fn hold_open(directory: &Path) -> io::Result<File> {
    use std::os::windows::fs::OpenOptionsExt;
    /// `FILE_FLAG_BACKUP_SEMANTICS`, without which it opens files only.
    const DIRECTORIES_TOO: u32 = 0x0200_0000;
    let mut options = to_read();
    options.custom_flags(DIRECTORIES_TOO).open(directory)
}

#[cfg(not(any(unix, windows)))]
fn hold_open(_: &Path) -> io::Result<File> {
    Err(io::ErrorKind::Unsupported.into())
}

/// A new file in a [`Directory`] that is to take the name of another once it is whole.
pub(crate) struct Partial<'a> {
    pub(crate) directory: &'a Directory,
    pub(crate) name: String,
    pub(crate) file: File,
}

impl Partial<'_> {
    /// Gives it `name`, whatever has that now.
    pub(crate) fn rename(&self, name: &str) -> io::Result<()> {
        #[cfg(unix)]
        {
            let held = self.directory.held()?;
            Ok(renameat(held, self.name.as_str(), held, name)?)
        }
        #[cfg(not(unix))]
        fs::rename(
            self.directory.path_of(&self.name),
            self.directory.path_of(name),
        )
    }

    /// Removes it, unless something else is seen to have its name. This cannot tell if that comes
    /// between the look and the removal, which none that holds the journal's lock would do.
    pub(crate) fn discard(&self) {
        if self.directory.ensure_names(&self.name, &self.file).is_err() {
            return;
        }
        #[cfg(unix)]
        if let Ok(held) = self.directory.held() {
            let _ = unlinkat(held, self.name.as_str(), AtFlags::empty());
        }
        #[cfg(not(unix))]
        let _ = fs::remove_file(self.directory.path_of(&self.name));
    }
}
