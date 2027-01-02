//! Socket identity is anchored to an open directory. Neither a pathname
//! nor the other process's UID alone identifies the intended daemon.

use alloc::{format, vec::Vec};
use std::{
    fs::{self, File},
    io::{self, ErrorKind},
    os::{
        fd::OwnedFd,
        unix::{fs::MetadataExt as _, net::UnixStream},
    },
    path::{Component, Path, PathBuf},
    time::{Duration, Instant},
};

use nix::unistd::Uid;
use rustix::{
    event::{PollFd, PollFlags, Timespec, poll},
    fs::{AtFlags, FileType, Mode, OFlags, open, statat},
    io::Errno,
    net::{AddressFamily, SocketAddrUnix, SocketType},
};

use crate::client::Fault;

pub(crate) const SOCKET: &str = "serve.sock";
pub(crate) const MAX_SOCKET_PATH_BYTES: usize = 103;
// Two decimal u64 values, a colon and a space.
pub(crate) const MAX_ADDRESS_BYTES: usize = 42;
const DIRECTORY: OFlags = OFlags::RDONLY
    .union(OFlags::DIRECTORY)
    .union(OFlags::NOFOLLOW)
    .union(OFlags::NONBLOCK)
    .union(OFlags::CLOEXEC);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum VerifyError {
    NotFound,
    NotPrivate,
    Changed,
    Io(ErrorKind),
}

impl VerifyError {
    pub(crate) fn into_fault(self) -> Fault {
        match self {
            Self::NotFound => Fault::Offline,
            Self::NotPrivate | Self::Changed => Fault::Identity,
            Self::Io(kind) => Fault::Io(kind),
        }
    }
}

fn filesystem(error: Errno) -> VerifyError {
    match error {
        Errno::NOENT => VerifyError::NotFound,
        Errno::NOTDIR | Errno::LOOP => VerifyError::NotPrivate,
        other => VerifyError::Io(io::Error::from(other).kind()),
    }
}

fn has_parent_dir(path: &Path) -> bool {
    path.components()
        .any(|component| matches!(component, Component::ParentDir))
}

pub(crate) struct Directory {
    pub(crate) file: File,
    path: PathBuf,
    socket: PathBuf,
}

impl Directory {
    pub(crate) fn open(path: &Path) -> Result<Self, Fault> {
        if has_parent_dir(path) {
            return Err(Fault::Identity);
        }
        let path: PathBuf = path.components().collect();
        if path.join(SOCKET).as_os_str().len() > MAX_SOCKET_PATH_BYTES {
            return Err(Fault::Identity);
        }
        Self::for_state(path).map_err(VerifyError::into_fault)
    }

    pub(crate) fn for_state(path: PathBuf) -> Result<Self, VerifyError> {
        if has_parent_dir(&path) {
            return Err(VerifyError::NotPrivate);
        }
        let socket = path.join(SOCKET);
        if !path.is_absolute() || socket.as_os_str().as_encoded_bytes().contains(&0) {
            return Err(VerifyError::NotPrivate);
        }
        let file = open(&path, DIRECTORY, Mode::empty()).map_err(filesystem)?;
        let directory = Self {
            file: file.into(),
            path,
            socket,
        };
        directory.verify()?;
        Ok(directory)
    }

    pub(crate) fn verify(&self) -> Result<fs::Metadata, VerifyError> {
        let metadata = self
            .file
            .metadata()
            .map_err(|error| VerifyError::Io(error.kind()))?;
        // An inherited setgid bit grants no access.
        if !metadata.is_dir()
            || metadata.uid() != Uid::effective().as_raw()
            || metadata.mode() & 0o5777 != 0o700
        {
            return Err(VerifyError::NotPrivate);
        }
        let current = match fs::symlink_metadata(&self.path) {
            Ok(current) => current,
            Err(error)
                if matches!(
                    Errno::from_io_error(&error),
                    Some(Errno::NOENT | Errno::NOTDIR | Errno::LOOP)
                ) =>
            {
                return Err(VerifyError::Changed);
            }
            Err(error) => return Err(VerifyError::Io(error.kind())),
        };
        if !current.is_dir() || (metadata.dev(), metadata.ino()) != (current.dev(), current.ino()) {
            return Err(VerifyError::Changed);
        }
        Ok(metadata)
    }

    pub(crate) fn address(&self) -> Result<Vec<u8>, VerifyError> {
        let metadata = self.verify()?;
        Ok(format!("{}:{} ", metadata.dev(), metadata.ino()).into_bytes())
    }

    pub(crate) fn socket(&self) -> &Path {
        &self.socket
    }

    pub(crate) fn require_socket(&self) -> Result<(), Fault> {
        self.verify().map_err(VerifyError::into_fault)?;
        let entry = statat(&self.file, SOCKET, AtFlags::SYMLINK_NOFOLLOW)
            .map_err(|error| filesystem(error).into_fault())?;
        if FileType::from_raw_mode(entry.st_mode) != FileType::Socket
            || entry.st_uid != Uid::effective().as_raw()
        {
            return Err(Fault::Identity);
        }
        Ok(())
    }

    #[cfg(target_os = "macos")]
    pub(crate) fn may_be_busy(&self) -> Result<bool, Fault> {
        use nix::fcntl::{FcntlArg, fcntl};
        use nix::libc::{F_UNLCK, F_WRLCK, SEEK_SET, flock};
        let mut lock = flock {
            l_start: 0,
            l_len: 0,
            l_pid: 0,
            l_type: F_WRLCK,
            l_whence: SEEK_SET as i16,
        };
        fcntl(&self.file, FcntlArg::F_GETLK(&mut lock))
            .map_err(|why| Fault::Io(io::Error::from(why).kind()))?;
        Ok(lock.l_type != F_UNLCK)
    }
}

/// Never block in connect on a saturated Unix listener.
pub(crate) fn connect(path: &Path) -> io::Result<UnixStream> {
    let socket = socket()?;
    rustix::net::connect(&socket, &SocketAddrUnix::new(path)?)?;
    Ok(socket.into())
}

/// Write to a Unix stream without raising SIGPIPE when the peer has closed.
pub(crate) fn write_stream(stream: &UnixStream, bytes: &[u8]) -> io::Result<usize> {
    #[cfg(target_os = "linux")]
    {
        rustix::net::send(stream, bytes, rustix::net::SendFlags::NOSIGNAL).map_err(io::Error::from)
    }
    #[cfg(not(target_os = "linux"))]
    {
        use std::io::Write as _;
        (&*stream).write(bytes)
    }
}

#[cfg(target_os = "linux")]
fn socket() -> rustix::io::Result<OwnedFd> {
    use rustix::net::SocketFlags;
    let flags = SocketFlags::CLOEXEC | SocketFlags::NONBLOCK;
    rustix::net::socket_with(AddressFamily::UNIX, SocketType::STREAM, flags, None)
}

#[cfg(target_os = "macos")]
fn socket() -> rustix::io::Result<OwnedFd> {
    let socket = rustix::net::socket(AddressFamily::UNIX, SocketType::STREAM, None)?;
    rustix::io::fcntl_setfd(&socket, rustix::io::FdFlags::CLOEXEC)?;
    rustix::io::ioctl_fionbio(&socket, true)?;
    rustix::net::sockopt::set_socket_nosigpipe(&socket, true)?;
    Ok(socket)
}

pub(crate) fn same_user(stream: &UnixStream) -> bool {
    #[cfg(target_os = "linux")]
    let peer = {
        use nix::sys::socket::{getsockopt, sockopt::PeerCredentials};
        getsockopt(stream, PeerCredentials).map(|credentials| Uid::from_raw(credentials.uid()))
    };
    #[cfg(target_os = "macos")]
    let peer = nix::unistd::getpeereid(stream).map(|(uid, _)| uid);
    peer.is_ok_and(|uid| uid == Uid::effective())
}

/// Wait for readiness, recomputing the remaining budget after interruption.
pub(crate) fn ready(
    fd: &impl std::os::fd::AsFd,
    events: PollFlags,
    until: Instant,
) -> io::Result<()> {
    loop {
        let left = until.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Err(ErrorKind::TimedOut.into());
        }
        let wait = Timespec::try_from(left.min(Duration::from_secs(3600))).expect("one hour fits");
        let mut fds = [PollFd::new(fd, events)];
        match poll(&mut fds, Some(&wait)) {
            Ok(0) | Err(Errno::INTR) => continue,
            Ok(_) => return Ok(()),
            Err(error) => return Err(error.into()),
        }
    }
}
