//! One connection per operation. An incomplete request has no delimiter.

use super::{DeliveryError, Fault, Frame, Transport};
use crate::{
    local::{self, Directory, VerifyError},
    wire::{MAX_ANSWER_BYTES, MAX_REQUEST_BYTES, ProtocolError},
};
use alloc::vec::Vec;
use core::fmt;
use rustix::event::PollFlags;
use std::{
    io::{self, ErrorKind, Read as _},
    net::Shutdown,
    os::{
        fd::{AsFd as _, BorrowedFd},
        unix::net::UnixStream,
    },
    path::Path,
    thread,
    time::{Duration, Instant},
};

#[cfg(test)]
mod tests;

/// An open private state directory. A daemon can restart there; the final
/// directory component and `serve.sock` entry must not be symlinks (ancestor
/// symlinks are permitted). During a transient path replacement by the same
/// UID, every request still carries the pinned directory's `dev:ino` address
/// so a daemon serving another directory refuses execution.
pub struct UnixDoor {
    directory: Directory,
}

impl fmt::Debug for UnixDoor {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnixDoor").finish_non_exhaustive()
    }
}

impl UnixDoor {
    /// Resolve a private state directory, without creating or modifying it.
    ///
    /// # Errors
    ///
    /// Fails on missing, relative, parent-traversing (`..`), non-private, or
    /// oversized paths, or when the final directory component is a symlink.
    /// Ancestor symlinks (such as `/tmp` or `/var` on macOS) are permitted.
    pub fn open(state: &Path) -> Result<Self, Fault> {
        Directory::open(state).map(|directory| Self { directory })
    }

    /// Borrow the pinned directory, for instance to observe a local wakeup.
    #[must_use]
    pub fn directory(&self) -> BorrowedFd<'_> {
        self.directory.file.as_fd()
    }

    fn reach(&self, until: Instant) -> Result<(UnixStream, Vec<u8>), Fault> {
        let address = self.directory.address().map_err(VerifyError::into_fault)?;
        let stream = loop {
            self.directory.require_socket()?;
            if Instant::now() >= until {
                return Err(Fault::Timeout);
            }
            match local::connect(self.directory.socket()) {
                Ok(stream) => break stream,
                Err(error) if error.kind() == ErrorKind::Interrupted => continue,
                // A simultaneous restart can leave a short gap between checks.
                Err(error) if error.kind() == ErrorKind::NotFound => {}
                Err(error) if error.kind() == ErrorKind::ConnectionRefused => {
                    self.directory.require_socket()?;
                    #[cfg(target_os = "macos")]
                    if !self.directory.may_be_busy()? {
                        return Err(Fault::Offline);
                    }
                    #[cfg(target_os = "linux")]
                    return Err(Fault::Offline);
                }
                Err(error) if error.kind() == ErrorKind::WouldBlock => return Err(Fault::Busy),
                Err(error) => return Err(error.kind().into()),
            }
            thread::sleep(
                Duration::from_millis(20).min(until.saturating_duration_since(Instant::now())),
            );
        };
        self.verify_peer(&stream, local::same_user(&stream))?;
        Ok((stream, address))
    }

    fn verify_peer(&self, stream: &UnixStream, same_user: bool) -> Result<(), Fault> {
        if !same_user {
            let _ = stream.shutdown(Shutdown::Write);
            return Err(Fault::Identity);
        }
        if let Err(error) = self.directory.require_socket() {
            let _ = stream.shutdown(Shutdown::Write);
            return Err(error);
        }
        Ok(())
    }

    /// Check reachability without delivering any application request.
    ///
    /// # Errors
    ///
    /// Reports identity, availability or deadline failures.
    pub fn listens(&self, until: Instant) -> Result<(), Fault> {
        let (stream, _) = self.reach(until)?;
        let _ = stream.shutdown(Shutdown::Write);
        self.directory.require_socket()
    }

    /// Send a validated line of any supported application dialect.
    ///
    /// # Errors
    ///
    /// Once the delimiter is sent, only a complete response confirms delivery.
    pub fn exchange(&self, request: Frame<'_>, until: Instant) -> Result<Vec<u8>, DeliveryError> {
        let (stream, mut bytes) = self.reach(until).map_err(DeliveryError::NotTaken)?;
        let extra = request.bytes().len() + 1;
        let total = bytes
            .len()
            .checked_add(extra)
            .ok_or(DeliveryError::NotTaken(Fault::Protocol(
                ProtocolError::Limit,
            )))?;
        if bytes.len() > local::MAX_ADDRESS_BYTES
            || total > local::MAX_ADDRESS_BYTES + MAX_REQUEST_BYTES
        {
            return Err(DeliveryError::NotTaken(Fault::Protocol(
                ProtocolError::Limit,
            )));
        }
        bytes.reserve_exact(extra);
        bytes.extend_from_slice(request.bytes());
        bytes.push(b'\n');
        exchange_stream(&stream, &bytes, until)
    }
}

fn exchange_stream(
    stream: &UnixStream,
    bytes: &[u8],
    until: Instant,
) -> Result<Vec<u8>, DeliveryError> {
    let sent = send(stream, bytes, until);
    let _ = stream.shutdown(Shutdown::Write);
    // A busy daemon may refuse before reading the whole line. Without a
    // complete answer, only a sent delimiter makes delivery uncertain.
    match (receive(stream, until), sent) {
        (Ok(answer), _) => Ok(answer),
        (Err(_), Err(error)) => Err(DeliveryError::NotTaken(error.kind().into())),
        (Err(fault), Ok(())) => Err(DeliveryError::Unanswered(fault)),
    }
}

impl Transport for UnixDoor {
    fn ask(&mut self, request: Frame<'_>, until: Instant) -> Result<Vec<u8>, DeliveryError> {
        self.exchange(request, until)
    }
}

fn send(stream: &UnixStream, mut bytes: &[u8], until: Instant) -> io::Result<()> {
    while !bytes.is_empty() {
        if Instant::now() >= until {
            return Err(ErrorKind::TimedOut.into());
        }
        match local::write_stream(stream, bytes) {
            Ok(0) => return Err(ErrorKind::WriteZero.into()),
            Ok(n) => bytes = &bytes[n..],
            Err(error) if error.kind() == ErrorKind::Interrupted => continue,
            Err(error) if error.kind() == ErrorKind::WouldBlock => {
                local::ready(stream, PollFlags::OUT, until)?
            }
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

fn reset_outcome(answer: &[u8]) -> Result<(), Fault> {
    if answer.ends_with(b"\n") {
        Ok(())
    } else {
        Err(Fault::Io(ErrorKind::ConnectionReset))
    }
}

fn receive(mut stream: &UnixStream, until: Instant) -> Result<Vec<u8>, Fault> {
    let mut answer = Vec::new();
    let mut buffer = [0; 16 * 1024];
    loop {
        if Instant::now() >= until {
            return Err(Fault::Timeout);
        }
        let n = match stream.read(&mut buffer) {
            Ok(n) => n,
            Err(error) if error.kind() == ErrorKind::Interrupted => continue,
            Err(error) if error.kind() == ErrorKind::WouldBlock => {
                local::ready(stream, PollFlags::IN, until)
                    .map_err(|error| Fault::from(error.kind()))?;
                continue;
            }
            // A server that refused early may have left request bytes unread,
            // causing ECONNRESET only after delivering a complete line.
            Err(error) if error.kind() == ErrorKind::ConnectionReset => {
                reset_outcome(&answer)?;
                0
            }
            Err(error) => return Err(error.kind().into()),
        };
        if n == 0 {
            break;
        }
        if n > MAX_ANSWER_BYTES - answer.len() {
            return Err(Fault::Protocol(ProtocolError::Limit));
        }
        answer.extend_from_slice(&buffer[..n]);
    }
    if answer.pop() != Some(b'\n') || answer.is_empty() || answer.contains(&b'\n') {
        return Err(Fault::Protocol(ProtocolError::Encoding));
    }
    Ok(answer)
}
