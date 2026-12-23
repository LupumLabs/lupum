//! Minimal `no_std` external communication traits for `wdaemon` and peer clients.
//!
//! Transports own sockets, deadlines, permissions, and process boundaries.
//! Implementing [`FrameRead`] and [`FrameWrite`] lets any host or client reuse
//! the exact wire framing and silence-before-frame discipline without pulling
//! in `std` or platform-specific code.

use alloc::vec;
use core::fmt;

use crate::protocol::{
    FrameError, READY_FRAME, READY_FRAME_LEN, REPLY_FRAME_LEN, REQUEST_HEADER_LEN, Reply, Request,
    RequestHeader, decode_ready, decode_reply, encode_reply, encode_request_header,
    request_payload,
};

/// Byte-oriented frame reader implemented by a concrete transport.
pub trait FrameRead {
    /// Transport-specific I/O or deadline error.
    type Error;

    /// Reads exactly `buf.len()` bytes or fails with a transport error.
    ///
    /// # Errors
    ///
    /// Returns the transport's error on EOF, deadline expiry, or I/O failure.
    fn read_exact(&mut self, buf: &mut [u8]) -> Result<(), Self::Error>;

    /// Reads the first byte of a frame, or returns `Ok(None)` when the
    /// transport's deadline expires before any byte of the frame arrives.
    ///
    /// Silence before any byte leaves the stream on a frame boundary so an owed
    /// frame can still be read whole later. Once a first byte is returned, the
    /// remaining bytes of that frame are read via [`Self::read_exact`], where a
    /// timeout is a framing-loss error.
    ///
    /// # Errors
    ///
    /// Returns the transport's error on EOF or non-timeout I/O failure.
    fn read_first_byte(&mut self) -> Result<Option<u8>, Self::Error>;
}

/// Byte-oriented frame writer implemented by a concrete transport.
pub trait FrameWrite {
    /// Transport-specific I/O or deadline error.
    type Error;

    /// Writes every byte in `buf` or fails with a transport error.
    ///
    /// # Errors
    ///
    /// Returns the transport's error on short write, deadline expiry, or I/O failure.
    fn write_all(&mut self, buf: &[u8]) -> Result<(), Self::Error>;
}

/// Failure reading or writing a `wdaemon` frame over a transport.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IoError<E> {
    /// Underlying transport error (EOF, timeout, broken pipe, etc.).
    Transport(E),
    /// Wire framing or payload validation failure.
    Frame(FrameError),
}

impl<E> From<FrameError> for IoError<E> {
    fn from(error: FrameError) -> Self {
        Self::Frame(error)
    }
}

impl<E: fmt::Display> fmt::Display for IoError<E> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Transport(error) => fmt::Display::fmt(error, formatter),
            Self::Frame(error) => fmt::Display::fmt(error, formatter),
        }
    }
}

impl<E: core::error::Error + 'static> core::error::Error for IoError<E> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Transport(error) => Some(error),
            Self::Frame(error) => Some(error),
        }
    }
}

/// Writes the 4-byte ready handshake frame.
///
/// # Errors
///
/// Returns [`IoError::Transport`] if writing fails.
pub fn write_ready<W: FrameWrite>(writer: &mut W) -> Result<(), IoError<W::Error>> {
    writer.write_all(&READY_FRAME).map_err(IoError::Transport)
}

/// Reads and validates the 4-byte ready handshake frame.
///
/// # Errors
///
/// Returns [`IoError::Transport`] on I/O failure or [`IoError::Frame`] on bad handshake bytes.
pub fn read_ready<R: FrameRead>(reader: &mut R) -> Result<(), IoError<R::Error>> {
    let mut frame = [0u8; READY_FRAME_LEN];
    reader.read_exact(&mut frame).map_err(IoError::Transport)?;
    decode_ready(frame).map_err(IoError::Frame)
}

/// Reads the ready handshake, or returns `Ok(false)` on silence before its first byte.
///
/// # Errors
///
/// Returns [`IoError::Transport`] on EOF, I/O error, or mid-frame timeout, and
/// [`IoError::Frame`] on invalid handshake bytes.
pub fn read_ready_or_silence<R: FrameRead>(reader: &mut R) -> Result<bool, IoError<R::Error>> {
    let Some(first) = reader.read_first_byte().map_err(IoError::Transport)? else {
        return Ok(false);
    };
    let mut frame = [0u8; READY_FRAME_LEN];
    frame[0] = first;
    reader
        .read_exact(&mut frame[1..])
        .map_err(IoError::Transport)?;
    decode_ready(frame).map(|()| true).map_err(IoError::Frame)
}

/// Writes a complete request frame (validated 7-byte header followed by payload).
///
/// # Errors
///
/// Returns [`IoError::Transport`] if writing either header or payload fails.
pub fn write_request<W: FrameWrite>(
    writer: &mut W,
    request: &Request,
) -> Result<(), IoError<W::Error>> {
    let header = encode_request_header(request);
    writer.write_all(&header).map_err(IoError::Transport)?;
    let payload = request_payload(request);
    if !payload.is_empty() {
        writer.write_all(payload).map_err(IoError::Transport)?;
    }
    Ok(())
}

/// Reads and validates a complete request frame.
///
/// Validates the 7-byte header before allocating any payload buffer.
///
/// # Errors
///
/// Returns [`IoError::Transport`] on I/O failure or [`IoError::Frame`] on invalid framing/path.
pub fn read_request<R: FrameRead>(reader: &mut R) -> Result<Request, IoError<R::Error>> {
    let mut raw_header = [0u8; REQUEST_HEADER_LEN];
    reader
        .read_exact(&mut raw_header)
        .map_err(IoError::Transport)?;
    let header = RequestHeader::decode(raw_header)?;
    let payload_len = header.payload_len();
    if payload_len == 0 {
        return header.finish(&[]).map_err(IoError::Frame);
    }
    let mut payload = vec![0u8; payload_len];
    reader
        .read_exact(&mut payload)
        .map_err(IoError::Transport)?;
    header.finish_owned(payload).map_err(IoError::Frame)
}

/// Writes a complete 5-byte reply frame.
///
/// # Errors
///
/// Returns [`IoError::Transport`] if writing fails.
pub fn write_reply<W: FrameWrite>(writer: &mut W, reply: Reply) -> Result<(), IoError<W::Error>> {
    let frame = encode_reply(reply);
    writer.write_all(&frame).map_err(IoError::Transport)
}

/// Reads and validates a complete 5-byte reply frame.
///
/// # Errors
///
/// Returns [`IoError::Transport`] on I/O failure or [`IoError::Frame`] on invalid framing.
pub fn read_reply<R: FrameRead>(reader: &mut R) -> Result<Reply, IoError<R::Error>> {
    let mut frame = [0u8; REPLY_FRAME_LEN];
    reader.read_exact(&mut frame).map_err(IoError::Transport)?;
    decode_reply(frame).map_err(IoError::Frame)
}

/// Reads one reply frame, or returns `Ok(None)` on silence before its first byte.
///
/// # Errors
///
/// Returns [`IoError::Transport`] on EOF, I/O error, or mid-frame timeout, and
/// [`IoError::Frame`] on invalid reply bytes.
pub fn read_reply_or_silence<R: FrameRead>(
    reader: &mut R,
) -> Result<Option<Reply>, IoError<R::Error>> {
    let Some(first) = reader.read_first_byte().map_err(IoError::Transport)? else {
        return Ok(None);
    };
    let mut frame = [0u8; REPLY_FRAME_LEN];
    frame[0] = first;
    reader
        .read_exact(&mut frame[1..])
        .map_err(IoError::Transport)?;
    decode_reply(frame).map(Some).map_err(IoError::Frame)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::protocol::{FRAME_MAGIC, OpenPath, PathError};
    use alloc::{collections::VecDeque, vec::Vec};

    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    enum MockError {
        Eof,
        TimedOut,
    }

    struct MockStream {
        bytes: VecDeque<u8>,
        silent_on_empty: bool,
    }

    impl MockStream {
        fn from_slice(data: &[u8], silent_on_empty: bool) -> Self {
            Self {
                bytes: data.iter().copied().collect(),
                silent_on_empty,
            }
        }
    }

    impl FrameRead for MockStream {
        type Error = MockError;

        fn read_exact(&mut self, buf: &mut [u8]) -> Result<(), Self::Error> {
            for slot in buf {
                let Some(byte) = self.bytes.pop_front() else {
                    return Err(if self.silent_on_empty {
                        MockError::TimedOut
                    } else {
                        MockError::Eof
                    });
                };
                *slot = byte;
            }
            Ok(())
        }

        fn read_first_byte(&mut self) -> Result<Option<u8>, Self::Error> {
            match self.bytes.pop_front() {
                Some(byte) => Ok(Some(byte)),
                None if self.silent_on_empty => Ok(None),
                None => Err(MockError::Eof),
            }
        }
    }

    impl FrameWrite for Vec<u8> {
        type Error = core::convert::Infallible;

        fn write_all(&mut self, buf: &[u8]) -> Result<(), Self::Error> {
            self.extend_from_slice(buf);
            Ok(())
        }
    }

    #[test]
    fn round_trip_over_mock_transport() {
        let mut wire = Vec::new();
        write_ready(&mut wire).unwrap();
        let open = Request::Open(OpenPath::new("/tmp/note.txt".into()).unwrap());
        write_request(&mut wire, &open).unwrap();
        write_request(&mut wire, &Request::Status).unwrap();
        write_request(&mut wire, &Request::Stop).unwrap();
        write_reply(&mut wire, Reply::Opened).unwrap();
        write_reply(&mut wire, Reply::OutcomeUnknown).unwrap();

        let mut reader = MockStream::from_slice(&wire, false);
        read_ready(&mut reader).unwrap();
        assert_eq!(read_request(&mut reader).unwrap(), open);
        assert_eq!(read_request(&mut reader).unwrap(), Request::Status);
        assert_eq!(read_request(&mut reader).unwrap(), Request::Stop);
        assert_eq!(read_reply(&mut reader).unwrap(), Reply::Opened);
        assert_eq!(read_reply(&mut reader).unwrap(), Reply::OutcomeUnknown);
    }

    #[test]
    fn silence_before_frame_preserves_boundary_while_partial_frame_fails() {
        let mut silent = MockStream::from_slice(&[], true);
        assert_eq!(read_reply_or_silence(&mut silent), Ok(None));
        assert_eq!(read_ready_or_silence(&mut silent), Ok(false));

        let mut partial_reply = MockStream::from_slice(&FRAME_MAGIC[..3], true);
        assert_eq!(
            read_reply_or_silence(&mut partial_reply),
            Err(IoError::Transport(MockError::TimedOut))
        );

        let mut partial_ready = MockStream::from_slice(&READY_FRAME[..2], true);
        assert_eq!(
            read_ready_or_silence(&mut partial_ready),
            Err(IoError::Transport(MockError::TimedOut))
        );
    }

    #[test]
    fn every_request_truncation_is_refused() {
        let mut wire = Vec::new();
        write_request(
            &mut wire,
            &Request::Open(OpenPath::new("/test".into()).unwrap()),
        )
        .unwrap();
        for end in 0..wire.len() {
            let mut reader = MockStream::from_slice(&wire[..end], false);
            assert_eq!(
                read_request(&mut reader),
                Err(IoError::Transport(MockError::Eof))
            );
        }
    }

    #[test]
    fn invalid_frame_surfaces_typed_frame_error() {
        let mut reader = MockStream::from_slice(b"WDM1\0\0\x02ab", false);
        assert_eq!(
            read_request(&mut reader),
            Err(IoError::Frame(FrameError::InvalidPath(PathError::Relative)))
        );
    }
}
