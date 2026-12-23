//! Validated wire types and sans-I/O framing for `wdaemon` communication.
//!
//! All framing bounds are checked on fixed-size headers before any payload
//! buffer is allocated, and path invariants are enforced in `no_std` without
//! host OS path normalization.

use alloc::{string::String, vec::Vec};
use core::{fmt, num::NonZeroU16};

/// Maximum UTF-8 byte length of an admitted wire path.
pub const MAX_PATH_BYTES: usize = 4096;

/// Wire frame prefix for `wdaemon` version 1 requests and replies.
pub const FRAME_MAGIC: [u8; 4] = *b"WDM1";

/// Wire handshake sent by a ready peer before accepting a request.
pub const READY_FRAME: [u8; 4] = *b"WDY1";

/// Byte length of a request frame header (`FRAME_MAGIC` + tag + big-endian length).
pub const REQUEST_HEADER_LEN: usize = 7;

/// Byte length of a reply frame (`FRAME_MAGIC` + status byte).
pub const REPLY_FRAME_LEN: usize = 5;

/// Byte length of a ready handshake frame.
pub const READY_FRAME_LEN: usize = 4;

/// Maximum total bytes of any encoded request frame.
pub const MAX_REQUEST_FRAME_LEN: usize = REQUEST_HEADER_LEN + MAX_PATH_BYTES;

const TAG_OPEN: u8 = 0;
const TAG_STATUS: u8 = 1;
const TAG_STOP: u8 = 2;

/// An absolute UTF-8 POSIX path with bounded wire storage.
///
/// Filesystem policy remains in the host editor; this type enforces only the
/// transport boundary invariants: leading `/`, no NUL byte, and at most
/// [`MAX_PATH_BYTES`] UTF-8 bytes.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct OpenPath(String);

impl OpenPath {
    /// Validates an absolute path without resolving symlinks or normalizing whitespace.
    ///
    /// # Errors
    ///
    /// Returns [`PathError`] when the path violates a wire invariant.
    pub fn new(path: String) -> Result<Self, PathError> {
        if path.len() > MAX_PATH_BYTES {
            return Err(PathError::TooLong);
        }
        if path.as_bytes().contains(&0) {
            return Err(PathError::Nul);
        }
        if !path.starts_with('/') {
            return Err(PathError::Relative);
        }
        Ok(Self(path))
    }

    /// Returns the validated path string verbatim.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// Returns the validated UTF-8 path bytes.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        self.0.as_bytes()
    }

    /// Consumes the path and returns its owned UTF-8 storage.
    #[must_use]
    pub fn into_string(self) -> String {
        self.0
    }
}

impl AsRef<str> for OpenPath {
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl fmt::Display for OpenPath {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.as_str())
    }
}

impl From<OpenPath> for String {
    fn from(path: OpenPath) -> Self {
        path.0
    }
}

impl TryFrom<String> for OpenPath {
    type Error = PathError;

    fn try_from(value: String) -> Result<Self, Self::Error> {
        Self::new(value)
    }
}

/// Reason a path cannot cross the command boundary.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum PathError {
    /// The path does not begin with `/`.
    #[error("open path must be absolute")]
    Relative,
    /// The path exceeds [`MAX_PATH_BYTES`] UTF-8 bytes.
    #[error("open path exceeds {MAX_PATH_BYTES} bytes")]
    TooLong,
    /// The path contains an interior NUL byte.
    #[error("open path contains NUL")]
    Nul,
}

/// Operations granted across the local command boundary.
///
/// The protocol exposes only bounded editor commands, never shell execution.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Request {
    /// Apply the host editor's guarded open operation in the focused view.
    Open(OpenPath),
    /// Observe whether the service owns a live renderer.
    Status,
    /// Stop the service when no renderer remains alive.
    Stop,
}

/// Terminal transport or owner result for a single request.
///
/// None of these variants acknowledges first paint or durability.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[repr(u8)]
pub enum Reply {
    /// The buffer owner accepted the open operation.
    Opened = 0,
    /// Opening would discard unsaved changes.
    Modified = 1,
    /// Filesystem policy, bounded reading, or text validation refused the open.
    OpenFailed = 2,
    /// No eligible editor owner or usable renderer channel exists.
    Unavailable = 3,
    /// A renderer process remains alive.
    Running = 4,
    /// No renderer process remains alive.
    Idle = 5,
    /// The idle service accepted shutdown.
    Stopped = 6,
    /// Capacity or an active renderer prevents this operation.
    Busy = 7,
    /// Delivery began, but completion could not be established. Do not retry automatically.
    OutcomeUnknown = 8,
    /// The peer sent malformed or unsupported input.
    InvalidRequest = 9,
}

impl Reply {
    /// Returns whether this reply may legally originate from a renderer process.
    #[must_use]
    pub const fn is_renderer_reply(self) -> bool {
        matches!(
            self,
            Self::Opened
                | Self::Modified
                | Self::OpenFailed
                | Self::Unavailable
                | Self::Busy
                | Self::OutcomeUnknown
        )
    }
}

impl TryFrom<u8> for Reply {
    type Error = FrameError;

    fn try_from(byte: u8) -> Result<Self, Self::Error> {
        match byte {
            0 => Ok(Self::Opened),
            1 => Ok(Self::Modified),
            2 => Ok(Self::OpenFailed),
            3 => Ok(Self::Unavailable),
            4 => Ok(Self::Running),
            5 => Ok(Self::Idle),
            6 => Ok(Self::Stopped),
            7 => Ok(Self::Busy),
            8 => Ok(Self::OutcomeUnknown),
            9 => Ok(Self::InvalidRequest),
            other => Err(FrameError::UnknownReply(other)),
        }
    }
}

impl fmt::Display for Reply {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::Opened => "opened (first paint is not acknowledged)",
            Self::Modified => "refused: unsaved changes",
            Self::OpenFailed => "refused: file policy, read, or text validation",
            Self::Unavailable => "renderer unavailable",
            Self::Running => "renderer running",
            Self::Idle => "idle",
            Self::Stopped => "stopped",
            Self::Busy => "busy",
            Self::OutcomeUnknown => "open outcome unknown; inspect editor before retrying",
            Self::InvalidRequest => "invalid request",
        })
    }
}

/// Results that an editor owner may publish for an admitted open request.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum OpenOutcome {
    /// Guarded open was accepted by the buffer owner.
    Opened,
    /// The operation would destroy unsaved changes.
    Modified,
    /// Filesystem policy, bounded reading, or text validation refused the path.
    Refused,
    /// No eligible editor owner remains.
    Unavailable,
}

impl From<OpenOutcome> for Reply {
    fn from(outcome: OpenOutcome) -> Self {
        match outcome {
            OpenOutcome::Opened => Self::Opened,
            OpenOutcome::Modified => Self::Modified,
            OpenOutcome::Refused => Self::OpenFailed,
            OpenOutcome::Unavailable => Self::Unavailable,
        }
    }
}

/// Error decoding or encoding a `wdaemon` wire frame.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum FrameError {
    /// Frame prefix did not match [`FRAME_MAGIC`].
    #[error("invalid wdaemon frame magic")]
    BadMagic,
    /// Request tag byte was not recognized.
    #[error("unknown wdaemon request tag {0}")]
    UnknownTag(u8),
    /// Request payload length violated the tag's length invariant.
    #[error("invalid payload length {len} for wdaemon request tag {tag}")]
    InvalidLength {
        /// Request tag byte.
        tag: u8,
        /// Declared big-endian payload length.
        len: u16,
    },
    /// Supplied payload slice did not match the validated header's declared length.
    #[error("payload length mismatch: header declared {expected} bytes, got {actual}")]
    PayloadLengthMismatch {
        /// Exact payload byte length declared by the validated header.
        expected: usize,
        /// Actual byte length supplied by the caller.
        actual: usize,
    },
    /// Payload bytes were not valid UTF-8.
    #[error("wdaemon request payload is not valid UTF-8")]
    InvalidUtf8,
    /// Decoded path failed [`OpenPath`] validation.
    #[error(transparent)]
    InvalidPath(#[from] PathError),
    /// Reply status byte was not recognized.
    #[error("unknown wdaemon reply code {0}")]
    UnknownReply(u8),
    /// Ready handshake did not match [`READY_FRAME`].
    #[error("invalid wdaemon ready handshake")]
    BadReady,
    /// Caller buffer length did not match the frame's required byte count.
    #[error("buffer too small: need {required} bytes, have {available}")]
    BufferTooSmall {
        /// Bytes required by the frame.
        required: usize,
        /// Bytes available in the caller's slice.
        available: usize,
    },
}

/// A validated 7-byte request header awaiting its payload bytes.
///
/// Header validation runs before any payload allocation so malformed or
/// oversized frames cannot trigger unbounded memory allocation. Because the
/// inner representation is private, every constructible `RequestHeader`
/// upholds `payload_len() <= MAX_PATH_BYTES`.
///
/// ```compile_fail
/// use will::protocol::RequestHeader;
/// let _ = RequestHeader::Open { len: u16::MAX };
/// ```
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RequestHeader {
    kind: RequestHeaderKind,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RequestHeaderKind {
    /// `Open` request expecting an exact UTF-8 path payload of `1..=MAX_PATH_BYTES`.
    Open { len: NonZeroU16 },
    /// `Status` request (zero payload bytes).
    Status,
    /// `Stop` request (zero payload bytes).
    Stop,
}

impl RequestHeader {
    /// Parses and validates a 7-byte request header.
    ///
    /// # Errors
    ///
    /// Returns [`FrameError`] on bad magic, unknown tag, or invalid length.
    pub const fn decode(bytes: [u8; REQUEST_HEADER_LEN]) -> Result<Self, FrameError> {
        if bytes[0] != FRAME_MAGIC[0]
            || bytes[1] != FRAME_MAGIC[1]
            || bytes[2] != FRAME_MAGIC[2]
            || bytes[3] != FRAME_MAGIC[3]
        {
            return Err(FrameError::BadMagic);
        }
        let tag = bytes[4];
        let len = u16::from_be_bytes([bytes[5], bytes[6]]);
        match (tag, len) {
            (TAG_OPEN, 1..=4096) => {
                let Some(len) = NonZeroU16::new(len) else {
                    return Err(FrameError::InvalidLength { tag, len });
                };
                Ok(Self {
                    kind: RequestHeaderKind::Open { len },
                })
            }
            (TAG_STATUS, 0) => Ok(Self {
                kind: RequestHeaderKind::Status,
            }),
            (TAG_STOP, 0) => Ok(Self {
                kind: RequestHeaderKind::Stop,
            }),
            (TAG_OPEN | TAG_STATUS | TAG_STOP, _) => Err(FrameError::InvalidLength { tag, len }),
            _ => Err(FrameError::UnknownTag(tag)),
        }
    }

    /// Returns the exact payload byte length expected to follow this header
    /// (guaranteed `<= MAX_PATH_BYTES`).
    #[must_use]
    pub const fn payload_len(self) -> usize {
        match self.kind {
            RequestHeaderKind::Open { len } => len.get() as usize,
            RequestHeaderKind::Status | RequestHeaderKind::Stop => 0,
        }
    }

    /// Completes decoding using an owned payload buffer of length [`Self::payload_len`].
    ///
    /// # Errors
    ///
    /// Returns [`FrameError`] if the payload length mismatches, is invalid UTF-8,
    /// or fails [`OpenPath`] validation.
    pub fn finish_owned(self, payload: Vec<u8>) -> Result<Request, FrameError> {
        let expected = self.payload_len();
        if payload.len() != expected {
            return Err(FrameError::PayloadLengthMismatch {
                expected,
                actual: payload.len(),
            });
        }
        match self.kind {
            RequestHeaderKind::Open { .. } => {
                let text = String::from_utf8(payload).map_err(|_| FrameError::InvalidUtf8)?;
                OpenPath::new(text)
                    .map(Request::Open)
                    .map_err(FrameError::InvalidPath)
            }
            RequestHeaderKind::Status => Ok(Request::Status),
            RequestHeaderKind::Stop => Ok(Request::Stop),
        }
    }

    /// Completes decoding from a borrowed payload slice of length [`Self::payload_len`].
    ///
    /// Validates length, UTF-8, and path invariants before allocating.
    ///
    /// # Errors
    ///
    /// Returns [`FrameError`] if the payload length mismatches, is invalid UTF-8,
    /// or fails [`OpenPath`] validation.
    pub fn finish(self, payload: &[u8]) -> Result<Request, FrameError> {
        let expected = self.payload_len();
        if payload.len() != expected {
            return Err(FrameError::PayloadLengthMismatch {
                expected,
                actual: payload.len(),
            });
        }
        match self.kind {
            RequestHeaderKind::Open { .. } => {
                let text = core::str::from_utf8(payload).map_err(|_| FrameError::InvalidUtf8)?;
                if text.len() > MAX_PATH_BYTES {
                    return Err(FrameError::InvalidPath(PathError::TooLong));
                }
                if text.as_bytes().contains(&0) {
                    return Err(FrameError::InvalidPath(PathError::Nul));
                }
                if !text.starts_with('/') {
                    return Err(FrameError::InvalidPath(PathError::Relative));
                }
                Ok(Request::Open(OpenPath(String::from(text))))
            }
            RequestHeaderKind::Status => Ok(Request::Status),
            RequestHeaderKind::Stop => Ok(Request::Stop),
        }
    }
}

/// Encodes the 7-byte wire header for `request`.
#[must_use]
pub fn encode_request_header(request: &Request) -> [u8; REQUEST_HEADER_LEN] {
    let (tag, len) = match request {
        Request::Open(path) => {
            // `OpenPath` guarantees `len <= MAX_PATH_BYTES <= u16::MAX`.
            let len = u16::try_from(path.as_bytes().len()).unwrap_or(u16::MAX);
            (TAG_OPEN, len)
        }
        Request::Status => (TAG_STATUS, 0),
        Request::Stop => (TAG_STOP, 0),
    };
    let [hi, lo] = len.to_be_bytes();
    [
        FRAME_MAGIC[0],
        FRAME_MAGIC[1],
        FRAME_MAGIC[2],
        FRAME_MAGIC[3],
        tag,
        hi,
        lo,
    ]
}

/// Returns the payload bytes that follow [`encode_request_header`] for `request`.
#[must_use]
pub fn request_payload(request: &Request) -> &[u8] {
    match request {
        Request::Open(path) => path.as_bytes(),
        Request::Status | Request::Stop => &[],
    }
}

/// Encodes a complete request frame into `out`, returning the number of bytes written.
///
/// # Errors
///
/// Returns [`FrameError::BufferTooSmall`] if `out` cannot hold header plus payload.
pub fn encode_request_into(request: &Request, out: &mut [u8]) -> Result<usize, FrameError> {
    let header = encode_request_header(request);
    let payload = request_payload(request);
    let required = header.len() + payload.len();
    if out.len() < required {
        return Err(FrameError::BufferTooSmall {
            required,
            available: out.len(),
        });
    }
    out[..header.len()].copy_from_slice(&header);
    out[header.len()..required].copy_from_slice(payload);
    Ok(required)
}

/// Encodes a complete request frame into a newly allocated buffer.
#[must_use]
pub fn encode_request(request: &Request) -> Vec<u8> {
    let header = encode_request_header(request);
    let payload = request_payload(request);
    let mut bytes = Vec::with_capacity(header.len() + payload.len());
    bytes.extend_from_slice(&header);
    bytes.extend_from_slice(payload);
    bytes
}

/// Encodes a complete 5-byte reply frame.
#[must_use]
pub const fn encode_reply(reply: Reply) -> [u8; REPLY_FRAME_LEN] {
    [
        FRAME_MAGIC[0],
        FRAME_MAGIC[1],
        FRAME_MAGIC[2],
        FRAME_MAGIC[3],
        reply as u8,
    ]
}

/// Decodes a complete 5-byte reply frame.
///
/// # Errors
///
/// Returns [`FrameError::BadMagic`] or [`FrameError::UnknownReply`].
pub fn decode_reply(frame: [u8; REPLY_FRAME_LEN]) -> Result<Reply, FrameError> {
    if frame[..4] != FRAME_MAGIC {
        return Err(FrameError::BadMagic);
    }
    Reply::try_from(frame[4])
}

/// Validates a 4-byte ready handshake frame.
///
/// # Errors
///
/// Returns [`FrameError::BadReady`] if the bytes do not equal [`READY_FRAME`].
pub const fn decode_ready(frame: [u8; READY_FRAME_LEN]) -> Result<(), FrameError> {
    if frame[0] == READY_FRAME[0]
        && frame[1] == READY_FRAME[1]
        && frame[2] == READY_FRAME[2]
        && frame[3] == READY_FRAME[3]
    {
        Ok(())
    } else {
        Err(FrameError::BadReady)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::{format, vec};
    use proptest::prelude::*;

    proptest! {
        #[test]
        fn absolute_paths_round_trip_without_normalization(tail in "[^\\x00]{0,256}") {
            let path = OpenPath::new(format!("/{tail}")).unwrap();
            let request = Request::Open(path);
            let encoded = encode_request(&request);
            let header: [u8; REQUEST_HEADER_LEN] = encoded[..REQUEST_HEADER_LEN].try_into().unwrap();
            let parsed_header = RequestHeader::decode(header).unwrap();
            prop_assert_eq!(parsed_header.payload_len(), encoded.len() - REQUEST_HEADER_LEN);
            let decoded = parsed_header.finish(&encoded[REQUEST_HEADER_LEN..]).unwrap();
            prop_assert_eq!(decoded, request);
        }

        #[test]
        fn every_admitted_path_satisfies_wire_invariants(text in any::<String>()) {
            if let Ok(path) = OpenPath::new(text.clone()) {
                prop_assert!(path.as_str().starts_with('/'));
                prop_assert!(path.as_str().len() <= MAX_PATH_BYTES);
                prop_assert!(!path.as_bytes().contains(&0));
                prop_assert_eq!(path.as_str(), text);
            }
        }
    }

    #[test]
    fn path_boundaries_are_exact() {
        assert!(OpenPath::new(format!("/{}", "a".repeat(MAX_PATH_BYTES - 1))).is_ok());
        assert_eq!(
            OpenPath::new(format!("/{}", "a".repeat(MAX_PATH_BYTES))),
            Err(PathError::TooLong)
        );
        assert_eq!(OpenPath::new("relative".into()), Err(PathError::Relative));
        assert_eq!(OpenPath::new(String::new()), Err(PathError::Relative));
        assert_eq!(OpenPath::new("/bad\0name".into()), Err(PathError::Nul));
        assert_eq!(
            OpenPath::new("/ trailing ".into()).unwrap().as_str(),
            "/ trailing "
        );
    }

    #[test]
    fn malformed_headers_are_refused_before_payload_allocation() {
        assert_eq!(
            RequestHeader::decode(*b"BAD1\0\0\x01"),
            Err(FrameError::BadMagic)
        );
        assert_eq!(
            RequestHeader::decode(*b"ADA1\0\0\x01"),
            Err(FrameError::BadMagic)
        );
        assert_eq!(
            RequestHeader::decode(*b"WDM2\0\0\x01"),
            Err(FrameError::BadMagic)
        );
        assert_eq!(
            RequestHeader::decode(*b"WDM1\0\xff\xff"),
            Err(FrameError::InvalidLength {
                tag: TAG_OPEN,
                len: u16::MAX,
            })
        );
        assert_eq!(
            RequestHeader::decode(*b"WDM1\0\0\0"),
            Err(FrameError::InvalidLength {
                tag: TAG_OPEN,
                len: 0,
            })
        );
        assert_eq!(
            RequestHeader::decode(*b"WDM1\x03\0\0"),
            Err(FrameError::UnknownTag(3))
        );
        assert_eq!(
            RequestHeader::decode(*b"WDM1\x01\0\x01"),
            Err(FrameError::InvalidLength {
                tag: TAG_STATUS,
                len: 1,
            })
        );
    }

    #[test]
    fn invalid_payloads_are_rejected_at_finish() {
        let header = RequestHeader::decode(*b"WDM1\0\0\x01").unwrap();
        assert_eq!(header.finish(&[0xff]), Err(FrameError::InvalidUtf8));

        let header = RequestHeader::decode(*b"WDM1\0\0\x02").unwrap();
        assert_eq!(
            header.finish(b"/\0"),
            Err(FrameError::InvalidPath(PathError::Nul))
        );
        assert_eq!(
            header.finish(b"ab"),
            Err(FrameError::InvalidPath(PathError::Relative))
        );

        // Oversized and mismatched borrowed slices are rejected before allocation.
        let oversized = vec![b'/'; usize::from(u16::MAX) + 17];
        assert_eq!(
            header.finish(&oversized),
            Err(FrameError::PayloadLengthMismatch {
                expected: 2,
                actual: oversized.len(),
            })
        );
        let status = RequestHeader::decode(*b"WDM1\x01\0\0").unwrap();
        assert_eq!(
            status.finish(&oversized),
            Err(FrameError::PayloadLengthMismatch {
                expected: 0,
                actual: oversized.len(),
            })
        );
        let stop = RequestHeader::decode(*b"WDM1\x02\0\0").unwrap();
        assert_eq!(
            stop.finish(b"/x"),
            Err(FrameError::PayloadLengthMismatch {
                expected: 0,
                actual: 2,
            })
        );
        assert_eq!(
            stop.finish_owned(vec![b'/', b'x']),
            Err(FrameError::PayloadLengthMismatch {
                expected: 0,
                actual: 2,
            })
        );
        // Boundary length 4096 is accepted; 4097 is refused at header decode.
        assert_eq!(
            RequestHeader::decode(*b"WDM1\0\x10\0")
                .unwrap()
                .payload_len(),
            MAX_PATH_BYTES
        );
        assert_eq!(
            RequestHeader::decode(*b"WDM1\0\x10\x01"),
            Err(FrameError::InvalidLength {
                tag: TAG_OPEN,
                len: 4097,
            })
        );
    }

    #[test]
    fn controls_ready_and_all_replies_round_trip() {
        assert_eq!(decode_ready(READY_FRAME), Ok(()));
        assert_eq!(decode_ready(*b"ADY1"), Err(FrameError::BadReady));

        for request in [Request::Status, Request::Stop] {
            let mut buf = [0u8; REQUEST_HEADER_LEN];
            let written = encode_request_into(&request, &mut buf).unwrap();
            assert_eq!(written, REQUEST_HEADER_LEN);
            let header = RequestHeader::decode(buf).unwrap();
            assert_eq!(header.payload_len(), 0);
            assert_eq!(header.finish(&[]).unwrap(), request);
        }

        for reply in [
            Reply::Opened,
            Reply::Modified,
            Reply::OpenFailed,
            Reply::Unavailable,
            Reply::Running,
            Reply::Idle,
            Reply::Stopped,
            Reply::Busy,
            Reply::OutcomeUnknown,
            Reply::InvalidRequest,
        ] {
            let encoded = encode_reply(reply);
            assert_eq!(decode_reply(encoded), Ok(reply));
        }
        assert_eq!(
            decode_reply(*b"WDM1\xff"),
            Err(FrameError::UnknownReply(0xff))
        );
        assert_eq!(decode_reply(*b"ADA1\0"), Err(FrameError::BadMagic));
    }

    #[test]
    fn encode_request_into_rejects_short_buffers() {
        let request = Request::Open(OpenPath::new("/test".into()).unwrap());
        let mut small = vec![0u8; REQUEST_HEADER_LEN + 4];
        assert_eq!(
            encode_request_into(&request, &mut small),
            Err(FrameError::BufferTooSmall {
                required: REQUEST_HEADER_LEN + 5,
                available: REQUEST_HEADER_LEN + 4,
            })
        );
    }
}
