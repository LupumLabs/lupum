//! Incremental `Content-Length` header/body framing (LSP / HTTP-framed RPC) under strict ceilings.
//!
//! Each frame begins with one or more CRLF-terminated header lines (`name: value\r\n`), ended by a
//! blank `\r\n`, followed by the exact number of body bytes declared by `Content-Length`.
//!
//! [`Decoder`] requires strict `\r\n` header line endings (rejecting bare `\r` and bare `\n`),
//! rejects missing, malformed, or duplicate `Content-Length` headers, bounds header line length,
//! header count, total header bytes, and body length, never pre-allocates for an untrusted
//! `Content-Length`, and borrows whole bodies directly from `input` without copying.

use alloc::vec::Vec;
use core::fmt;
use core::str;

/// Byte and count ceilings enforced by [`Decoder`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Limits {
    /// Maximum bytes in a single header line, `\r\n` excluded.
    pub max_header_line: usize,
    /// Maximum number of header lines per frame.
    pub max_headers: usize,
    /// Maximum total bytes in a frame's header section, including all `\r\n` terminators.
    pub max_header_bytes: usize,
    /// Maximum body size in bytes.
    pub max_body: usize,
}

impl Limits {
    /// Creates limits with `max_body` and conservative defaults for the header block
    /// (1 KiB per header line, 16 headers, 4 KiB total header bytes).
    #[must_use]
    pub const fn new(max_body: usize) -> Self {
        Self {
            max_header_line: 1024,
            max_headers: 16,
            max_header_bytes: 4096,
            max_body,
        }
    }
}

/// Terminal error returned by [`Decoder::next_frame`] or [`Decoder::finish`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// A single header line exceeded [`Limits::max_header_line`].
    HeaderLineTooLong {
        /// The configured ceiling, in bytes.
        max: usize,
    },
    /// A frame contained more than [`Limits::max_headers`] header lines.
    TooManyHeaders {
        /// The configured ceiling, in header count.
        max: usize,
    },
    /// A frame's header section exceeded [`Limits::max_header_bytes`].
    HeadersTooLarge {
        /// The configured ceiling, in bytes.
        max: usize,
    },
    /// A header line had bare `\r`/`\n`, missing `:`, invalid field name, or control bytes.
    InvalidHeader,
    /// The header block ended without a `Content-Length` header.
    MissingContentLength,
    /// More than one `Content-Length` header appeared in the same frame.
    DuplicateContentLength,
    /// A `Content-Length` value was empty or contained non-digit characters.
    InvalidContentLength,
    /// Declared `Content-Length` exceeded [`Limits::max_body`].
    BodyTooLarge {
        /// The configured ceiling, in bytes.
        max: usize,
    },
    /// The stream ended partway through a frame's headers or body.
    Truncated,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::HeaderLineTooLong { max } => {
                write!(f, "header line is longer than {max} bytes")
            }
            Self::TooManyHeaders { max } => write!(f, "frame has more than {max} headers"),
            Self::HeadersTooLarge { max } => {
                write!(f, "frame headers exceed {max} bytes")
            }
            Self::InvalidHeader => write!(f, "malformed header line"),
            Self::MissingContentLength => write!(f, "missing Content-Length header"),
            Self::DuplicateContentLength => write!(f, "duplicate Content-Length header"),
            Self::InvalidContentLength => write!(f, "invalid Content-Length value"),
            Self::BodyTooLarge { max } => write!(f, "frame body is longer than {max} bytes"),
            Self::Truncated => write!(f, "stream ended mid-frame"),
        }
    }
}

impl core::error::Error for Error {}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum State {
    Headers,
    Body { remaining: usize },
    Ended,
}

/// Sans-I/O incremental `Content-Length` header/body frame decoder.
///
/// ```
/// use anna::content_length::{Decoder, Limits};
///
/// let mut dec = Decoder::new(Limits::new(1024));
/// let mut frames = Vec::new();
/// for mut piece in [
///     &b"Content-Length: 5\r\nContent-Type: application/json\r\n\r\nhe"[..],
///     b"llo",
/// ] {
///     while let Some(body) = dec.next_frame(&mut piece)? {
///         frames.push(body.to_vec());
///     }
/// }
/// dec.finish()?;
/// assert_eq!(frames, [b"hello"]);
/// # Ok::<(), anna::content_length::Error>(())
/// ```
#[derive(Clone)]
pub struct Decoder {
    limits: Limits,
    state: State,
    pending_cr: bool,
    header_bytes: usize,
    headers_seen: usize,
    content_length: Option<usize>,
    line_buf: Vec<u8>,
    body_buf: Vec<u8>,
    terminal: Option<Error>,
}

impl fmt::Debug for Decoder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Decoder")
            .field("limits", &self.limits)
            .field("state", &self.state)
            .field("header_bytes", &self.header_bytes)
            .field("headers_seen", &self.headers_seen)
            .field("buffered_body_bytes", &self.body_buf.len())
            .field("terminal", &self.terminal)
            .finish()
    }
}

impl Decoder {
    /// Creates a new `Content-Length` decoder enforcing `limits`.
    #[must_use]
    pub const fn new(limits: Limits) -> Self {
        Self {
            limits,
            state: State::Headers,
            pending_cr: false,
            header_bytes: 0,
            headers_seen: 0,
            content_length: None,
            line_buf: Vec::new(),
            body_buf: Vec::new(),
            terminal: None,
        }
    }

    /// Consumes bytes from the front of `input` until the next frame body completes or `input` is
    /// empty.
    ///
    /// When the entire body is already present in `input` right after its headers, the returned
    /// slice borrows directly from `input` without copying or allocating.
    ///
    /// # Errors
    ///
    /// Returns a sticky [`Error`] on malformed headers, missing/duplicate/invalid
    /// `Content-Length`, or ceiling violations. Completed frames earlier in `input` are returned
    /// before any error later in the same slice.
    pub fn next_frame<'a, 'b: 'a>(
        &'a mut self,
        input: &mut &'b [u8],
    ) -> Result<Option<&'a [u8]>, Error> {
        if let Some(err) = self.terminal {
            return Err(err);
        }
        if self.state == State::Ended {
            self.body_buf.clear();
            self.state = State::Headers;
        }
        loop {
            match self.state {
                State::Headers => {
                    let Some((&byte, rest)) = input.split_first() else {
                        return Ok(None);
                    };
                    *input = rest;
                    match self.step_header_byte(byte) {
                        Ok(Some(0)) => return Ok(Some(&[])),
                        Ok(Some(len)) => {
                            self.state = State::Body { remaining: len };
                        }
                        Ok(None) => {}
                        Err(err) => {
                            self.fail(err);
                            return Err(err);
                        }
                    }
                }
                State::Body { remaining } => {
                    if input.is_empty() {
                        return Ok(None);
                    }
                    if self.body_buf.is_empty() && input.len() >= remaining {
                        let (frame, rest) = input.split_at(remaining);
                        *input = rest;
                        self.state = State::Headers;
                        return Ok(Some(frame));
                    }
                    let take = input.len().min(remaining);
                    let (chunk, rest) = input.split_at(take);
                    self.body_buf.extend_from_slice(chunk);
                    *input = rest;
                    let left = remaining - take;
                    if left == 0 {
                        self.state = State::Ended;
                        return Ok(Some(&self.body_buf));
                    }
                    self.state = State::Body { remaining: left };
                    return Ok(None);
                }
                State::Ended => {
                    self.body_buf.clear();
                    self.state = State::Headers;
                }
            }
        }
    }

    /// Verifies that the stream ended cleanly on a frame boundary with no partial headers or
    /// truncated body.
    ///
    /// # Errors
    ///
    /// Returns the sticky [`Error`] if decoding already failed, or [`Error::Truncated`] if a
    /// partial header block or incomplete body remains.
    pub fn finish(&mut self) -> Result<(), Error> {
        if let Some(err) = self.terminal {
            return Err(err);
        }
        let clean = match self.state {
            State::Ended => true,
            State::Headers => {
                self.header_bytes == 0
                    && self.headers_seen == 0
                    && self.content_length.is_none()
                    && self.line_buf.is_empty()
                    && !self.pending_cr
            }
            State::Body { .. } => false,
        };
        if !clean {
            self.fail(Error::Truncated);
            return Err(Error::Truncated);
        }
        Ok(())
    }

    fn fail(&mut self, err: Error) {
        self.terminal = Some(err);
        self.line_buf = Vec::new();
        self.body_buf = Vec::new();
        self.content_length = None;
        self.header_bytes = 0;
        self.headers_seen = 0;
        self.pending_cr = false;
    }

    fn step_header_byte(&mut self, byte: u8) -> Result<Option<usize>, Error> {
        if self.header_bytes >= self.limits.max_header_bytes {
            return Err(Error::HeadersTooLarge {
                max: self.limits.max_header_bytes,
            });
        }
        self.header_bytes += 1;

        if self.pending_cr {
            self.pending_cr = false;
            if byte != b'\n' {
                return Err(Error::InvalidHeader);
            }
            return self.process_header_line();
        }

        match byte {
            b'\r' => {
                self.pending_cr = true;
                Ok(None)
            }
            b'\n' => Err(Error::InvalidHeader),
            other => {
                if self.line_buf.len() >= self.limits.max_header_line {
                    return Err(Error::HeaderLineTooLong {
                        max: self.limits.max_header_line,
                    });
                }
                self.line_buf.push(other);
                Ok(None)
            }
        }
    }

    fn process_header_line(&mut self) -> Result<Option<usize>, Error> {
        if self.line_buf.is_empty() {
            let len = self
                .content_length
                .take()
                .ok_or(Error::MissingContentLength)?;
            self.header_bytes = 0;
            self.headers_seen = 0;
            return Ok(Some(len));
        }
        if self.headers_seen >= self.limits.max_headers {
            return Err(Error::TooManyHeaders {
                max: self.limits.max_headers,
            });
        }
        self.headers_seen += 1;

        let Some(colon) = self.line_buf.iter().position(|&b| b == b':') else {
            return Err(Error::InvalidHeader);
        };
        let name = &self.line_buf[..colon];
        let value = &self.line_buf[colon + 1..];
        if name.is_empty()
            || !name.iter().copied().all(is_token_byte)
            || !value.iter().copied().all(is_field_value_byte)
        {
            return Err(Error::InvalidHeader);
        }

        if name.eq_ignore_ascii_case(b"content-length") {
            if self.content_length.is_some() {
                return Err(Error::DuplicateContentLength);
            }
            let trimmed = trim_ows(value);
            if trimmed.is_empty() || !trimmed.iter().all(u8::is_ascii_digit) {
                return Err(Error::InvalidContentLength);
            }
            let len = match str::from_utf8(trimmed)
                .ok()
                .and_then(|s| s.parse::<usize>().ok())
            {
                Some(len) if len <= self.limits.max_body => len,
                _ => {
                    return Err(Error::BodyTooLarge {
                        max: self.limits.max_body,
                    });
                }
            };
            self.content_length = Some(len);
        }

        self.line_buf.clear();
        Ok(None)
    }
}

/// RFC 9110 `tchar`: valid bytes in an HTTP/LSP header field name.
const fn is_token_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric()
        || matches!(
            b,
            b'!' | b'#'
                | b'$'
                | b'%'
                | b'&'
                | b'\''
                | b'*'
                | b'+'
                | b'-'
                | b'.'
                | b'^'
                | b'_'
                | b'`'
                | b'|'
                | b'~'
        )
}

/// Printable ASCII plus SP and HTAB (rejects NUL, control bytes, and non-ASCII bytes).
const fn is_field_value_byte(b: u8) -> bool {
    b == b'\t' || (b >= 0x20 && b <= 0x7e)
}

fn trim_ows(mut bytes: &[u8]) -> &[u8] {
    while let Some((&first, rest)) = bytes.split_first() {
        if first == b' ' || first == b'\t' {
            bytes = rest;
        } else {
            break;
        }
    }
    while let Some((&last, rest)) = bytes.split_last() {
        if last == b' ' || last == b'\t' {
            bytes = rest;
        } else {
            break;
        }
    }
    bytes
}

#[cfg(test)]
mod tests {
    use std::format;

    use super::*;
    use proptest::prelude::*;

    type Outcome = (Vec<Vec<u8>>, Option<Error>);

    fn decode<'a>(limits: Limits, pieces: impl IntoIterator<Item = &'a [u8]>) -> Outcome {
        let mut dec = Decoder::new(limits);
        let mut frames = Vec::new();
        for mut piece in pieces {
            loop {
                match dec.next_frame(&mut piece) {
                    Ok(Some(body)) => frames.push(body.to_vec()),
                    Ok(None) => break,
                    Err(err) => return (frames, Some(err)),
                }
            }
        }
        match dec.finish() {
            Ok(()) => (frames, None),
            Err(err) => (frames, Some(err)),
        }
    }

    #[test]
    fn whole_bodies_borrow_from_input_without_copying_and_empty_bodies_work() {
        let wire = b"Content-Length: 5\r\n\r\nhelloContent-Length: 0\r\n\r\ncontent-length: 3\r\nX-Note: ok\r\n\r\nxyz";
        let mut piece = &wire[..];
        let mut dec = Decoder::new(Limits::new(64));

        let first = dec.next_frame(&mut piece).unwrap().unwrap();
        assert_eq!(first, b"hello");
        assert!(core::ptr::eq(first.as_ptr(), wire[21..].as_ptr()));
        assert_eq!(dec.body_buf.capacity(), 0);

        let empty = dec.next_frame(&mut piece).unwrap().unwrap();
        assert_eq!(empty, b"");
        assert_eq!(dec.body_buf.capacity(), 0);

        let third = dec.next_frame(&mut piece).unwrap().unwrap();
        assert_eq!(third, b"xyz");
        assert!(core::ptr::eq(
            third.as_ptr(),
            wire[wire.len() - 3..].as_ptr()
        ));
        assert_eq!(dec.body_buf.capacity(), 0);

        assert_eq!(dec.next_frame(&mut piece), Ok(None));
        assert_eq!(dec.finish(), Ok(()));
    }

    #[test]
    fn header_validation_and_ceilings_fail_closed_without_preallocation() {
        let limits = Limits {
            max_header_line: 40,
            max_headers: 2,
            max_header_bytes: 52,
            max_body: 8,
        };
        for (raw, expected) in [
            (&b"\r\n"[..], Error::MissingContentLength),
            (&b"X-Other: 1\r\n\r\n"[..], Error::MissingContentLength),
            (
                &b"Content-Length: 1\r\ncontent-length: 1\r\n\r\n!"[..],
                Error::DuplicateContentLength,
            ),
            (
                &b"Content-Length: +1\r\n\r\n!"[..],
                Error::InvalidContentLength,
            ),
            (
                &b"Content-Length: -1\r\n\r\n"[..],
                Error::InvalidContentLength,
            ),
            (
                &b"Content-Length: \r\n\r\n"[..],
                Error::InvalidContentLength,
            ),
            (
                &b"Content-Length: 1, 1\r\n\r\n!"[..],
                Error::InvalidContentLength,
            ),
            (&b"Content-Length: 5\n\nhello"[..], Error::InvalidHeader),
            (&b"Content-Length: 5\rX\r\n\r\n"[..], Error::InvalidHeader),
            (&b"NoColon\r\n\r\n"[..], Error::InvalidHeader),
            (&b": empty-name\r\n\r\n"[..], Error::InvalidHeader),
            (&b"Bad Name: 1\r\n\r\n"[..], Error::InvalidHeader),
            (&b"X-Nul: a\0b\r\n\r\n"[..], Error::InvalidHeader),
            (
                &b"Content-Length: 9\r\n\r\n123456789"[..],
                Error::BodyTooLarge { max: 8 },
            ),
            (
                &b"Content-Length: 999999999999999999999\r\n\r\n"[..],
                Error::BodyTooLarge { max: 8 },
            ),
            (
                &b"X-Long: 012345678901234567890123456789012\r\n\r\n"[..],
                Error::HeaderLineTooLong { max: 40 },
            ),
            (
                &b"A: 1\r\nB: 2\r\nContent-Length: 0\r\n\r\n"[..],
                Error::TooManyHeaders { max: 2 },
            ),
            (
                &b"A: 0123456789012345678901234567\r\nContent-Length: 0\r\n\r\n"[..],
                Error::HeadersTooLarge { max: 52 },
            ),
        ] {
            assert_eq!(
                decode(limits, [raw]),
                (Vec::new(), Some(expected)),
                "{:?}",
                raw.escape_ascii()
            );
        }

        // A large declared Content-Length within `max_body` does NOT preallocate before bytes arrive.
        let mut dec = Decoder::new(Limits::new(16 * 1024 * 1024));
        let mut partial = &b"Content-Length: 10000000\r\n\r\nab"[..];
        assert_eq!(dec.next_frame(&mut partial), Ok(None));
        assert!(dec.body_buf.capacity() < 1024);
        assert_eq!(dec.finish(), Err(Error::Truncated));
        // Sticky error after truncation.
        assert_eq!(
            dec.next_frame(&mut &b"Content-Length: 0\r\n\r\n"[..]),
            Err(Error::Truncated)
        );
    }

    #[test]
    fn completed_prefix_emits_before_mid_chunk_error_and_finish_checks_boundaries() {
        let mut dec = Decoder::new(Limits::new(8));
        let mut chunk = &b"Content-Length: 2\r\n\r\nokContent-Length: 9\r\n\r\n"[..];
        assert_eq!(dec.next_frame(&mut chunk), Ok(Some(&b"ok"[..])));
        assert_eq!(
            dec.next_frame(&mut chunk),
            Err(Error::BodyTooLarge { max: 8 })
        );
        assert_eq!(dec.finish(), Err(Error::BodyTooLarge { max: 8 }));

        // Truncated header or truncated body fails `finish()`.
        for cut in [
            &b"Content-Length: 2"[..],
            &b"Content-Length: 2\r"[..],
            &b"Content-Length: 2\r\n"[..],
            &b"Content-Length: 2\r\n\r"[..],
            &b"Content-Length: 2\r\n\r\na"[..],
        ] {
            assert_eq!(
                decode(Limits::new(8), [cut]),
                (Vec::new(), Some(Error::Truncated))
            );
        }
        // Buffered split frame followed by immediate `finish()` is clean.
        let mut split_dec = Decoder::new(Limits::new(8));
        assert_eq!(
            split_dec.next_frame(&mut &b"Content-Length: 4\r\n\r\nab"[..]),
            Ok(None)
        );
        assert_eq!(
            split_dec.next_frame(&mut &b"cd"[..]),
            Ok(Some(&b"abcd"[..]))
        );
        assert_eq!(split_dec.finish(), Ok(()));
    }

    proptest! {
        #[test]
        fn pieces_never_change_frames_or_errors(
            bytes in proptest::collection::vec(
                prop_oneof![
                    Just(b'\r'),
                    Just(b'\n'),
                    Just(b':'),
                    Just(b' '),
                    Just(b'0'),
                    Just(b'3'),
                    any::<u8>(),
                ],
                0..96,
            ),
            max_body in 0usize..16,
            size in 1usize..13,
        ) {
            let limits = Limits {
                max_header_line: 32,
                max_headers: 4,
                max_header_bytes: 64,
                max_body,
            };
            let whole = decode(limits, [&bytes[..]]);
            let chunked = decode(limits, bytes.chunks(size));
            prop_assert_eq!(&whole, &chunked);
            for frame in &whole.0 {
                prop_assert!(frame.len() <= max_body);
            }
        }

        #[test]
        fn valid_framed_streams_roundtrip_under_arbitrary_splits_and_detect_any_truncation(
            bodies in proptest::collection::vec(proptest::collection::vec(any::<u8>(), 0..32), 1..6),
            with_content_type in any::<bool>(),
            chunk_size in 1usize..19,
        ) {
            let mut raw = Vec::new();
            for body in &bodies {
                if with_content_type {
                    raw.extend_from_slice(b"Content-Type: application/vscode-jsonrpc; charset=utf-8\r\n");
                }
                raw.extend_from_slice(format!("Content-Length: {}\r\n\r\n", body.len()).as_bytes());
                raw.extend_from_slice(body);
            }
            let limits = Limits::new(64);
            prop_assert_eq!(decode(limits, [&raw[..]]), (bodies.clone(), None));
            prop_assert_eq!(decode(limits, raw.chunks(chunk_size)), (bodies, None));
            // Cutting off the last byte of any non-empty stream must report Truncated.
            let cut = &raw[..raw.len() - 1];
            prop_assert_eq!(decode(limits, [cut]).1, Some(Error::Truncated));
        }
    }
}
