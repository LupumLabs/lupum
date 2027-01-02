//! Length-prefixed binary logs, and what a crash left at their end.
//!
//! Each frame has a fixed-size header containing an unsigned payload length (`u32` or `u64`,
//! little- or big-endian), followed by that many payload bytes and a fixed-size trailer (such as
//! a CRC32 or SHA-256 digest, or zero bytes).
//!
//! [`Reader`] yields verified complete frames in order (borrowing directly from `input` when a
//! whole frame is present), enforces a strict payload ceiling without pre-allocating for untrusted
//! lengths, and distinguishes a clean end, a torn partial tail, and corruption (both trailing and
//! interior).
//!
//! Repair requires a log whose byte length fits in `u64` and the [storage
//! and durability conditions](crate::log).

use alloc::vec::Vec;
use core::fmt;

use crate::binshape::BinShape;
use crate::buffer::append_prefix;
use crate::position::Position;

mod bridge;
mod control;
mod geometry;

use control::{Action, State};
use geometry::FrameStep;

pub use control::{End, FinishError, FrameTooLong};
pub use geometry::{Endian, Layout, LengthWidth};

/// A complete, caller-verified frame read from a binary log.
#[derive(Clone, Copy, Eq, PartialEq)]
pub struct Frame<'a> {
    /// 1-based frame sequence number.
    pub number: u64,
    /// Byte offset of the first byte of this frame in the log.
    pub start: u64,
    bytes: &'a [u8],
    header_bytes: usize,
    trailer_bytes: usize,
}

impl fmt::Debug for Frame<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Frame")
            .field("number", &self.number)
            .field("start", &self.start)
            .field("len", &self.bytes.len())
            .field("header_bytes", &self.header_bytes)
            .field("trailer_bytes", &self.trailer_bytes)
            .finish()
    }
}

fn frame_at<'a>(layout: &Layout, position: Position, bytes: &'a [u8]) -> Frame<'a> {
    Frame {
        number: position.number(),
        start: position.start,
        bytes,
        header_bytes: layout.header_bytes(),
        trailer_bytes: layout.trailer_bytes(),
    }
}

impl<'a> Frame<'a> {
    /// Full frame bytes (`header || payload || trailer`).
    #[must_use]
    pub const fn bytes(&self) -> &'a [u8] {
        self.bytes
    }

    /// Fixed-size header bytes of this frame.
    #[must_use]
    pub fn header(&self) -> &'a [u8] {
        &self.bytes[..self.header_bytes]
    }

    /// Variable-length payload bytes of this frame.
    #[must_use]
    pub fn payload(&self) -> &'a [u8] {
        &self.bytes[self.header_bytes..self.bytes.len() - self.trailer_bytes]
    }

    /// Fixed-size trailer bytes (such as a digest or checksum) of this frame.
    #[must_use]
    pub fn trailer(&self) -> &'a [u8] {
        &self.bytes[self.bytes.len() - self.trailer_bytes..]
    }

    /// Header and payload bytes without the trailer, typically the bytes covered by the trailer's
    /// checksum or digest.
    #[must_use]
    pub fn header_and_payload(&self) -> &'a [u8] {
        &self.bytes[..self.bytes.len() - self.trailer_bytes]
    }
}

impl fmt::Display for FrameTooLong {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "frame {} at byte {} declares {} payload bytes (max {})",
            self.number, self.start, self.declared, self.max
        )
    }
}

impl core::error::Error for FrameTooLong {}

impl<E> fmt::Debug for FinishError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooLong(error) => f.debug_tuple("TooLong").field(error).finish(),
            Self::Tail(_) => f.write_str("Tail(..)"),
        }
    }
}

impl<E> fmt::Display for FinishError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooLong(error) => fmt::Display::fmt(error, f),
            Self::Tail(_) => f.write_str("binary log tail check failed"),
        }
    }
}

impl<E: core::error::Error + 'static> core::error::Error for FinishError<E> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::TooLong(error) => Some(error),
            Self::Tail(error) => Some(error),
        }
    }
}

/// Sans-I/O incremental reader for length-prefixed binary logs.
///
/// Positions saturate at [`u64::MAX`]. Recovery requires a log whose byte length fits in `u64`.
///
/// ```
/// use anna::binlog::{End, Frame, Layout, Reader};
///
/// // 4-byte little-endian length, payload, and 1-byte XOR checksum trailer.
/// fn xor_sum(bytes: &[u8]) -> u8 {
///     bytes.iter().fold(0u8, |acc, &b| acc ^ b)
/// }
/// fn verify(frame: Frame<'_>) -> bool {
///     frame.trailer() == [xor_sum(frame.header_and_payload())]
/// }
///
/// let mut log = Vec::new();
/// for payload in [&b"first"[..], b"second"] {
///     let start = log.len();
///     log.extend_from_slice(&(payload.len() as u32).to_le_bytes());
///     log.extend_from_slice(payload);
///     log.push(xor_sum(&log[start..]));
/// }
/// // Simulate a crash halfway through the second frame.
/// log.truncate(log.len() - 3);
///
/// let mut reader = Reader::new(Layout::u32_le(1024, 1));
/// let mut input = &log[..];
/// let mut kept = Vec::new();
/// while let Some(frame) = reader.next_frame(&mut input, verify)? {
///     kept.push(frame.payload().to_vec());
/// }
/// assert_eq!(kept, [b"first"]);
/// assert_eq!(reader.finish(|_| true)?, End::Torn { keep: 10 });
/// # Ok::<(), anna::binlog::FrameTooLong>(())
/// ```
#[derive(Clone)]
pub struct Reader {
    layout: Layout,
    state: State,
    buf: Vec<u8>,
    position: Position,
}

impl fmt::Debug for Reader {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Reader")
            .field("layout", &self.layout)
            .field("state", &self.state)
            .field("buffered_bytes", &self.buf.len())
            .field("ended", &self.position.ended)
            .field("start", &self.position.start)
            .finish()
    }
}

impl Reader {
    /// Creates a new binary log reader for `layout`.
    #[must_use]
    pub const fn new(layout: Layout) -> Self {
        Self {
            layout,
            state: State::NeedHeader,
            buf: Vec::new(),
            position: Position::first(),
        }
    }

    /// Consumes bytes from `input` until the next complete frame passes `verify` or `input` is
    /// exhausted.
    ///
    /// When a complete frame is already present in `input` with no buffered prefix, the returned
    /// [`Frame`] borrows directly from `input` without copying or allocating.
    ///
    /// If `verify` returns `false`, reading stops cleanly (`Ok(None)`) and [`Reader::finish`]
    /// reports [`End::Corrupt`] (setting `interior: true` if any byte follows the bad frame in
    /// this or any later chunk).
    ///
    /// # Errors
    ///
    /// Returns sticky [`FrameTooLong`] if a frame header declares a payload exceeding
    /// [`Layout::max_payload`].
    pub fn next_frame<'a, 'b: 'a>(
        &'a mut self,
        input: &mut &'b [u8],
        mut verify: impl FnMut(Frame<'_>) -> bool,
    ) -> Result<Option<Frame<'a>>, FrameTooLong> {
        let step = match self.state.resume(input.len()) {
            Action::Fail { declared } => {
                return Err(FrameTooLong::new(
                    self.position,
                    declared,
                    self.layout.max_payload(),
                ));
            }
            Action::Discard => {
                control::discard(input);
                return Ok(None);
            }
            Action::Header { clear } => {
                if clear {
                    self.buf.clear();
                }
                if input.is_empty() {
                    return Ok(None);
                }
                if !self.buf.is_empty() && !self.fill(input, self.layout.header_bytes()) {
                    return Ok(None);
                }
                self.layout.header_step(&self.buf, input)
            }
            Action::Payload { frame_len } => FrameStep::BufferFrame { frame_len },
        };
        let borrowed = match step {
            FrameStep::BufferHeader => {
                self.fill(input, self.layout.header_bytes());
                return Ok(None);
            }
            FrameStep::TooLong { declared } => {
                self.buf = Vec::new();
                self.state = State::TooLong { declared };
                return Err(FrameTooLong::new(
                    self.position,
                    declared,
                    self.layout.max_payload(),
                ));
            }
            FrameStep::Borrow { frame, rest } => Some((frame, rest)),
            FrameStep::BufferFrame { frame_len } => {
                let ready = self.fill(input, frame_len);
                self.state = State::NeedPayload { frame_len };
                if !ready {
                    return Ok(None);
                }
                None
            }
        };

        let position = self.position;
        let (bytes, rest) = borrowed.unwrap_or((&self.buf, *input));
        (self.state, self.position) =
            State::verify_frame(position, bytes, rest, input, |at, frame| {
                verify(frame_at(&self.layout, at, frame))
            });
        if self.state != State::Ended {
            self.buf = Vec::new();
            return Ok(None);
        }
        let bytes = borrowed.map_or(&self.buf[..], |(bytes, _)| bytes);
        Ok(Some(frame_at(&self.layout, position, bytes)))
    }

    /// Append to the current boundary, leaving every following byte for the next step.
    fn fill(&mut self, input: &mut &[u8], target: usize) -> bool {
        let (take, ready) = geometry::transfer(target, self.buf.len(), input.len());
        append_prefix(&mut self.buf, input, take, target);
        ready
    }

    /// Classifies the end of the binary log once all bytes have been read.
    ///
    /// If incomplete trailing bytes remain, `Reader` first checks that any length-field bytes
    /// already present can still encode a payload length at most [`Layout::max_payload`], then
    /// passes the entire buffered trailing prefix (header and any available payload/trailer bytes)
    /// to `valid_tail_prefix`. Partial payloads and trailers are validated only to the extent
    /// checked by `valid_tail_prefix`.
    ///
    /// # Errors
    ///
    /// Returns [`FrameTooLong`] if reading already failed with an oversized frame header.
    pub fn finish(
        &self,
        valid_tail_prefix: impl FnOnce(&[u8]) -> bool,
    ) -> Result<End, FrameTooLong> {
        self.state
            .at_eof(self.position, &self.layout, &self.buf, valid_tail_prefix)
    }

    /// Like [`Self::finish`], with a fallible check of the entire buffered prefix.
    ///
    /// Only a pending frame whose length can still fit reaches `check_tail`.
    /// `Ok(true)` gives [`End::Torn`] and `Ok(false)` gives [`End::Corrupt`].
    /// The reader is unchanged, so the caller can retry or supply more bytes.
    ///
    /// # Errors
    ///
    /// Returns [`FinishError::TooLong`] for a previously rejected oversized header
    /// or [`FinishError::Tail`] with the caller's error. `Debug` and `Display`
    /// omit that error. Logging the [error chain](core::error::Error::source)
    /// can still expose private log bytes carried by the caller's error.
    pub fn try_finish<E>(
        &self,
        check_tail: impl FnOnce(&[u8]) -> Result<bool, E>,
    ) -> Result<End, FinishError<E>> {
        self.state
            .try_at_eof(self.position, &self.layout, &self.buf, check_tail)
    }

    /// Like [`Self::finish`], checking incomplete tails against a full frame shape.
    ///
    /// Use [`BinShape::frame`] or [`BinShape::complemented`], optionally surrounded
    /// by fixed-size fields in a [`BinShape::record`]. The length's position, width,
    /// byte order and payload boundaries must agree with the reader. A mismatch
    /// makes an incomplete tail [`End::Corrupt`]. The same completion must fit both
    /// the shape and the reader's ceiling.
    ///
    /// As with [`Self::finish`], complete frames are checked only by the verifier
    /// passed to [`Self::next_frame`].
    ///
    /// # Errors
    ///
    /// Returns [`FrameTooLong`] if reading already failed with an oversized header.
    pub fn finish_shape(&self, shape: &BinShape) -> Result<End, FrameTooLong> {
        self.finish(|tail| {
            bridge::accepts(
                self.layout,
                |offset| shape.framing(offset),
                |max| shape.within(tail, max),
            )
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::binshape::Word;
    use crate::buffer::append_bounded;
    use proptest::prelude::*;

    const MAGIC: &[u8; 4] = b"WAL1";
    const CUSTOM_LAYOUT: Layout = Layout::custom(8, 4, LengthWidth::U32, Endian::Big, 2, 128);

    fn checksum16(bytes: &[u8]) -> [u8; 2] {
        let mut a: u8 = 0x5a;
        let mut b: u8 = 0xa5;
        for &byte in bytes {
            a = a.wrapping_add(byte);
            b = b.wrapping_add(a);
        }
        [a, b]
    }

    fn encode_custom(payload: &[u8]) -> Vec<u8> {
        let mut frame = Vec::with_capacity(8 + payload.len() + 2);
        frame.extend_from_slice(MAGIC);
        frame.extend_from_slice(&(payload.len() as u32).to_be_bytes());
        frame.extend_from_slice(payload);
        frame.extend_from_slice(&checksum16(&frame));
        frame
    }

    fn verify_custom(frame: Frame<'_>) -> bool {
        frame.header().starts_with(MAGIC)
            && frame.trailer() == checksum16(frame.header_and_payload())
    }

    fn valid_custom_tail_prefix(tail: &[u8]) -> bool {
        let check = tail.len().min(MAGIC.len());
        if tail[..check] != MAGIC[..check] {
            return false;
        }
        // Once the payload is complete and the first checksum byte has arrived, verify it too.
        if tail.len() > CUSTOM_LAYOUT.header_bytes() {
            let payload_len =
                CUSTOM_LAYOUT.read_length(&tail[..CUSTOM_LAYOUT.header_bytes()]) as usize;
            let body_end = CUSTOM_LAYOUT.header_bytes() + payload_len;
            if tail.len() > body_end {
                let expected = checksum16(&tail[..body_end]);
                let trailer_have = (tail.len() - body_end).min(expected.len());
                if tail[body_end..body_end + trailer_have] != expected[..trailer_have] {
                    return false;
                }
            }
        }
        true
    }

    type Outcome = (Vec<Vec<u8>>, Result<End, FrameTooLong>);

    fn read_all<'a>(
        layout: Layout,
        pieces: impl IntoIterator<Item = &'a [u8]>,
        mut verify: impl FnMut(Frame<'_>) -> bool,
        valid_prefix: impl FnOnce(&[u8]) -> bool,
    ) -> Outcome {
        let mut reader = Reader::new(layout);
        let mut payloads = Vec::new();
        for mut piece in pieces {
            loop {
                match reader.next_frame(&mut piece, &mut verify) {
                    Ok(Some(frame)) => payloads.push(frame.payload().to_vec()),
                    Ok(None) => {
                        assert!(piece.is_empty());
                        break;
                    }
                    Err(err) => return (payloads, Err(err)),
                }
            }
        }
        (payloads, reader.finish(valid_prefix))
    }

    #[test]
    fn rejected_frames_never_reach_tail_validation_or_advance_on_empty_chunks() {
        let bad = encode_custom(b"x");
        for split in 0..=bad.len() {
            let mut reader = Reader::new(CUSTOM_LAYOUT);
            let mut calls = 0;
            for mut piece in [&bad[..split], &bad[split..], &[], &[]] {
                assert_eq!(
                    reader.next_frame(&mut piece, |_| {
                        calls += 1;
                        false
                    }),
                    Ok(None)
                );
                assert!(piece.is_empty());
            }
            assert_eq!(calls, 1);
            let corrupt = |interior| {
                Ok(End::Corrupt {
                    number: 1,
                    start: 0,
                    interior,
                })
            };
            assert_eq!(reader.finish(|_| unreachable!()), corrupt(false));
            for mut piece in [&b"!"[..], &[], &bad] {
                assert_eq!(reader.next_frame(&mut piece, |_| unreachable!()), Ok(None));
                assert!(piece.is_empty());
                assert_eq!(reader.finish(|_| unreachable!()), corrupt(true));
            }
        }
    }

    #[test]
    fn every_split_checks_the_accepted_and_rejected_frames_in_order() {
        let first = encode_custom(b"first");
        let bad = encode_custom(b"rejected");
        let extra = encode_custom(b"unexamined");
        for suffix in [&[][..], &extra] {
            let wire = [first.as_slice(), &bad, suffix].concat();
            for split in 0..=wire.len() {
                let mut calls = Vec::new();
                let (frames, end) = read_all(
                    CUSTOM_LAYOUT,
                    [&wire[..split], &[], &wire[split..], &[]],
                    |frame| {
                        calls.push((frame.number, frame.start, frame.bytes().to_vec()));
                        frame.number == 1
                    },
                    |_| panic!(),
                );
                let start = first.len() as u64;
                assert_eq!(frames, [b"first".to_vec()]);
                assert_eq!(calls, [(1, 0, first.clone()), (2, start, bad.clone())]);
                assert_eq!(
                    end,
                    Ok(End::Corrupt {
                        number: 2,
                        start,
                        interior: !suffix.is_empty(),
                    }),
                    "split {split}"
                );
            }
        }
    }

    #[test]
    fn one_byte_after_a_rejected_empty_frame_is_interior_at_every_split() {
        let wire = b"\0\0\0\0!";
        for split in 0..=wire.len() {
            let mut calls = 0;
            let (frames, end) = read_all(
                Layout::u32_le(0, 0),
                [&wire[..split], &wire[split..]],
                |frame| {
                    calls += 1;
                    assert_eq!(frame.bytes(), &wire[..4]);
                    false
                },
                |_| unreachable!(),
            );
            assert_eq!(calls, 1);
            assert!(frames.is_empty());
            assert_eq!(
                end,
                Ok(End::Corrupt {
                    number: 1,
                    start: 0,
                    interior: true,
                }),
                "split {split}"
            );
        }
    }

    #[test]
    fn finish_after_a_buffered_frame_skips_the_retained_bytes() {
        let frame = encode_custom(b"buffered");
        for split in 1..frame.len() {
            let mut reader = Reader::new(CUSTOM_LAYOUT);
            let (mut first, mut rest) = frame.split_at(split);
            assert_eq!(reader.next_frame(&mut first, |_| unreachable!()), Ok(None));
            assert!(first.is_empty());
            let delivered = reader
                .next_frame(&mut rest, verify_custom)
                .unwrap()
                .unwrap();
            assert_eq!(delivered.bytes(), frame);
            assert!(rest.is_empty());
            for _ in 0..2 {
                assert_eq!(reader.finish(|_| unreachable!()), Ok(End::Clean));
            }
        }
    }

    #[test]
    fn a_typed_tail_error_preserves_the_pending_frame_for_retry() {
        let first = encode_custom(b"first");
        let next = encode_custom(b"second");
        let keep = first.len() as u64;
        for split in 1..next.len() {
            let mut reader = Reader::new(CUSTOM_LAYOUT);
            let mut input = first.as_slice();
            reader
                .next_frame(&mut input, verify_custom)
                .unwrap()
                .unwrap();
            let (prefix, mut rest) = next.split_at(split);
            input = prefix;
            assert_eq!(reader.next_frame(&mut input, |_| unreachable!()), Ok(None));
            assert!(input.is_empty());

            let failure = std::io::Error::other("private bytes");
            let error = reader
                .try_finish(|tail| {
                    assert_eq!(tail, prefix);
                    Err(failure)
                })
                .unwrap_err();
            assert!(!alloc::format!("{error:?} {error}").contains("private bytes"));
            assert_eq!(
                alloc::format!("{}", core::error::Error::source(&error).unwrap()),
                "private bytes"
            );
            assert!(matches!(error, FinishError::Tail(_)));
            assert_eq!(
                reader.try_finish(|_| Ok::<_, ()>(true)),
                Ok(End::Torn { keep })
            );
            assert_eq!(
                reader.try_finish(|_| Ok::<_, ()>(false)),
                Ok(End::Corrupt {
                    number: 2,
                    start: keep,
                    interior: false
                })
            );

            let frame = reader
                .next_frame(&mut rest, verify_custom)
                .unwrap()
                .unwrap();
            assert_eq!(
                (frame.number, frame.start, frame.bytes()),
                (2, keep, next.as_slice())
            );
            assert_eq!(reader.try_finish::<()>(|_| unreachable!()), Ok(End::Clean));
        }
    }

    #[test]
    fn tail_validation_only_sees_pending_prefixes_with_a_possible_length() {
        let mut reader = Reader::new(Layout::u32_le(2, 0));
        assert_eq!(reader.finish(|_| unreachable!()), Ok(End::Clean));
        assert_eq!(
            reader.next_frame(&mut &[3][..], |_| unreachable!()),
            Ok(None)
        );
        assert_eq!(
            reader.finish(|_| unreachable!()),
            Ok(End::Corrupt {
                number: 1,
                start: 0,
                interior: false
            })
        );
        let mut rest = &[0, 0, 0, 9][..];
        let err = FrameTooLong {
            number: 1,
            start: 0,
            declared: 3,
            max: 2,
        };
        for _ in 0..2 {
            assert_eq!(reader.next_frame(&mut rest, |_| unreachable!()), Err(err));
            assert_eq!(rest, &[9]);
            assert_eq!(reader.finish(|_| unreachable!()), Err(err));
            assert_eq!(
                reader.try_finish::<()>(|_| unreachable!()),
                Err(FinishError::TooLong(err))
            );
        }
    }

    #[test]
    fn frame_positions_saturate_through_success_and_rejection() {
        let mut reader = Reader::new(Layout::u32_le(0, 0));
        reader.position = Position {
            ended: u64::MAX - 1,
            start: u64::MAX - 3,
        };
        let mut input = &[0, 0, 0, 0, 1, 0, 0, 0][..];
        let frame = reader.next_frame(&mut input, |_| true).unwrap().unwrap();
        assert_eq!((frame.number, frame.start), (u64::MAX, u64::MAX - 3));
        let error = FrameTooLong {
            number: u64::MAX,
            start: u64::MAX,
            declared: 1,
            max: 0,
        };
        assert_eq!(reader.next_frame(&mut input, |_| true), Err(error));
        assert_eq!(reader.finish(|_| true), Err(error));
    }

    #[test]
    fn rechecking_a_tail_observes_only_the_pending_frame() {
        let first = encode_custom(b"first");
        let second = encode_custom(b"second");
        for end in 1..second.len() {
            let mut reader = Reader::new(CUSTOM_LAYOUT);
            for mut input in [&first[..], &second[..end]] {
                while reader
                    .next_frame(&mut input, verify_custom)
                    .unwrap()
                    .is_some()
                {}
            }
            assert_eq!(
                reader.finish(|tail| {
                    assert_eq!(tail, &second[..end]);
                    false
                }),
                Ok(End::Corrupt {
                    number: 2,
                    start: first.len() as u64,
                    interior: false
                })
            );
            assert_eq!(
                reader.finish(|tail| tail == &second[..end]),
                Ok(End::Torn {
                    keep: first.len() as u64
                })
            );
            let mut rest = &second[end..];
            let frame = reader
                .next_frame(&mut rest, verify_custom)
                .unwrap()
                .unwrap();
            assert_eq!(frame.number, 2);
            assert_eq!(frame.bytes(), second);
            assert!(rest.is_empty());
        }
    }

    #[test]
    fn only_a_complete_trailer_can_reach_the_verifier() {
        let bytes = encode_custom(b"payload");
        for end in 0..=bytes.len() {
            for split in 0..=end {
                let mut reader = Reader::new(CUSTOM_LAYOUT);
                let mut calls = 0;
                let mut delivered = 0;
                for mut piece in [&bytes[..split], &[], &bytes[split..end]] {
                    while let Some(frame) = reader
                        .next_frame(&mut piece, |frame| {
                            calls += 1;
                            assert_eq!(frame.bytes(), bytes);
                            assert_eq!(frame.trailer(), checksum16(frame.header_and_payload()));
                            true
                        })
                        .unwrap()
                    {
                        delivered += 1;
                        assert_eq!(frame.payload(), b"payload");
                    }
                    assert!(piece.is_empty());
                }
                assert_eq!(calls, usize::from(end == bytes.len()));
                assert_eq!(delivered, calls);
                let expected = if end == 0 || end == bytes.len() {
                    End::Clean
                } else {
                    End::Torn { keep: 0 }
                };
                assert_eq!(reader.finish(valid_custom_tail_prefix), Ok(expected));
            }
        }
    }

    #[test]
    fn finishing_a_split_empty_frame_keeps_the_next_header() {
        let wire = b"\0\0\0\0\x01\0\0\0x";
        for split in 1..4 {
            let mut reader = Reader::new(Layout::u32_le(1, 0));
            let (mut head, mut tail) = wire.split_at(split);
            assert_eq!(reader.next_frame(&mut head, |_| panic!()), Ok(None));
            assert!(head.is_empty());
            let first = reader.next_frame(&mut tail, |_| true).unwrap().unwrap();
            assert_eq!(first.bytes(), &wire[..4]);
            assert_eq!(tail, &wire[4..]);
            let second = reader.next_frame(&mut tail, |_| true).unwrap().unwrap();
            assert_eq!(
                (second.number, second.start, second.payload()),
                (2, 4, &b"x"[..])
            );
            assert_eq!(second.bytes().as_ptr(), wire[4..].as_ptr());
            assert!(tail.is_empty());
            assert_eq!(reader.finish(|_| panic!()), Ok(End::Clean));
        }
    }

    #[test]
    fn whole_frames_borrow_without_copying_and_zero_payload_zero_trailer_works() {
        let wire = [encode_custom(b"alpha"), encode_custom(b"")].concat();
        let mut piece = &wire[..];
        let mut reader = Reader::new(CUSTOM_LAYOUT);

        let f1 = reader
            .next_frame(&mut piece, verify_custom)
            .unwrap()
            .unwrap();
        assert_eq!((f1.number, f1.start, f1.payload()), (1, 0, &b"alpha"[..]));
        assert!(core::ptr::eq(f1.bytes().as_ptr(), wire.as_ptr()));
        assert_eq!(reader.buf.capacity(), 0);

        let f2 = reader
            .next_frame(&mut piece, verify_custom)
            .unwrap()
            .unwrap();
        assert_eq!((f2.number, f2.start, f2.payload()), (2, 15, &b""[..]));
        assert!(core::ptr::eq(f2.bytes().as_ptr(), wire[15..].as_ptr()));
        assert_eq!(reader.buf.capacity(), 0);
        assert_eq!(reader.finish(valid_custom_tail_prefix), Ok(End::Clean));

        // 0-byte payload with 0-byte trailer split across chunks.
        let layout = Layout::u32_le(16, 0);
        assert_eq!(
            read_all(
                layout,
                [&b"\x00\x00"[..], &b"\x00\x00"[..]],
                |_| true,
                |_| true
            ),
            (std::vec![Vec::new()], Ok(End::Clean))
        );

        // Big-endian u64 length split across chunks, plus impossible partial prefix rejection.
        let u64_be = Layout::custom(8, 0, LengthWidth::U64, Endian::Big, 0, 16);
        let mut be_frame = 3u64.to_be_bytes().to_vec();
        be_frame.extend_from_slice(b"xyz");
        assert_eq!(
            read_all(u64_be, be_frame.chunks(3), |_| true, |_| true),
            (std::vec![b"xyz".to_vec()], Ok(End::Clean))
        );
        assert_eq!(
            read_all(
                u64_be,
                [&b"\x00\x00\x00\x00\x00\x01"[..]],
                |_| true,
                |_| true
            ),
            (
                Vec::new(),
                Ok(End::Corrupt {
                    number: 1,
                    start: 0,
                    interior: false,
                })
            )
        );
    }

    #[test]
    fn distinguishes_torn_tail_bad_magic_tail_verify_failure_and_interior_corruption() {
        let f1 = encode_custom(b"one");
        let f2 = encode_custom(b"two");
        let f3 = encode_custom(b"three");
        let f1_len = f1.len() as u64;

        // Bad magic at EOF is Corrupt (not Torn).
        let mut bad_magic = f1.clone();
        bad_magic.extend_from_slice(b"\x00\x00");
        assert_eq!(
            read_all(
                CUSTOM_LAYOUT,
                [&bad_magic[..]],
                verify_custom,
                valid_custom_tail_prefix
            ),
            (
                std::vec![b"one".to_vec()],
                Ok(End::Corrupt {
                    number: 2,
                    start: f1_len,
                    interior: false,
                })
            )
        );

        // Damaged first checksum byte with second byte missing is rejected via full tail prefix.
        let mut damaged_partial_trailer = [f1.clone(), f2.clone()].concat();
        damaged_partial_trailer.pop();
        *damaged_partial_trailer.last_mut().unwrap() ^= 0x01;
        assert_eq!(
            read_all(
                CUSTOM_LAYOUT,
                [&damaged_partial_trailer[..]],
                verify_custom,
                valid_custom_tail_prefix
            ),
            (
                std::vec![b"one".to_vec()],
                Ok(End::Corrupt {
                    number: 2,
                    start: f1_len,
                    interior: false,
                })
            )
        );

        // Corrupt checksum on final frame -> Corrupt { interior: false }.
        let mut bad_tail = [f1.clone(), f2.clone()].concat();
        *bad_tail.last_mut().unwrap() ^= 0xff;
        assert_eq!(
            read_all(
                CUSTOM_LAYOUT,
                [&bad_tail[..]],
                verify_custom,
                valid_custom_tail_prefix
            ),
            (
                std::vec![b"one".to_vec()],
                Ok(End::Corrupt {
                    number: 2,
                    start: f1_len,
                    interior: false,
                })
            )
        );

        // Corrupt checksum on interior frame (followed by f3) -> Corrupt { interior: true },
        // identically across 1-byte chunks and whole buffer!
        let mut bad_interior = bad_tail;
        bad_interior.extend_from_slice(&f3);
        let expected_interior = (
            std::vec![b"one".to_vec()],
            Ok(End::Corrupt {
                number: 2,
                start: f1_len,
                interior: true,
            }),
        );
        assert_eq!(
            read_all(
                CUSTOM_LAYOUT,
                [&bad_interior[..]],
                verify_custom,
                valid_custom_tail_prefix
            ),
            expected_interior
        );
        assert_eq!(
            read_all(
                CUSTOM_LAYOUT,
                bad_interior.chunks(1),
                verify_custom,
                valid_custom_tail_prefix
            ),
            expected_interior
        );
    }

    #[test]
    fn impossible_partial_length_prefixes_are_corrupt_and_oversized_cursor_is_piece_invariant() {
        // Little-endian partial byte 0xff cannot complete to <= 16.
        assert_eq!(
            read_all(Layout::u32_le(16, 0), [&b"\xff"[..]], |_| true, |_| true),
            (
                Vec::new(),
                Ok(End::Corrupt {
                    number: 1,
                    start: 0,
                    interior: false,
                })
            )
        );
        // Little-endian partial byte 0x10 can still complete to 16 (with upper zero bytes).
        assert_eq!(
            read_all(Layout::u32_le(16, 0), [&b"\x10"[..]], |_| true, |_| true),
            (Vec::new(), Ok(End::Torn { keep: 0 }))
        );
        // Big-endian high byte 0x01 makes min_possible >= 65536 > 16.
        let be = Layout::custom(8, 4, LengthWidth::U32, Endian::Big, 0, 16);
        assert_eq!(
            read_all(be, [&b"WAL1\x00\x01"[..]], |_| true, |_| true),
            (
                Vec::new(),
                Ok(End::Corrupt {
                    number: 1,
                    start: 0,
                    interior: false,
                })
            )
        );
        assert_eq!(
            read_all(be, [&b"WAL1\x00\x00"[..]], |_| true, |_| true),
            (Vec::new(), Ok(End::Torn { keep: 0 }))
        );
        // Complete oversized length inside an incomplete custom header (padding bytes missing).
        let padded = Layout::custom(8, 0, LengthWidth::U32, Endian::Little, 0, 16);
        assert_eq!(
            read_all(padded, [&b"\x11\x00\x00\x00\xaa"[..]], |_| true, |_| true),
            (
                Vec::new(),
                Ok(End::Corrupt {
                    number: 1,
                    start: 0,
                    interior: false,
                })
            )
        );

        // An oversized frame leaves the byte after its header unread, even on retry.
        let layout = Layout::u32_le(1, 0);
        let wire = [2u8, 0, 0, 0, 99];
        let expected_err = FrameTooLong {
            number: 1,
            start: 0,
            declared: 2,
            max: 1,
        };
        let header = layout.header_bytes();
        for split in 0..=wire.len() {
            let mut reader = Reader::new(layout);
            let (mut first, mut second) = wire.split_at(split);
            if split < header {
                assert_eq!(reader.next_frame(&mut first, |_| unreachable!()), Ok(None));
                assert!(first.is_empty());
            } else {
                assert_eq!(
                    reader.next_frame(&mut first, |_| unreachable!()),
                    Err(expected_err)
                );
                assert_eq!(first, &wire[header..split]);
            }
            for _ in 0..2 {
                assert_eq!(
                    reader.next_frame(&mut second, |_| unreachable!()),
                    Err(expected_err)
                );
                assert_eq!(second, &wire[header.max(split)..], "split={split}");
            }
            assert_eq!(reader.finish(|_| unreachable!()), Err(expected_err));
        }
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn a_u32_word_cannot_exceed_a_wider_payload_ceiling() {
        let max = u32::MAX as usize + 1;
        let layout = Layout::u32_le(max, 0);
        assert_eq!(layout.max_payload(), max);
        for end in 0..=4 {
            assert!(layout.length_prefix_can_fit(&[0xff; 4][..end]));
        }
        assert_eq!(layout.read_length(&[0xff; 4]), u64::from(u32::MAX));
    }

    #[test]
    fn nested_frame_recovery_checks_fixed_siblings_and_length_order() {
        const BODY: BinShape = BinShape::bytes(3);
        const INNER: BinShape = BinShape::record(&[
            BinShape::bytes(0),
            BinShape::bytes(1),
            BinShape::complemented(Word::Be32, &BODY),
            BinShape::bytes(2),
        ]);
        const OUTER: BinShape = BinShape::record(&[BinShape::bytes(2), INNER, BinShape::bytes(1)]);
        const VARIABLE: BinShape =
            BinShape::tagged(&[(1, BinShape::bytes(1)), (2, BinShape::bytes(2))]);
        const BAD_PREFIX: BinShape = BinShape::record(&[VARIABLE, INNER, BinShape::bytes(1)]);
        const BAD_SUFFIX: BinShape = BinShape::record(&[BinShape::bytes(2), INNER, VARIABLE]);
        for (header, offset, endian, trailer, shape, torn) in [
            (11, 3, Endian::Big, 3, OUTER, true),
            (11, 2, Endian::Big, 3, OUTER, false),
            (11, 3, Endian::Little, 3, OUTER, false),
            (11, 3, Endian::Big, 2, OUTER, false),
            (11, 3, Endian::Big, 3, BAD_PREFIX, false),
            (11, 3, Endian::Big, 4, BAD_SUFFIX, false),
        ] {
            let layout = Layout::custom(header, offset, LengthWidth::U32, endian, trailer, 3);
            let mut reader = Reader::new(layout);
            let mut input = &[1][..];
            assert_eq!(reader.next_frame(&mut input, |_| true), Ok(None));
            assert_eq!(reader.finish(|_| true), Ok(End::Torn { keep: 0 }));
            let expected = if torn {
                End::Torn { keep: 0 }
            } else {
                End::Corrupt {
                    number: 1,
                    start: 0,
                    interior: false,
                }
            };
            assert_eq!(reader.finish_shape(&shape), Ok(expected));
        }
    }

    proptest! {
        #[test]
        fn shape_and_reader_must_agree_on_one_completion(
            wide: bool, little: bool, full_header: bool, full_trailer: bool,
            ceiling in 0usize..=5,
        ) {
            const SHAPE: BinShape = BinShape::record(&[
                BinShape::bytes(1),
                BinShape::complemented(Word::Le64, &BinShape::bytes(3)),
                BinShape::bytes(2),
            ]);
            let width = if wide { LengthWidth::U64 } else { LengthWidth::U32 };
            let endian = if little { Endian::Little } else { Endian::Big };
            let header = if full_header { 17 } else { 9 };
            let trailer = if full_trailer { 2 } else { 1 };
            let mut reader = Reader::new(Layout::custom(header, 1, width, endian, trailer, ceiling));
            let mut input = &[0][..];
            prop_assert_eq!(reader.next_frame(&mut input, |_| true), Ok(None));
            let expected = if wide && little && full_header && full_trailer && ceiling >= 3 {
                End::Torn { keep: 0 }
            } else {
                End::Corrupt { number: 1, start: 0, interior: false }
            };
            prop_assert_eq!(reader.finish_shape(&SHAPE), Ok(expected));
        }
    }

    #[test]
    fn shape_recovery_requires_the_exact_header_span() {
        const BODY: BinShape = BinShape::bytes(2);
        let ordinary = BinShape::frame(Word::Le32, &BODY);
        let paired = BinShape::complemented(Word::Le32, &BODY);
        let corrupt = Ok(End::Corrupt {
            number: 1,
            start: 0,
            interior: false,
        });
        let torn = Ok(End::Torn { keep: 0 });
        for header in [4, 5, 8] {
            let layout = Layout::custom(header, 0, LengthWidth::U32, Endian::Little, 0, 2);
            let mut reader = Reader::new(layout);
            let mut input = &[2, 0, 0, 0][..];
            assert_eq!(reader.next_frame(&mut input, |_| true), Ok(None));
            assert_eq!(reader.finish(|_| true), torn);
            assert_eq!(
                reader.finish_shape(&ordinary),
                if header == 4 { torn } else { corrupt }
            );
            assert_eq!(
                reader.finish_shape(&paired),
                if header == 8 { torn } else { corrupt }
            );
        }
    }

    proptest! {
        #[test]
        fn arbitrary_header_cuts_match_zero_filling_the_missing_digits(
            wire in any::<[u8; 32]>(), offset in 0usize..8, pad in 0usize..8,
            wide: bool, little: bool, ceiling in prop_oneof![0usize..65536, any::<usize>()],
        ) {
            let width = if wide { LengthWidth::U64 } else { LengthWidth::U32 };
            let endian = if little { Endian::Little } else { Endian::Big };
            let header = offset + width.bytes() + pad;
            let max = ceiling.min(isize::MAX as usize - header);
            let layout = Layout::custom(header, offset, width, endian, 0, max);
            for end in 0..=wire.len() {
                let mut digits = [0u8; 8];
                let count = end.saturating_sub(offset).min(width.bytes());
                let first = if little { 0 } else { 8 - width.bytes() };
                digits[first..first + count].copy_from_slice(&wire[offset..offset + count]);
                let minimum = if little { u64::from_le_bytes(digits) } else { u64::from_be_bytes(digits) };
                prop_assert_eq!(layout.length_prefix_can_fit(&wire[..end]), minimum <= max as u64);
                if end >= header {
                    prop_assert_eq!(layout.read_length(&wire[..end]), minimum);
                } else {
                    let mut reader = Reader::new(layout);
                    prop_assert_eq!(reader.next_frame(&mut &wire[..end], |_| unreachable!()), Ok(None));
                    let expected = if end == 0 {
                        Ok(End::Clean)
                    } else if minimum > max as u64 {
                        Ok(End::Corrupt { number: 1, start: 0, interior: false })
                    } else {
                        Err(FinishError::Tail(wire[..end].to_vec()))
                    };
                    prop_assert_eq!(reader.try_finish(|bytes| Err(bytes.to_vec())), expected);
                }
            }
        }
    }

    #[test]
    fn lengths_are_checked_before_narrowing_and_include_the_trailer() {
        let max = isize::MAX as usize - 13;
        let layout = Layout::custom(10, 2, LengthWidth::U64, Endian::Big, 3, max);
        assert_eq!(layout.frame_len(0), Some(13));
        assert_eq!(layout.frame_len(max as u64), Some(isize::MAX as usize));
        assert_eq!(layout.frame_len(max as u64 + 1), None);
        assert_eq!(layout.frame_len(u64::MAX), None);
        assert_eq!(Layout::u64_le(0, 0).frame_len(1 << 32), None);
        assert!(
            std::panic::catch_unwind(|| {
                Layout::custom(8, usize::MAX, LengthWidth::U64, Endian::Big, 0, 0)
            })
            .is_err()
        );
        assert!(std::panic::catch_unwind(|| Layout::u64_le(0, usize::MAX)).is_err());
    }

    proptest! {
        #[test]
        fn frame_sizes_match_unbounded_arithmetic(
            offset: u16, padding: u16, trailer: u16, wide: bool, ceiling: usize, wire: u64,
        ) {
            let width = if wide { LengthWidth::U64 } else { LengthWidth::U32 };
            let offset = usize::from(offset);
            let header = offset + width.bytes() + usize::from(padding);
            let trailer = usize::from(trailer);
            let room = isize::MAX as usize - header - trailer;
            let max = ceiling % (room + 1);
            let layout = Layout::custom(header, offset, width, Endian::Little, trailer, max);
            for n in [0, max as u64, max as u64 + 1, wire] {
                let expected = (n <= max as u64).then(|| header as u128 + u128::from(n) + trailer as u128);
                prop_assert_eq!(layout.frame_len(n).map(|len| len as u128), expected);
            }
        }
    }

    #[test]
    fn oversized_header_fails_closed_without_preallocation_and_invalid_layouts_panic() {
        let layout = Layout::u64_le(16, 0);
        let mut wire = Vec::new();
        wire.extend_from_slice(&3u64.to_le_bytes());
        wire.extend_from_slice(b"abc");
        wire.extend_from_slice(&u64::MAX.to_le_bytes());
        let mut piece = &wire[..];
        let mut reader = Reader::new(layout);
        assert_eq!(
            reader
                .next_frame(&mut piece, |_| true)
                .unwrap()
                .unwrap()
                .payload(),
            b"abc"
        );
        let err = FrameTooLong {
            number: 2,
            start: 11,
            declared: u64::MAX,
            max: 16,
        };
        assert_eq!(reader.next_frame(&mut piece, |_| true), Err(err));
        assert_eq!(reader.next_frame(&mut &b""[..], |_| true), Err(err));
        assert_eq!(reader.finish(|_| true), Err(err));

        // Large valid payload header within `max_payload` does not preallocate before bytes arrive.
        let big = Layout::u32_le(16 * 1024 * 1024, 0);
        let mut big_reader = Reader::new(big);
        let mut header_only = &10_000_000u32.to_le_bytes()[..];
        assert_eq!(big_reader.next_frame(&mut header_only, |_| true), Ok(None));
        assert!(big_reader.buf.capacity() < 1024);
        assert_eq!(big_reader.finish(|_| true), Ok(End::Torn { keep: 0 }));

        // Invalid layouts panic at construction, including frames exceeding `isize::MAX`.
        let max_slice = isize::MAX as usize;
        assert_eq!(
            Layout::u32_le(max_slice - 4, 0).max_frame_bytes(),
            max_slice
        );
        assert_eq!(
            Layout::custom(8, 0, LengthWidth::U64, Endian::Little, 4, max_slice - 12)
                .max_frame_bytes(),
            max_slice
        );
        assert!(
            std::panic::catch_unwind(|| {
                Layout::custom(4, 2, LengthWidth::U32, Endian::Little, 0, 16)
            })
            .is_err()
        );
        assert!(std::panic::catch_unwind(|| Layout::u32_le(max_slice - 3, 0)).is_err());
        assert!(
            std::panic::catch_unwind(|| {
                Layout::custom(8, 0, LengthWidth::U64, Endian::Little, 4, max_slice - 11)
            })
            .is_err()
        );
        assert!(std::panic::catch_unwind(|| Layout::u32_le(usize::MAX, 0)).is_err());

        // `append_bounded` caps amortized growth at `cap_limit` rather than overshooting it.
        let mut buf = Vec::new();
        for _ in 0..10 {
            append_bounded(&mut buf, b"abc", 30);
            assert!(buf.capacity() <= 30);
        }
        assert_eq!(buf.len(), 30);
    }

    proptest! {
        #[test]
        fn crash_at_any_byte_preserves_every_complete_frame_and_is_piece_invariant(
            payloads in proptest::collection::vec(proptest::collection::vec(any::<u8>(), 0..24), 1..5),
            cut_ratio in any::<prop::sample::Index>(),
            chunk_size in 1usize..17,
        ) {
            let mut log = Vec::new();
            let mut boundaries = std::vec![0usize];
            for payload in &payloads {
                log.extend_from_slice(&encode_custom(payload));
                boundaries.push(log.len());
            }
            let cut = cut_ratio.index(log.len() + 1);
            let truncated = &log[..cut];

            let whole = read_all(
                CUSTOM_LAYOUT,
                [truncated],
                verify_custom,
                valid_custom_tail_prefix,
            );
            let chunked = read_all(
                CUSTOM_LAYOUT,
                truncated.chunks(chunk_size),
                verify_custom,
                valid_custom_tail_prefix,
            );
            prop_assert_eq!(&whole, &chunked);

            let complete_count = boundaries.iter().filter(|&&b| b <= cut).count() - 1;
            prop_assert_eq!(&whole.0, &payloads[..complete_count]);
            let expected_end = if boundaries[complete_count] == cut {
                End::Clean
            } else {
                End::Torn {
                    keep: boundaries[complete_count] as u64,
                }
            };
            prop_assert_eq!(whole.1, Ok(expected_end));
        }

        #[test]
        fn a_padded_oversized_u64_leaves_every_byte_after_the_header(
            declared in 1u64..=u64::MAX,
            little in any::<bool>(),
            suffix in proptest::collection::vec(any::<u8>(), 1..32),
        ) {
            let (endian, field) = if little {
                (Endian::Little, declared.to_le_bytes())
            } else {
                (Endian::Big, declared.to_be_bytes())
            };
            let layout = Layout::custom(13, 2, LengthWidth::U64, endian, 1, 0);
            let mut wire = std::vec![0x5a; layout.header_bytes()];
            wire[2..10].copy_from_slice(&field);
            wire.extend_from_slice(&suffix);
            let err = FrameTooLong { number: 1, start: 0, declared, max: 0 };
            for split in 0..layout.header_bytes() {
                let (mut head, mut tail) = wire.split_at(split);
                let mut reader = Reader::new(layout);
                prop_assert_eq!(reader.next_frame(&mut head, |_| panic!()), Ok(None));
                prop_assert!(head.is_empty());
                for _ in 0..2 {
                    prop_assert_eq!(reader.next_frame(&mut tail, |_| panic!()), Err(err));
                    prop_assert_eq!(tail, suffix.as_slice());
                    prop_assert_eq!(tail.as_ptr(), wire[layout.header_bytes()..].as_ptr());
                }
                prop_assert_eq!(reader.try_finish::<()>(|_| panic!()), Err(FinishError::TooLong(err)));
            }
        }

        #[test]
        fn a_buffered_frame_consumes_only_its_missing_bytes(
            payload in proptest::collection::vec(any::<u8>(), 0..=128),
            cut in any::<prop::sample::Index>(),
            following in proptest::collection::vec(any::<u8>(), 1..64),
        ) {
            let mut wire = encode_custom(&payload);
            let end = wire.len();
            let split = 1 + cut.index(end - 1);
            wire.extend_from_slice(&following);
            let mut reader = Reader::new(CUSTOM_LAYOUT);
            let (mut head, mut tail) = wire.split_at(split);
            prop_assert_eq!(reader.next_frame(&mut head, |_| panic!()), Ok(None));
            prop_assert!(head.is_empty());
            prop_assert_eq!(reader.finish(|p| p == &wire[..split]), Ok(End::Torn { keep: 0 }));
            let frame = reader.next_frame(&mut tail, verify_custom).unwrap().unwrap();
            prop_assert_eq!(frame.bytes(), &wire[..end]);
            prop_assert_eq!(tail, following.as_slice());
            prop_assert_eq!(tail.as_ptr(), wire[end..].as_ptr());
            prop_assert_eq!(reader.finish(|_| panic!()), Ok(End::Clean));
        }

        #[test]
        fn structured_and_mutated_logs_are_piece_invariant_across_all_chunk_splits(
            payloads in proptest::collection::vec(proptest::collection::vec(any::<u8>(), 0..20), 1..4),
            flip_at in prop::option::of(any::<prop::sample::Index>()),
            flip_mask in 1u8..=u8::MAX,
            trim in 0usize..12,
            size in 1usize..13,
        ) {
            let mut log: Vec<u8> = payloads.iter().flat_map(|p| encode_custom(p)).collect();
            if let Some(idx) = flip_at && !log.is_empty() {
                let at = idx.index(log.len());
                log[at] ^= flip_mask;
            }
            let keep_len = log.len().saturating_sub(trim);
            log.truncate(keep_len);

            let whole = read_all(
                CUSTOM_LAYOUT,
                [&log[..]],
                verify_custom,
                valid_custom_tail_prefix,
            );
            let chunked = read_all(
                CUSTOM_LAYOUT,
                log.chunks(size),
                verify_custom,
                valid_custom_tail_prefix,
            );
            prop_assert_eq!(&whole, &chunked);
            for payload in &whole.0 {
                prop_assert!(payload.len() <= CUSTOM_LAYOUT.max_payload());
            }
        }
    }
}
