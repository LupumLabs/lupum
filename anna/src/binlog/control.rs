//! Reader progress between the physical buffer and caller verification.

use crate::position::Position;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum State {
    NeedHeader,
    NeedPayload { frame_len: usize },
    Ended,
    Corrupt { interior: bool },
    TooLong { declared: u64 },
}

/// The only buffer operation permitted before reading the next frame.
pub(super) enum Action {
    Header { clear: bool },
    Payload { frame_len: usize },
    Discard,
    Fail { declared: u64 },
}

impl State {
    pub(super) fn resume(&mut self, offered: usize) -> Action {
        match *self {
            Self::NeedHeader => Action::Header { clear: false },
            Self::NeedPayload { frame_len } => Action::Payload { frame_len },
            Self::Ended => {
                *self = Self::NeedHeader;
                Action::Header { clear: true }
            }
            Self::Corrupt { interior } => {
                *self = Self::Corrupt {
                    interior: interior || offered > 0,
                };
                Action::Discard
            }
            Self::TooLong { declared } => Action::Fail { declared },
        }
    }

    /// A rejected frame leaves both counters at its start.
    const fn after_verification(
        current: Position,
        frame_len: usize,
        passed: bool,
        following: usize,
    ) -> (Self, Position) {
        if passed {
            (Self::Ended, current.after(frame_len))
        } else {
            (
                Self::Corrupt {
                    interior: following > 0,
                },
                current,
            )
        }
    }
}

/// How a binary log ends once all bytes have been handed to [`crate::binlog::Reader`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum End {
    /// Ended cleanly on a frame boundary with no trailing bytes.
    Clean,
    /// Ended partway through a frame whose available length bytes can still fit within
    /// [`crate::binlog::Layout::max_payload`] and whose buffered prefix passed the caller's tail-prefix check.
    ///
    /// `Torn` reports syntactic incompleteness under the declared geometry and caller
    /// check. Safe truncation requires the full log's byte length to fit in `u64` and
    /// the storage and durability conditions in [`crate::log`].
    Torn {
        /// Byte offset of the last clean frame boundary (the byte length to keep).
        keep: u64,
    },
    /// Encountered corrupt bytes: either trailing incomplete bytes whose length prefix cannot fit
    /// within [`crate::binlog::Layout::max_payload`] or failed the caller's tail-prefix check, or a complete
    /// frame that failed verification.
    Corrupt {
        /// 1-based sequence number of the corrupt frame.
        number: u64,
        /// Byte offset where the corrupt frame begins.
        start: u64,
        /// `true` when additional bytes existed after the corrupt frame (interior corruption,
        /// which cannot be a torn write at EOF).
        interior: bool,
    },
}

/// A frame header declared a payload larger than [`crate::binlog::Layout::max_payload`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FrameTooLong {
    /// 1-based frame sequence number.
    pub number: u64,
    /// Byte offset where the frame begins.
    pub start: u64,
    /// Declared payload length from the frame header.
    pub declared: u64,
    /// Configured [`crate::binlog::Layout::max_payload`] ceiling.
    pub max: usize,
}

impl FrameTooLong {
    pub(super) const fn new(current: Position, declared: u64, max: usize) -> Self {
        Self {
            number: current.number(),
            start: current.start,
            declared,
            max,
        }
    }
}

/// Why [`crate::binlog::Reader::try_finish`] could not classify the end of a log.
#[derive(Clone, Copy, Eq, PartialEq)]
pub enum FinishError<E> {
    /// A complete header declared an oversized payload.
    TooLong(FrameTooLong),
    /// The caller's check of an incomplete frame failed.
    Tail(E),
}

impl State {
    /// Only a pending prefix may invoke the caller's tail predicate.
    const fn pending(self, held: usize) -> bool {
        match self {
            Self::NeedHeader => held > 0,
            Self::NeedPayload { .. } => true,
            Self::Ended | Self::Corrupt { .. } | Self::TooLong { .. } => false,
        }
    }

    const fn finish(
        self,
        current: Position,
        held: usize,
        max: usize,
        allowed: bool,
    ) -> Result<End, FrameTooLong> {
        let interior = match self {
            Self::TooLong { declared } => return Err(FrameTooLong::new(current, declared, max)),
            Self::Corrupt { interior } => interior,
            _ if !self.pending(held) => return Ok(End::Clean),
            _ if allowed => {
                return Ok(End::Torn {
                    keep: current.start,
                });
            }
            _ => false,
        };
        Ok(End::Corrupt {
            number: current.number(),
            start: current.start,
            interior,
        })
    }

    pub(super) fn at_eof(
        self,
        current: Position,
        layout: &super::geometry::Layout,
        buffered: &[u8],
        valid_tail_prefix: impl FnOnce(&[u8]) -> bool,
    ) -> Result<End, FrameTooLong> {
        match self.try_at_eof::<core::convert::Infallible>(current, layout, buffered, |tail| {
            Ok(valid_tail_prefix(tail))
        }) {
            Ok(end) => Ok(end),
            Err(FinishError::TooLong(error)) => Err(error),
            Err(FinishError::Tail(never)) => match never {},
        }
    }

    /// Stale frame bytes and impossible length prefixes never reach the checker.
    pub(super) fn try_at_eof<E>(
        self,
        current: Position,
        layout: &super::geometry::Layout,
        buffered: &[u8],
        check_tail: impl FnOnce(&[u8]) -> Result<bool, E>,
    ) -> Result<End, FinishError<E>> {
        let held = buffered.len();
        let allowed = if self.pending(held) && layout.length_prefix_can_fit(buffered) {
            match check_tail(buffered) {
                Ok(valid) => valid,
                Err(error) => return Err(FinishError::Tail(error)),
            }
        } else {
            false
        };
        match self.finish(current, held, layout.max_payload(), allowed) {
            Ok(end) => Ok(end),
            Err(error) => Err(FinishError::TooLong(error)),
        }
    }
}

pub(super) fn discard(input: &mut &[u8]) {
    *input = &input[input.len()..];
}

impl State {
    /// Verify once before committing the direct or buffered cursor.
    pub(super) fn verify_frame<'a>(
        current: Position,
        frame: &[u8],
        rest: &'a [u8],
        input: &mut &'a [u8],
        verify: impl FnOnce(Position, &[u8]) -> bool,
    ) -> (Self, Position) {
        let passed = verify(current, frame);
        let next = Self::after_verification(current, frame.len(), passed, rest.len());
        if passed {
            *input = rest;
        } else {
            discard(input);
        }
        next
    }
}
