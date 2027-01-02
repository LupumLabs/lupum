//! Bounded newline search shared by reading and resynchronization.

/// The first newline in the budgeted prefix, excluding the upper bound.
fn newline(input: &[u8], budget: usize) -> Option<usize> {
    let end = input.len().min(budget);
    let mut at = 0;
    while at < end {
        if input[at] == b'\n' {
            return Some(at);
        }
        at += 1;
    }
    None
}

enum Cut {
    More,
    Line(usize),
    Over(usize),
}

/// Inspect one byte beyond the remaining space. There a newline
/// completes an exact fit and every other byte witnesses overflow.
fn read(held: usize, max: usize, input: &[u8]) -> Cut {
    let room = max - held;
    let width = room + 1;
    match newline(input, width) {
        Some(at) => Cut::Line(at),
        None if input.len() < width => Cut::More,
        None => Cut::Over(width),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum State {
    /// `line` holds the start of a line whose newline has not come.
    Open,
    /// The buffered line was delivered. Ignore any bytes still retained.
    Ended,
    /// A line passed the ceiling. Both read modes fail closed until the
    /// caller discards through the terminating LF with `drain_overlong`.
    TooLong,
}

/// Outcome of one [`crate::lines::Lines::drain_overlong`] step.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Drain {
    /// The overlong line's terminating `\n` was consumed (or no overlong line was active), leaving
    /// [`crate::lines::Lines`] ready to read the next line.
    Done {
        /// Bytes discarded from `input` in this call (including `\n` when found).
        consumed: usize,
    },
    /// No `\n` was reached within the input slice or `limit`; [`crate::lines::Lines`] remains in the overlong
    /// state until a later call reaches `\n`.
    More {
        /// Bytes discarded from `input` in this call.
        consumed: usize,
    },
}

impl Drain {
    /// Bytes consumed from `input` during this drain call.
    #[must_use]
    pub const fn consumed(self) -> usize {
        match self {
            Self::Done { consumed } | Self::More { consumed } => consumed,
        }
    }
}

impl State {
    /// A handed-out buffer no longer contributes to the pending line.
    fn next(&mut self, held: usize, max: usize, input: &[u8]) -> Cut {
        let pending = match self {
            Self::TooLong => return Cut::Over(0),
            Self::Ended => 0,
            Self::Open => held,
        };
        let cut = read(pending, max, input);
        *self = match cut {
            Cut::Line(_) if pending > 0 => Self::Ended,
            Cut::Line(_) | Cut::More => Self::Open,
            Cut::Over(_) => Self::TooLong,
        };
        cut
    }

    fn drain(&mut self, input: &[u8], limit: usize) -> Drain {
        let Self::TooLong = self else {
            return Drain::Done { consumed: 0 };
        };
        match newline(input, limit) {
            Some(at) => {
                *self = Self::Open;
                Drain::Done { consumed: at + 1 }
            }
            None => Drain::More {
                consumed: input.len().min(limit),
            },
        }
    }
}

impl State {
    pub(super) fn rest(self, buffered: &[u8]) -> &[u8] {
        match self {
            Self::Open => buffered,
            Self::Ended | Self::TooLong => &buffered[..0],
        }
    }

    pub(super) const fn passed(self, max: usize) -> Option<usize> {
        match self {
            Self::TooLong => Some(max),
            Self::Open | Self::Ended => None,
        }
    }
}

/// The part to keep, excluding the terminating LF.
pub(super) enum Piece<'a> {
    More(&'a [u8]),
    Line(&'a [u8]),
    Over,
}

impl State {
    /// Leave the suffix after LF or the first excess byte.
    pub(super) fn split<'a>(&mut self, held: usize, max: usize, input: &mut &'a [u8]) -> Piece<'a> {
        let bytes = *input;
        match self.next(held, max, bytes) {
            Cut::More => {
                *input = &bytes[bytes.len()..];
                Piece::More(bytes)
            }
            Cut::Line(at) => {
                let (piece, rest) = bytes.split_at(at);
                *input = &rest[1..];
                Piece::Line(piece)
            }
            Cut::Over(consumed) => {
                *input = &bytes[consumed..];
                Piece::Over
            }
        }
    }

    pub(super) fn drain_overlong(&mut self, input: &mut &[u8], limit: usize) -> Drain {
        let step = self.drain(input, limit);
        *input = &input[step.consumed()..];
        step
    }
}
