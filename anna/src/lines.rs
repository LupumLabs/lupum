//! Newline-ended messages under a length ceiling.

use alloc::vec::Vec;
use core::fmt;

/// Splits a byte stream into lines, holding at most one line of at most `max` bytes.
///
/// A line ends at `\n`, which is not part of it. A `\r` before the newline is kept: this type does
/// not decide what the bytes mean.
///
/// ```
/// use anna::lines::Lines;
///
/// let mut lines = Lines::new(16);
/// let mut found = Vec::new();
/// for mut piece in [&b"one\ntw"[..], b"o\nthr"] {
///     while let Some(line) = lines.next_line(&mut piece)? {
///         found.push(line.to_vec());
///     }
/// }
/// assert_eq!(found, [b"one", b"two"]);
/// assert_eq!(lines.rest(), b"thr");
/// # Ok::<(), anna::lines::LineTooLong>(())
/// ```
#[derive(Clone, Debug)]
pub struct Lines {
    line: Vec<u8>,
    max: usize,
    state: State,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum State {
    /// `line` holds the start of a line whose newline has not come.
    Open,
    /// `line` was handed out whole and is dropped on the next call.
    Ended,
    /// A line passed the ceiling. Nothing after it can be told apart, so this is final.
    TooLong,
}

impl Lines {
    /// Reads lines of at most `max` bytes, newline excluded.
    #[must_use]
    pub const fn new(max: usize) -> Self {
        Self {
            line: Vec::new(),
            max,
            state: State::Open,
        }
    }

    /// Takes bytes from the front of `input` up to the next newline and returns that line, or
    /// takes them all and returns `None` when no newline is left.
    ///
    /// # Errors
    ///
    /// [`LineTooLong`] once a line passes the ceiling, and on every later call.
    pub fn next_line(&mut self, input: &mut &[u8]) -> Result<Option<&[u8]>, LineTooLong> {
        match self.state {
            State::Open => {}
            State::Ended => {
                self.line.clear();
                self.state = State::Open;
            }
            State::TooLong => return Err(LineTooLong { max: self.max }),
        }
        // The newline of a line that fits is at most `room` bytes away.
        let room = self.max - self.line.len();
        let newline = input
            .iter()
            .take(room.saturating_add(1))
            .position(|&byte| byte == b'\n');
        let (piece, rest) = match newline {
            Some(at) => (&input[..at], &input[at + 1..]),
            None if input.len() <= room => (*input, &[][..]),
            None => {
                self.line = Vec::new();
                self.state = State::TooLong;
                return Err(LineTooLong { max: self.max });
            }
        };
        self.line.extend_from_slice(piece);
        *input = rest;
        if newline.is_none() {
            return Ok(None);
        }
        self.state = State::Ended;
        Ok(Some(&self.line))
    }

    /// The bytes held since the last newline: what the stream is left with if it ends here.
    /// Nothing is held of a line that passed the ceiling.
    #[must_use]
    pub fn rest(&self) -> &[u8] {
        match self.state {
            State::Open => &self.line,
            State::Ended | State::TooLong => &[],
        }
    }

    /// The ceiling, once a line has passed it.
    pub(crate) const fn passed(&self) -> Option<usize> {
        match self.state {
            State::TooLong => Some(self.max),
            State::Open | State::Ended => None,
        }
    }
}

/// A line passed the ceiling given to [`Lines::new`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LineTooLong {
    /// The ceiling, in bytes.
    pub max: usize,
}

impl fmt::Display for LineTooLong {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "a line is longer than {} bytes", self.max)
    }
}

impl core::error::Error for LineTooLong {}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    /// The lines read, what was left over, and the error that ended the reading, if one did.
    type Outcome = (Vec<Vec<u8>>, Vec<u8>, Option<LineTooLong>);

    fn read<'a>(max: usize, pieces: impl IntoIterator<Item = &'a [u8]>) -> Outcome {
        let mut lines = Lines::new(max);
        let mut found = Vec::new();
        for mut piece in pieces {
            loop {
                match lines.next_line(&mut piece) {
                    Ok(Some(line)) => found.push(line.to_vec()),
                    Ok(None) => break,
                    Err(error) => return (found, lines.rest().to_vec(), Some(error)),
                }
            }
        }
        (found, lines.rest().to_vec(), None)
    }

    #[test]
    fn the_ceiling_counts_the_line_and_not_its_newline() {
        assert_eq!(
            read(3, [&b"abc\nabcd\n"[..]]),
            (
                std::vec![b"abc".to_vec()],
                Vec::new(),
                Some(LineTooLong { max: 3 })
            )
        );
        assert_eq!(read(0, [&b"\n\n"[..]]).0.len(), 2);
    }

    #[test]
    fn a_line_handed_out_is_not_left_over() {
        let mut lines = Lines::new(8);
        assert_eq!(
            lines.next_line(&mut &b"whole\n"[..]),
            Ok(Some(&b"whole"[..]))
        );
        assert_eq!(lines.rest(), b"");
    }

    #[test]
    fn a_line_past_the_ceiling_is_final() {
        let mut lines = Lines::new(2);
        assert!(lines.next_line(&mut &b"abc"[..]).is_err());
        assert!(lines.next_line(&mut &b"\nok\n"[..]).is_err());
    }

    proptest! {
        #[test]
        fn pieces_never_change_the_lines(
            bytes in proptest::collection::vec(prop_oneof![Just(b'\n'), any::<u8>()], 0..80),
            max in 0usize..12,
            size in 1usize..9,
        ) {
            let whole = read(max, [&bytes[..]]);
            prop_assert_eq!(&whole, &read(max, bytes.chunks(size)));
            if let (lines, rest, None) = whole {
                let mut again = lines.concat_ended();
                again.extend_from_slice(&rest);
                prop_assert_eq!(again, bytes);
                prop_assert!(lines.iter().chain([&rest]).all(|line| line.len() <= max));
            }
        }
    }

    trait ConcatEnded {
        fn concat_ended(&self) -> Vec<u8>;
    }

    impl ConcatEnded for Vec<Vec<u8>> {
        fn concat_ended(&self) -> Vec<u8> {
            self.iter()
                .flat_map(|line| line.iter().copied().chain(core::iter::once(b'\n')))
                .collect()
        }
    }
}
