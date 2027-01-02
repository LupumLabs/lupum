//! Newline-ended messages under a length ceiling.

use alloc::vec::Vec;
use core::fmt;

use crate::buffer::{append_bounded, ceiling};

mod scan;
pub use scan::Drain;
use scan::{Piece, State};

enum Line<'a> {
    Direct(&'a [u8]),
    Buffered(&'a mut Vec<u8>),
}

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
///     while let Some(line) = lines.take_line(&mut piece)? {
///         found.push(line);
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

impl Lines {
    /// Reads lines of at most `max` bytes, newline excluded. A larger
    /// ceiling than [`isize::MAX`] is capped there so a line fits one slice.
    ///
    /// For a wire limit `n <= isize::MAX` **including** LF, use `Lines::new(n)` if
    /// exactly `n` bytes without LF at EOF must count as cut short. Reject a
    /// returned line of length `n` as too long because its LF cost one more
    /// byte. That LF has already been consumed. Using `n - 1` for positive
    /// `n` would reject the unterminated prefix on its last byte.
    #[must_use]
    pub const fn new(max: usize) -> Self {
        Self {
            line: Vec::new(),
            max: ceiling(max),
            state: State::Open,
        }
    }

    /// Takes bytes from the front of `input` up to the next newline and returns that line, or
    /// takes them all and returns `None` when no newline is left.
    ///
    /// When no partial line is buffered and `input` already holds a complete line within `max`
    /// bytes, the returned slice borrows directly from `input` without copying or allocating.
    ///
    /// # Errors
    ///
    /// [`LineTooLong`] once a line passes the ceiling, consuming exactly `max + 1` bytes of that
    /// overlong line across chunks, and on every later call until the caller opts in to resync
    /// through [`Lines::drain_overlong`].
    pub fn next_line<'a, 'b: 'a>(
        &'a mut self,
        input: &mut &'b [u8],
    ) -> Result<Option<&'a [u8]>, LineTooLong> {
        Ok(self.read(input)?.map(|line| match line {
            Line::Direct(bytes) => bytes,
            Line::Buffered(bytes) => bytes.as_slice(),
        }))
    }

    /// Like [`Self::next_line`], returning an owned line without its LF.
    ///
    /// A line assembled across calls transfers its buffer without a final copy.
    /// A line wholly in `input` is copied. Use [`Self::next_line`] when a borrow
    /// suffices.
    ///
    /// # Errors
    ///
    /// Returns the same sticky [`LineTooLong`] as [`Self::next_line`] until
    /// [`Self::drain_overlong`] consumes the terminating LF.
    pub fn take_line(&mut self, input: &mut &[u8]) -> Result<Option<Vec<u8>>, LineTooLong> {
        Ok(self.read(input)?.map(|line| match line {
            Line::Direct(bytes) => bytes.to_vec(),
            Line::Buffered(bytes) => core::mem::take(bytes),
        }))
    }

    fn read<'a, 'b: 'a>(
        &'a mut self,
        input: &mut &'b [u8],
    ) -> Result<Option<Line<'a>>, LineTooLong> {
        let clear = matches!(self.state, State::Ended);
        let piece = self.state.split(self.line.len(), self.max, input);
        if clear {
            self.line.clear();
        }
        match piece {
            Piece::Line(bytes) => {
                if matches!(self.state, State::Ended) {
                    append_bounded(&mut self.line, bytes, self.max);
                    Ok(Some(Line::Buffered(&mut self.line)))
                } else {
                    Ok(Some(Line::Direct(bytes)))
                }
            }
            Piece::More(bytes) => {
                append_bounded(&mut self.line, bytes, self.max);
                Ok(None)
            }
            Piece::Over => {
                self.line = Vec::new();
                Err(LineTooLong { max: self.max })
            }
        }
    }

    /// Discards up to `limit` bytes of an overlong line from `input`, stopping right after its
    /// terminating `\n` and returning [`Lines`] to normal reading.
    ///
    /// Callers on long-lived streams can pass their remaining overflow-drain budget as `limit` and
    /// subtract [`Drain::consumed`] on each call. If no overlong line is active, this consumes
    /// nothing and returns [`Drain::Done`] with `consumed: 0`.
    ///
    /// ```
    /// use anna::lines::{Drain, Lines};
    ///
    /// let mut lines = Lines::new(3);
    /// let mut piece = &b"abcdef\nok\n"[..];
    /// assert!(lines.next_line(&mut piece).is_err());
    /// assert_eq!(lines.drain_overlong(&mut piece, 16), Drain::Done { consumed: 3 });
    /// assert_eq!(lines.next_line(&mut piece)?, Some(&b"ok"[..]));
    /// # Ok::<(), anna::lines::LineTooLong>(())
    /// ```
    pub fn drain_overlong(&mut self, input: &mut &[u8], limit: usize) -> Drain {
        self.state.drain_overlong(input, limit)
    }

    /// The bytes held since the last newline: what the stream is left with if it ends here.
    /// Nothing is held of a line that passed the ceiling.
    #[must_use]
    pub fn rest(&self) -> &[u8] {
        self.state.rest(&self.line)
    }

    /// The ceiling, once a line has passed it.
    pub(crate) const fn passed(&self) -> Option<usize> {
        self.state.passed(self.max)
    }
}

/// A line passed the effective ceiling set by [`Lines::new`].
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
    fn a_line_buffered_one_byte_at_a_time_can_fill_its_ceiling() {
        let mut lines = Lines::new(13);
        for n in 1..=13 {
            assert_eq!(lines.next_line(&mut &b"x"[..]), Ok(None));
            assert_eq!(lines.rest().len(), n);
        }
        let mut input = &b"\nnext\n"[..];
        assert_eq!(lines.next_line(&mut input), Ok(Some(&[b'x'; 13][..])));
        assert_eq!(lines.next_line(&mut input), Ok(Some(&b"next"[..])));
        assert!(input.is_empty());
    }

    #[test]
    fn the_byte_after_an_exact_fit_decides_what_is_left() {
        for last in u8::MIN..=u8::MAX {
            let wire = [b'a', b'\r', last, b'\n', b'z'];
            for split in 0..=2 {
                let mut lines = Lines::new(2);
                assert_eq!(lines.next_line(&mut &wire[..split]), Ok(None));
                let mut input = &wire[split..];
                if last == b'\n' {
                    assert_eq!(lines.next_line(&mut input), Ok(Some(&b"a\r"[..])));
                } else {
                    assert_eq!(lines.next_line(&mut input), Err(LineTooLong { max: 2 }));
                    assert_eq!(lines.next_line(&mut input), Err(LineTooLong { max: 2 }));
                }
                assert_eq!(input, b"\nz");
                assert!(lines.rest().is_empty());
            }
        }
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

    #[test]
    fn whole_lines_borrow_from_input_without_copying() {
        let buf = b"first\nsecond\n";
        let mut piece = &buf[..];
        let mut lines = Lines::new(16);
        let first = lines.next_line(&mut piece).unwrap().unwrap();
        assert_eq!(first, b"first");
        assert!(core::ptr::eq(first.as_ptr(), buf.as_ptr()));
        assert_eq!(lines.line.capacity(), 0);

        let second = lines.next_line(&mut piece).unwrap().unwrap();
        assert_eq!(second, b"second");
        assert!(core::ptr::eq(second.as_ptr(), buf[6..].as_ptr()));
        assert_eq!(lines.line.capacity(), 0);
        assert_eq!(lines.rest(), b"");

        // Even after a split line uses the internal buffer, a subsequent whole line borrows again.
        let mut head = &b"spl"[..];
        assert_eq!(lines.next_line(&mut head), Ok(None));
        let tail_buf = b"it\nzero\n";
        let mut tail = &tail_buf[..];
        assert_eq!(lines.next_line(&mut tail), Ok(Some(&b"split"[..])));
        let zero = lines.next_line(&mut tail).unwrap().unwrap();
        assert_eq!(zero, b"zero");
        assert!(core::ptr::eq(zero.as_ptr(), tail_buf[3..].as_ptr()));
        assert_eq!(lines.rest(), b"");
    }

    #[test]
    fn take_line_transfers_a_split_reply_without_a_final_copy() {
        const LIMIT: usize = 4 << 20;
        let reply = std::vec![b'x'; LIMIT - 1];
        let mut lines = Lines::new(LIMIT);
        assert_eq!(lines.next_line(&mut reply.as_slice()), Ok(None));
        let storage = lines.rest().as_ptr();

        let tail = b"\nnext\n";
        let mut input = &tail[..];
        let owned = lines.take_line(&mut input).unwrap().unwrap();
        assert_eq!(owned.as_ptr(), storage);
        assert!(lines.rest().is_empty());
        let next = lines.next_line(&mut input).unwrap().unwrap();
        assert_eq!(next.as_ptr(), tail[1..].as_ptr());
        assert_eq!(next, b"next");
        assert!(input.is_empty());
        assert_eq!(owned.len(), reply.len());
        assert!(owned == reply);
    }

    #[test]
    fn idle_drain_after_a_borrow_keeps_the_next_take_separate() {
        let mut lines = Lines::new(3);
        assert_eq!(lines.next_line(&mut &b"ab"[..]), Ok(None));
        let mut input = &b"c\n\0\r"[..];
        assert_eq!(lines.next_line(&mut input), Ok(Some(&b"abc"[..])));
        assert_eq!(
            lines.drain_overlong(&mut input, 3),
            Drain::Done { consumed: 0 }
        );
        assert_eq!(input, b"\0\r");
        assert!(lines.rest().is_empty());

        assert_eq!(lines.take_line(&mut input), Ok(None));
        assert_eq!(lines.next_line(&mut &[][..]), Ok(None));
        assert_eq!(lines.rest(), b"\0\r");
        let mut tail = &b"\xff\n\nleft"[..];
        let owned = lines.take_line(&mut tail).unwrap().unwrap();
        assert_eq!(lines.next_line(&mut tail), Ok(Some(&b""[..])));
        assert_eq!(tail, b"left");
        assert_eq!(owned, b"\0\r\xff");
        assert!(lines.rest().is_empty());
    }

    #[test]
    fn taking_a_line_after_a_buffered_borrow_starts_fresh() {
        let mut lines = Lines::new(3);
        assert_eq!(lines.take_line(&mut &b"a"[..]), Ok(None));
        let mut input = &b"b\nc\r\n\nend"[..];
        assert_eq!(lines.next_line(&mut input), Ok(Some(&b"ab"[..])));
        let owned = lines.take_line(&mut input).unwrap().unwrap();
        assert_eq!(lines.take_line(&mut input), Ok(Some(Vec::new())));
        assert_eq!(lines.take_line(&mut input), Ok(None));
        assert_eq!(lines.rest(), b"end");
        assert_eq!(lines.take_line(&mut &b"\n"[..]), Ok(Some(b"end".to_vec())));
        assert!(lines.rest().is_empty());
        assert_eq!(owned, b"c\r");
    }

    #[test]
    fn owned_and_borrowed_reads_share_the_first_excess_byte_and_drain() {
        for split in 0..=3 {
            let mut lines = Lines::new(3);
            let (mut head, mut tail) = b"abc!\nok\n".split_at(split);
            assert_eq!(lines.take_line(&mut head), Ok(None));
            assert_eq!(lines.take_line(&mut tail), Err(LineTooLong { max: 3 }));
            assert_eq!(lines.next_line(&mut tail), Err(LineTooLong { max: 3 }));
            assert_eq!(lines.take_line(&mut tail), Err(LineTooLong { max: 3 }));
            assert_eq!(tail, b"\nok\n");
            assert_eq!(
                lines.drain_overlong(&mut tail, 1),
                Drain::Done { consumed: 1 }
            );
            assert_eq!(lines.take_line(&mut tail), Ok(Some(b"ok".to_vec())));
        }
    }

    #[test]
    fn drain_overlong_resyncs_within_budget_and_stays_fail_closed_before_newline() {
        let mut lines = Lines::new(3);
        assert_eq!(
            lines.drain_overlong(&mut &b"abc\n"[..], 16),
            Drain::Done { consumed: 0 }
        );

        let mut piece = &b"abcdefgh\nok\n"[..];
        assert_eq!(lines.next_line(&mut piece), Err(LineTooLong { max: 3 }));
        // Exactly `max + 1 = 4` bytes (`"abcd"`) were consumed on overflow.
        assert_eq!(piece, b"efgh\nok\n");

        // Zero budget consumes nothing and keeps `next_line` fail-closed.
        assert_eq!(
            lines.drain_overlong(&mut piece, 0),
            Drain::More { consumed: 0 }
        );
        assert_eq!(lines.next_line(&mut piece), Err(LineTooLong { max: 3 }));

        // Partial budget consumes at most `limit` bytes and remains fail-closed until `\n`.
        let step1 = lines.drain_overlong(&mut piece, 3);
        assert_eq!(step1, Drain::More { consumed: 3 });
        assert_eq!(step1.consumed(), 3);
        assert_eq!(piece, b"h\nok\n");
        assert_eq!(lines.next_line(&mut piece), Err(LineTooLong { max: 3 }));

        // Completing the drain consumes up to and including `\n` and resumes normal reading.
        let step2 = lines.drain_overlong(&mut piece, 10);
        assert_eq!(step2, Drain::Done { consumed: 2 });
        assert_eq!(step2.consumed(), 2);
        assert_eq!(piece, b"ok\n");
        assert_eq!(lines.next_line(&mut piece), Ok(Some(&b"ok"[..])));
        assert_eq!(lines.next_line(&mut piece), Ok(None));
        assert_eq!(lines.rest(), b"");
    }

    #[test]
    fn only_the_first_lf_inside_the_remaining_drain_budget_reopens_the_reader() {
        let wire = b"\r\nok\n";
        for split in 0..=wire.len() {
            for limit in [0, 1, 2, usize::MAX] {
                let mut lines = Lines::new(2);
                assert_eq!(
                    lines.next_line(&mut &b"bad"[..]),
                    Err(LineTooLong { max: 2 })
                );
                let mut a = &wire[..split];
                let mut b = &wire[split..];
                let first = lines.drain_overlong(&mut a, limit);
                let second = lines.drain_overlong(&mut b, limit - first.consumed());
                assert_eq!(first.consumed() + second.consumed(), limit.min(2));
                assert_eq!([a, b].concat(), wire[limit.min(2)..]);
                if limit < 2 {
                    assert!(matches!(second, Drain::More { .. }));
                    assert_eq!(lines.next_line(&mut b), Err(LineTooLong { max: 2 }));
                } else {
                    assert!(matches!(second, Drain::Done { .. }));
                    let unread = [a, b].concat();
                    assert_eq!(lines.next_line(&mut &unread[..]), Ok(Some(&b"ok"[..])));
                }
            }
        }
    }

    #[derive(Clone, Debug, Eq, PartialEq)]
    enum Event {
        Line(Vec<u8>),
        OverlongDrained(usize),
        DrainBudgetExhausted(usize),
    }

    fn read_with_resync<'a>(
        max: usize,
        drain_budget: usize,
        pieces: impl IntoIterator<Item = &'a [u8]>,
        take: &[bool],
    ) -> (Vec<Event>, Vec<u8>) {
        let mut take = take.iter().cycle();
        let mut lines = Lines::new(max);
        let mut events = Vec::new();
        let mut draining: Option<usize> = None;
        for mut piece in pieces {
            while !piece.is_empty() || draining.is_none() {
                if let Some(spent) = draining.as_mut() {
                    let rem = drain_budget.saturating_sub(*spent);
                    match lines.drain_overlong(&mut piece, rem) {
                        Drain::Done { consumed } => {
                            events.push(Event::OverlongDrained(*spent + consumed));
                            draining = None;
                        }
                        Drain::More { consumed } => {
                            *spent += consumed;
                            if *spent >= drain_budget {
                                events.push(Event::DrainBudgetExhausted(*spent));
                                return (events, lines.rest().to_vec());
                            }
                            if piece.is_empty() {
                                break;
                            }
                        }
                    }
                    continue;
                }
                let read = if take.next() == Some(&true) {
                    lines.take_line(&mut piece)
                } else {
                    lines
                        .next_line(&mut piece)
                        .map(|line| line.map(<[u8]>::to_vec))
                };
                match read {
                    Ok(Some(line)) => events.push(Event::Line(line)),
                    Ok(None) => break,
                    Err(_) => {
                        draining = Some(0);
                        if drain_budget == 0 {
                            events.push(Event::DrainBudgetExhausted(0));
                            return (events, lines.rest().to_vec());
                        }
                    }
                }
            }
        }
        (events, lines.rest().to_vec())
    }

    proptest! {
        #[test]
        fn each_read_and_drain_leaves_the_exact_unread_suffix(
            held in 0usize..12,
            room in 0usize..12,
            offered in proptest::collection::vec(prop_oneof![Just(b'\n'), any::<u8>()], 0..48),
            budget in 0usize..48,
            owned in any::<bool>(),
        ) {
            let max = held + room;
            let mut lines = Lines::new(max);
            let mut wire = std::vec![b'x'; held];
            wire.extend_from_slice(&offered);
            prop_assert_eq!(lines.next_line(&mut &wire[..held]), Ok(None));
            let mut input = offered.as_slice();
            let read = if owned {
                lines.take_line(&mut input)
            } else {
                lines.next_line(&mut input).map(|line| line.map(<[u8]>::to_vec))
            };

            let lf = wire.iter().position(|&byte| byte == b'\n');
            if let Some(end) = lf.filter(|&end| end <= max) {
                prop_assert_eq!(read.as_ref().map(|line| line.as_deref()), Ok(Some(&wire[..end])));
                prop_assert_eq!(input, &wire[end + 1..]);
                prop_assert!(lines.rest().is_empty());
            } else if wire.len() <= max {
                prop_assert_eq!(read, Ok(None));
                prop_assert!(input.is_empty());
                prop_assert_eq!(lines.rest(), wire.as_slice());
            } else {
                prop_assert_eq!(read, Err(LineTooLong { max }));
                prop_assert_eq!(lines.next_line(&mut input), Err(LineTooLong { max }));
                let tail = &wire[max + 1..];
                prop_assert_eq!(input, tail);
                let through_lf = lf.map(|i| i - max);
                let consumed = through_lf.unwrap_or(tail.len()).min(budget);
                let step = lines.drain_overlong(&mut input, budget);
                prop_assert_eq!(step.consumed(), consumed);
                prop_assert_eq!(step == Drain::Done { consumed }, through_lf == Some(consumed));
                prop_assert_eq!(input, &tail[consumed..]);
                prop_assert!(lines.rest().is_empty());
            }
        }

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

        #[test]
        fn pieces_never_change_overlong_resync_or_budget(
            bytes in proptest::collection::vec(prop_oneof![Just(b'\n'), any::<u8>()], 0..96),
            max in 0usize..8,
            budget in 0usize..16,
            size in 1usize..11,
            take in proptest::collection::vec(any::<bool>(), 1..16),
        ) {
            let whole = read_with_resync(max, budget, [&bytes[..]], &[false]);
            for modes in [&[false][..], &[true], &take] {
                let chunked = read_with_resync(max, budget, bytes.chunks(size), modes);
                prop_assert_eq!(&whole, &chunked);
            }
            prop_assert!(whole.1.len() <= max);
            for event in &whole.0 {
                match event {
                    Event::Line(line) => prop_assert!(line.len() <= max),
                    Event::OverlongDrained(n) | Event::DrainBudgetExhausted(n) => {
                        prop_assert!(*n <= budget);
                    }
                }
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
