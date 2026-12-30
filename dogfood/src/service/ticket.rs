#[cfg(test)]
use crate::planted::{self, Bug};
use alloc::vec::Vec;
use core::{fmt, str::FromStr};

/// One departure from way 0: step `at` of a run took `way` of `ways`.
///
/// Always `1 <= way < ways`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Mark {
    pub(super) at: u32,
    pub(super) way: u32,
    pub(super) ways: u32,
}

impl Mark {
    /// The number of the step in its run, from 0.
    pub const fn at(self) -> u32 {
        self.at
    }

    /// The way taken.
    pub const fn way(self) -> u32 {
        self.way
    }

    /// How many ways the step offered, way 0 included.
    pub const fn ways(self) -> u32 {
        self.ways
    }
}

/// Writes `at.way/ways`.
impl fmt::Display for Mark {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{}/{}", self.at, self.way, self.ways)
    }
}

/// The path of one run: its marks, at ascending steps. Every other step took way 0.
///
/// Its text is `dogfood1:137.2/4,140.1/2#9f3c01ab`, or `dogfood1:` for the clean
/// world. The format is kept from version 0.1.0 on, and each ticket has one text.
///
/// The digits after `#` seal the path: they fold what every step up to the last mark
/// was, a pick or a fault, and of how many ways. From 0, each step makes the fold
/// `Seed::new(fold ^ (2 * ways + is_fault)).draw()`, and the seal is its high half.
/// It detects drift, and authenticates nothing. One edit it cannot see: a step added
/// right before a mark, of the same kind and ways, takes its place on the same path.
///
/// A ticket reproduces a break in the body it was cut from. A stale one says
/// [`Drift`](super::Failure::Drift), and is cut again or dropped; the lasting
/// regression test is the [`sweep`](super::sweep).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Ticket {
    pub(super) marks: Vec<Mark>,
    /// 0 without marks.
    pub(super) seal: u32,
}

impl Ticket {
    /// The marks, at ascending steps.
    pub const fn marks(&self) -> &[Mark] {
        self.marks.as_slice()
    }
}

const HEADER: &str = "dogfood1:";

impl fmt::Display for Ticket {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(HEADER)?;
        for (index, mark) in self.marks.iter().enumerate() {
            let comma = if index == 0 { "" } else { "," };
            write!(f, "{comma}{mark}")?;
        }
        if self.marks.is_empty() {
            return Ok(());
        }
        write!(f, "#{:08x}", self.seal)
    }
}

/// Why a text is no [`Ticket`].
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TicketError {
    /// The text does not start with `dogfood1:`.
    Header,
    /// Not `at.way/ways` in plain decimal numbers below 2^32, with
    /// `1 <= way < ways`, at a later step than the mark before.
    Mark {
        /// The first bad mark, counted from 0.
        index: usize,
    },
    /// The marks do not end in `#` and eight lowercase hex digits.
    Seal,
}

impl fmt::Display for TicketError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Header => write!(f, "a ticket starts with {HEADER}"),
            Self::Mark { index } => write!(
                f,
                "mark {index} is not at.way/ways with 1 <= way < ways, after the mark before"
            ),
            Self::Seal => f.write_str("the marks do not end in # and eight lowercase hex digits"),
        }
    }
}

impl core::error::Error for TicketError {}

/// The one plain text of each number; `u32::from_str` alone takes `+1` and `01` too.
fn number(text: &str) -> Option<u32> {
    let is_plain = text.bytes().all(|byte| byte.is_ascii_digit());
    let is_short = text == "0" || !text.starts_with('0');
    #[cfg(test)]
    let is_short = is_short || planted::is(Bug::TwoTexts);
    (is_plain && is_short).then(|| text.parse().ok())?
}

fn mark(text: &str) -> Option<Mark> {
    let (at, rest) = text.split_once('.')?;
    let (way, ways) = rest.split_once('/')?;
    let (at, way, ways) = (number(at)?, number(way)?, number(ways)?);
    (1 <= way && way < ways).then_some(Mark { at, way, ways })
}

fn seal(text: &str) -> Option<u32> {
    let is_plain = text
        .bytes()
        .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'));
    (is_plain && text.len() == 8).then(|| u32::from_str_radix(text, 16).ok())?
}

impl FromStr for Ticket {
    type Err = TicketError;

    /// Reads the seal, then the marks up to the first bad one. A mark takes five bytes of text or more, so
    /// memory is linear in the text.
    fn from_str(text: &str) -> Result<Self, TicketError> {
        let list = text.strip_prefix(HEADER).ok_or(TicketError::Header)?;
        let mut marks: Vec<Mark> = Vec::new();
        if list.is_empty() {
            return Ok(Self { marks, seal: 0 });
        }
        let (list, end) = list.split_once('#').ok_or(TicketError::Seal)?;
        let seal = seal(end).ok_or(TicketError::Seal)?;
        for (index, item) in list.split(',').enumerate() {
            let last = marks.last().map(|last| last.at);
            let next = mark(item).filter(|mark| last < Some(mark.at));
            marks.push(next.ok_or(TicketError::Mark { index })?);
        }
        Ok(Self { marks, seal })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::String;
    use core::fmt::Write;

    #[test]
    fn memory_is_linear_in_the_text() {
        let mut text = String::from(HEADER);
        for at in 0..50_000 {
            let comma = if at == 0 { "" } else { "," };
            write!(text, "{comma}{at}.1/2").unwrap();
        }
        text.push_str("#00000000");
        let ticket: Ticket = text.parse().unwrap();
        assert_eq!(ticket.marks.len(), 50_000);
        assert!(ticket.marks.capacity() * size_of::<Mark>() <= 6 * text.len());
    }
}
