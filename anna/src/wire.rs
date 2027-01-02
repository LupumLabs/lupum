//! One level of the binary grammar. Children provide bounded path reads.

use crate::classes::Class;
use crate::paths::{self, Pass, Scan, branch};
use crate::prefix::{self, Read, Size, Stop, take};

/// Width and byte order of an unsigned integer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Word {
    /// One byte.
    U8,
    /// Two bytes, most significant first.
    Be16,
    /// Two bytes, least significant first.
    Le16,
    /// Four bytes, most significant first.
    Be32,
    /// Four bytes, least significant first.
    Le32,
    /// Eight bytes, most significant first.
    Be64,
    /// Eight bytes, least significant first.
    Le64,
}

impl Word {
    pub(crate) const fn width(self) -> usize {
        match self {
            Self::U8 => 1,
            Self::Be16 | Self::Le16 => 2,
            Self::Be32 | Self::Le32 => 4,
            Self::Be64 | Self::Le64 => 8,
        }
    }

    pub(crate) const fn max(self) -> u64 {
        u64::MAX >> (8 * (8 - self.width()))
    }

    pub(crate) const fn little(self) -> bool {
        matches!(self, Self::Le16 | Self::Le32 | Self::Le64)
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Kind<'a, S> {
    Literal(&'a [u8]),
    Bytes,
    Uint(Word, u64, u64),
    Flags(Word, u64),
    Counted(Word, Payload<'a>),
    Record(&'a [S]),
    Tagged(&'a [(u8, S)]),
    Frame(Length, &'a S),
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Length {
    pub(crate) word: Word,
    pub(crate) complemented: bool,
}

impl Length {
    pub(crate) const fn width(self) -> usize {
        self.word.width() * if self.complemented { 2 } else { 1 }
    }
}

/// A run permits independent bytes. Text instead constrains entire scalars.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Payload<'a> {
    Run(Class<'a>),
    Utf8,
}

impl Payload<'_> {
    fn accepts(self, bytes: &[u8], length: usize) -> bool {
        match self {
            Self::Utf8 => crate::utf8::accepts(bytes, length - bytes.len()),
            Self::Run(Class::ANY) => true,
            Self::Run(Class::ASCII) => crate::utf8::ascii_prefix(bytes) == bytes.len(),
            Self::Run(class) => all_in(class, bytes),
        }
    }
}

impl<S: Scan> Kind<'_, S> {
    pub(crate) fn size_on(self, size: Size, count: u32, path: u32) -> Result<Size, Stop> {
        if count == 1 {
            return Ok(size);
        }
        match self {
            Kind::Record(fields) => paths::record_size(fields, path),
            Kind::Tagged(cases) => {
                let (_, value, child) = branch(cases, path)?;
                Ok(Size::fixed(1).plus(value.size_on(child)?))
            }
            Kind::Frame(length, value) => {
                Ok(Size::fixed(length.width()).plus(value.size_on(path)?))
            }
            _ => Ok(size),
        }
    }

    /// The budget is a nonempty subinterval of the sizes on this path.
    pub(crate) fn scan(
        self,
        size: Size,
        count: u32,
        pass: Pass,
        path: u32,
        budget: Size,
        bytes: &[u8],
    ) -> Read {
        match self {
            Kind::Literal(expected) if matches!(pass, Pass::Verify) => {
                prefix::literal(expected, bytes)
            }
            Kind::Bytes | Kind::Literal(_) => take(budget.max, bytes),
            Kind::Uint(word, lo, hi) => prefix::uint(word.little(), word.width(), bytes, lo, hi),
            Kind::Flags(word, mask) => prefix::flags(word.little(), word.width(), bytes, mask),
            Kind::Counted(word, content) => {
                let size = budget.after(word.width());
                let len = prefix::length(word.little(), word.width(), false, bytes, size)?;
                let body = &bytes[word.width()..];
                if matches!(pass, Pass::Verify) && !content.accepts(prefix::leading(len, body), len)
                {
                    return Err(Stop::Foreign);
                }
                Ok(word.width() + take(len, body)?)
            }
            Kind::Record(fields) => paths::sequence(
                fields,
                pass,
                path,
                self.size_on(size, count, path)?,
                budget,
                bytes,
            ),
            Kind::Tagged(cases) => {
                let (tag, value, child) = branch(cases, path)?;
                prefix::literal(&[tag], bytes)?;
                Ok(1 + value.scan(pass, child, budget.after(1), &bytes[1..])?)
            }
            Kind::Frame(length, value) => {
                let len = length.read(bytes, budget.after(length.width()))?;
                Ok(length.width()
                    + value.scan(pass, path, Size::fixed(len), &bytes[length.width()..])?)
            }
        }
    }
}

impl Length {
    fn read(self, bytes: &[u8], size: Size) -> Read {
        prefix::length(
            self.word.little(),
            self.word.width(),
            self.complemented,
            bytes,
            size,
        )
    }
}

fn all_in(class: Class<'_>, bytes: &[u8]) -> bool {
    let mut i = 0;
    while i < bytes.len() {
        if !class.allows(bytes[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// A const first-byte walk only recurses for records and frames.
pub(crate) enum Follow<'a, S> {
    Done,
    Record(&'a [S]),
    Lengths(Word, &'a S),
}

impl Word {
    const fn mark_first(self, set: &mut [bool; 256], lo: u64, hi: u64) {
        crate::first::mark_first(set, self.little(), self.width(), lo, hi);
    }

    pub(crate) const fn mark_lengths(self, set: &mut [bool; 256], paths: &[Size]) {
        let mut i = 0;
        while i < paths.len() {
            self.mark_first(set, paths[i].min as u64, paths[i].max as u64);
            i += 1;
        }
    }
}

impl<'a, S> Kind<'a, S> {
    /// Start with an empty table. Only the returned child work remains.
    pub(crate) const fn mark_head(self, size: Size, set: &mut [bool; 256]) -> Follow<'a, S> {
        match self {
            Kind::Literal(s) => {
                if !s.is_empty() {
                    crate::first::mark(set, s[0]);
                }
            }
            Kind::Bytes => *set = [size.max != 0; 256],
            Kind::Uint(word, lo, hi) => word.mark_first(set, lo, hi),
            Kind::Flags(word, allowed) => {
                *set = crate::first::flags(word.little(), word.width(), allowed).table();
            }
            Kind::Counted(word, _) => {
                let payload = size.after(word.width());
                word.mark_first(set, payload.min as u64, payload.max as u64);
            }
            Kind::Frame(length, payload) => return Follow::Lengths(length.word, payload),
            Kind::Record(fields) => return Follow::Record(fields),
            Kind::Tagged(cases) => {
                let mut i = 0;
                while i < cases.len() {
                    crate::first::mark(set, cases[i].0);
                    i += 1;
                }
            }
        }
        Follow::Done
    }
}

/// Per-node work for the const size walk. A shared addend is
/// applied after every child has expanded its input block.
pub(crate) enum Expansion<'a, S> {
    Shared(Size),
    Record(&'a [S], paths::Product),
    Tagged(&'a [(u8, S)], Size),
    Frame(&'a S, Size),
}

impl<'a, S> Kind<'a, S> {
    pub(crate) const fn expansion(self, size: Size, inputs: usize) -> Expansion<'a, S> {
        match self {
            Self::Record(fields) => Expansion::Record(fields, paths::Product::new(inputs)),
            Self::Tagged(cases) => Expansion::Tagged(cases, Size::fixed(1)),
            Self::Frame(length, value) => Expansion::Frame(value, Size::fixed(length.width())),
            _ => Expansion::Shared(size),
        }
    }
}
