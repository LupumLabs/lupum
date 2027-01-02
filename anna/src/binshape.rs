//! Bounded, prefix-free binary formats.
//!
//! Each field has a known width, carries its own length, or selects its layout with a tag.
//! A length counts bytes, including those still missing after a crash. Digests are opaque.
//! The caller still verifies their contents and decides what to repair.

use self::limits::{Limits, MAX_PATHS};
use self::summary::{ByteCount, Summary, Tags};
use crate::classes::Class;
use crate::prefix::{Prefix, Size};

pub(crate) mod emit;
mod limits;
mod scan;
mod summary;

pub use crate::wire::Word;
use crate::wire::{Kind, Length, Payload};

/// Which byte strings of a given length a field admits.
#[derive(Clone, Copy, Debug)]
pub enum Content {
    /// Any bytes.
    Bytes,
    /// Bytes below 128, including control characters.
    Ascii,
    /// A sequence of complete Unicode scalar values encoded as UTF-8.
    Utf8,
    /// Each byte belongs to this nonempty alphabet of at most 256 entries.
    Alphabet(&'static [u8]),
}

/// A binary value as written, with no implicit padding or terminator.
///
/// ```
/// use anna::binshape::{BinShape, Content, Word};
///
/// const EVENT: BinShape = BinShape::frame(Word::Be32, &BinShape::record(&[
///     BinShape::literal(b"V1"),
///     BinShape::flags(Word::Be16, 1),
///     BinShape::slice(Word::U8, Content::Utf8, 1, 80),
/// ]));
/// assert!(EVENT.is_whole(b"\0\0\0\x06V1\0\x01\x01a"));
/// assert!(EVENT.is_cut_short(b"\0\0\0\x06V1"));
/// assert!(!EVENT.is_cut_short(b"\0\0\0\x05")); // no room for the name
/// const { assert!(EVENT.shortest() == 10 && EVENT.longest() == 89) };
/// ```
///
/// Construct as a constant. Constructors reject sizes above `isize::MAX`, more than
/// 16 nested frames, 32 nested compound shapes, 256 combinations of tags, or 1024
/// nodes (counting each use of a shared shape). Reading child bounds rules out cycles.
///
/// ```compile_fail
/// use anna::binshape::{BinShape, Word};
/// static CYCLE: BinShape = BinShape::frame(Word::Be16, &CYCLE);
/// ```
#[derive(Clone, Copy, Debug)]
pub struct BinShape {
    kind: Kind<'static, BinShape>,
    size: Size,
    limits: Limits,
}

impl BinShape {
    const fn summary(&self) -> Summary {
        Summary {
            size: self.size,
            limits: self.limits,
        }
    }

    const fn assemble(kind: Kind<'static, BinShape>, summary: Summary) -> Self {
        Self {
            kind,
            size: summary.size,
            limits: summary.limits,
        }
    }

    /// Exactly these bytes, for instance a magic number or version.
    #[must_use]
    pub const fn literal(bytes: &'static [u8]) -> Self {
        Self::assemble(Kind::Literal(bytes), Summary::fixed(bytes.len()))
    }

    /// Exactly `count` arbitrary bytes.
    ///
    /// # Panics
    ///
    /// If this exceeds the [size limit](Self).
    #[must_use]
    pub const fn bytes(count: usize) -> Self {
        Self::assemble(Kind::Bytes, Summary::fixed(count))
    }

    /// An integer in the inclusive range `min..=max`.
    ///
    /// # Panics
    ///
    /// If the range is empty or exceeds the given width.
    #[must_use]
    pub const fn uint(word: Word, min: u64, max: u64) -> Self {
        Self::assemble(Kind::Uint(word, min, max), Summary::uint(word, min, max))
    }

    /// An integer with no bits set outside `allowed`.
    ///
    /// # Panics
    ///
    /// If the mask exceeds the given width.
    #[must_use]
    pub const fn flags(word: Word, allowed: u64) -> Self {
        Self::assemble(Kind::Flags(word, allowed), Summary::flags(word, allowed))
    }

    /// A byte count followed by that many bytes of `content`.
    ///
    /// # Panics
    ///
    /// If `min..=max` is empty, the length cannot encode `max`, the alphabet has
    /// fewer than one or more than 256 entries, or the [size limit](Self) is exceeded.
    #[must_use]
    pub const fn slice(word: Word, content: Content, min: usize, max: usize) -> Self {
        let count = ByteCount::new(word, min, max);
        let content = match content {
            Content::Bytes => Payload::Run(Class::ANY),
            Content::Ascii => Payload::Run(Class::ASCII),
            Content::Utf8 => Payload::Utf8,
            Content::Alphabet(bytes) => Payload::Run(Class::Set(bytes)),
        };
        let summary = count.summarize(content);
        Self::assemble(Kind::Counted(word, content), summary)
    }

    /// Each of these fields in order. No fields means the empty string.
    ///
    /// # Panics
    ///
    /// If any [shape limit](Self) is exceeded.
    #[must_use]
    pub const fn record(fields: &'static [Self]) -> Self {
        // Separate locals let the compiler keep the counters unpacked across fields.
        let Summary {
            mut size,
            mut limits,
        } = Summary::record();
        let mut i = 0;
        while i < fields.len() {
            Summary::add_field(&mut size, &mut limits, fields[i].summary());
            i += 1;
        }
        Self::assemble(Kind::Record(fields), Summary { size, limits })
    }

    /// One tag byte followed by its corresponding value. Use [`Self::bytes`]
    /// with zero bytes for a tag with no payload.
    ///
    /// # Panics
    ///
    /// If there are no tags, a tag repeats, or any [shape limit](Self) is exceeded.
    #[must_use]
    pub const fn tagged(cases: &'static [(u8, Self)]) -> Self {
        let mut tags = Tags::new();
        let mut i = 0;
        while i < cases.len() {
            let (tag, value) = &cases[i];
            tags.push(*tag, value.summary());
            i += 1;
        }
        Self::assemble(Kind::Tagged(cases), tags.finish())
    }

    /// The length of `payload` in bytes, then the payload.
    ///
    /// # Panics
    ///
    /// If the longest payload cannot be encoded or a [shape limit](Self) is exceeded.
    #[must_use]
    pub const fn frame(word: Word, payload: &'static Self) -> Self {
        Self::wrap(
            Length {
                word,
                complemented: false,
            },
            payload,
        )
    }

    /// Like [`Self::frame`], with the bitwise complement of the length
    /// between the length and the payload, in the same width and byte order.
    ///
    /// # Panics
    ///
    /// If the longest payload cannot be encoded or a [shape limit](Self) is exceeded.
    #[must_use]
    pub const fn complemented(word: Word, payload: &'static Self) -> Self {
        Self::wrap(
            Length {
                word,
                complemented: true,
            },
            payload,
        )
    }

    const fn wrap(length: Length, payload: &'static Self) -> Self {
        Self::assemble(Kind::Frame(length, payload), payload.summary().wrap(length))
    }

    /// Fewest bytes in a whole value, including tags and lengths.
    #[must_use]
    pub const fn shortest(&self) -> usize {
        self.size.min
    }

    /// Most bytes in a whole value, including tags and lengths.
    #[must_use]
    pub const fn longest(&self) -> usize {
        self.size.max
    }

    /// Whether these bytes are one complete value with nothing left over.
    #[must_use]
    pub fn is_whole(&self, bytes: &[u8]) -> bool {
        self.recognize(bytes) == Prefix::Whole
    }

    /// Whether appending some nonempty suffix could make exactly one whole value.
    /// A whole value never qualifies, even when it has length zero.
    #[must_use]
    pub fn is_cut_short(&self, bytes: &[u8]) -> bool {
        self.recognize(bytes) == Prefix::Cut
    }
}
