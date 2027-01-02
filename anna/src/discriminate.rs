//! Which formats could have written these bytes?
//!
//! A prefix includes a whole value. One format might already be whole while
//! another needs more bytes. Neither a match nor uniqueness implies that it is
//! safe to truncate a file. Check complete records and the [storage assumptions](crate::log).
//!
//! ```
//! use anna::binshape::BinShape;
//! use anna::discriminate::{classify, survivors, Format::*, Verdict};
//! use anna::shape::Shape;
//!
//! const OLD: BinShape = BinShape::literal(b"true!");
//! let old = Binary(&OLD);
//! let json = Json(&Shape::BOOL);
//! assert_eq!(classify(old, json, b"true"), Verdict::Ambiguous);
//! assert_eq!(classify(old, json, b"true!"), Verdict::OnlyFirst);
//! let formats = [old, json, Json(&Shape::COUNT)];
//! assert_eq!(survivors(&formats, b"f").collect::<Vec<_>>(), [1]);
//! ```

use crate::binshape::BinShape;
use crate::prefix::{self, Prefix};
use crate::shape::Shape;

pub use crate::horizon::{Horizon, WorkLimit, horizon, horizon_with_budget};
pub use crate::prefix::Verdict;

/// A borrowed format for one value.
#[derive(Clone, Copy, Debug)]
pub enum Format<'a> {
    /// A binary record, including any framing described by the shape.
    Binary(&'a BinShape),
    /// A compact JSON value.
    Json(&'a Shape),
}

impl Format<'_> {
    /// Whether at least one value starts with this byte.
    #[must_use]
    pub const fn starts_with(self, byte: u8) -> bool {
        match self {
            Self::Binary(shape) => shape.first_bytes()[byte as usize],
            Self::Json(shape) => shape.starts_with(byte),
        }
    }

    const fn first_bytes(self) -> [bool; 256] {
        match self {
            Self::Binary(shape) => shape.first_bytes(),
            Self::Json(shape) => shape.first_bytes(),
        }
    }

    /// Whether `bytes` are a whole value or a strict prefix of one.
    #[must_use]
    pub fn admits(self, bytes: &[u8]) -> bool {
        match self {
            Self::Binary(shape) => shape.recognize(bytes) != Prefix::Foreign,
            Self::Json(shape) => shape.admits(bytes),
        }
    }
}

/// Whether the empty prefix is the only prefix shared by both formats.
///
/// ```
/// use anna::binshape::BinShape;
/// use anna::discriminate::{separate_at_first_byte, Format::*};
/// use anna::shape::Shape;
///
/// const WAL: BinShape = BinShape::literal(b"WAL");
/// const { assert!(separate_at_first_byte(Binary(&WAL), Json(&Shape::BOOL))) };
/// ```
#[must_use]
pub const fn separate_at_first_byte(first: Format<'_>, second: Format<'_>) -> bool {
    crate::first::disjoint(&first.first_bytes(), &second.first_bytes())
}

/// Which of the two formats admit this prefix, including a whole value.
#[must_use]
pub fn classify(first: Format<'_>, second: Format<'_>, bytes: &[u8]) -> Verdict {
    prefix::partition(first.admits(bytes), second.admits(bytes))
}

/// Indices of all formats that admit this prefix, in input order, including duplicates.
pub fn survivors<'a>(
    formats: &'a [Format<'a>],
    bytes: &'a [u8],
) -> impl Iterator<Item = usize> + 'a {
    formats
        .iter()
        .enumerate()
        .filter_map(move |(i, format)| format.admits(bytes).then_some(i))
}
