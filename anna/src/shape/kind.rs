//! One level of the JSON grammar, independent of static child traversal.

use crate::first::class;

#[derive(Clone, Copy, Debug)]
pub(super) enum Kind<'a, S, F> {
    /// No more characters than this.
    Text(usize),
    Hex(usize),
    Bool,
    Count,
    Int,
    /// At least one.
    Name(&'a [&'a str]),
    /// No more of them than this.
    List(usize, &'a S),
    /// No two of the same name.
    Record(&'a [F]),
    Nullable(&'a S),
    /// At least one.
    AnyOf(&'a [S]),
}

/// Only wrappers need to read the token classes of other shapes.
pub(super) enum Opening<'a, S> {
    Known(u8),
    Nullable(u8, &'a S),
    Alternatives(&'a [S]),
}

impl<'a, S, F> Kind<'a, S, F> {
    pub(super) const fn opening(self) -> Opening<'a, S> {
        Opening::Known(match self {
            Self::Text(_) | Self::Hex(_) | Self::Name(_) => class(b'"'),
            Self::Bool => class(b't'),
            Self::Count => class(b'0'),
            Self::Int => class(b'-') | class(b'0'),
            Self::List(..) => class(b'['),
            Self::Record(_) => class(b'{'),
            Self::Nullable(inner) => return Opening::Nullable(class(b'n'), inner),
            Self::AnyOf(variants) => return Opening::Alternatives(variants),
        })
    }
}
