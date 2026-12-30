//! Stateless coordinate conversion helpers between Unicode scalar offsets,
//! UTF-16 code-unit offsets, UTF-8 byte offsets, and 0-based LF `(line, column)` pairs.
//!
//! All helpers accept `&Text`, `&DurableText`, or `&Snapshot` (via `AsRef<Snapshot>`)
//! and walk visible scalars with O(1) auxiliary space. For very large documents edited
//! at high frequency, maintain an external line/UTF-16 index updated incrementally via
//! [`Text::receive_delta`](super::Text::receive_delta).

use super::Snapshot;

/// A 0-based line and column coordinate in Unicode scalars.
///
/// Lines are separated by LF (`'\n'`). A carriage return (`'\r'`) is counted as
/// an ordinary scalar on its line so coordinates stay identical across platforms.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LineCol {
    /// 0-based line index (number of preceding `'\n'` scalars).
    pub line: usize,
    /// 0-based Unicode scalar offset from the start of `line`.
    pub column: usize,
}

/// Why a coordinate conversion was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum CoordError {
    /// A Unicode scalar offset exceeded the document's visible scalar length.
    #[error("scalar offset {offset} exceeds text length {len}")]
    ScalarOutOfBounds {
        /// Provided scalar offset.
        offset: usize,
        /// Visible scalar length.
        len: usize,
    },
    /// A UTF-16 code-unit offset exceeded the document's UTF-16 length.
    #[error("UTF-16 offset {offset} exceeds text UTF-16 length {len}")]
    Utf16OutOfBounds {
        /// Provided UTF-16 code-unit offset.
        offset: usize,
        /// Total UTF-16 code-unit length.
        len: usize,
    },
    /// A UTF-16 offset landed on the trailing surrogate of an astral scalar.
    #[error("UTF-16 offset {offset} splits a surrogate pair")]
    InvalidUtf16Boundary {
        /// Provided UTF-16 code-unit offset.
        offset: usize,
    },
    /// A UTF-8 byte offset exceeded the document's UTF-8 byte length.
    #[error("UTF-8 byte offset {offset} exceeds text UTF-8 byte length {len}")]
    Utf8OutOfBounds {
        /// Provided UTF-8 byte offset.
        offset: usize,
        /// Total UTF-8 byte length.
        len: usize,
    },
    /// A UTF-8 byte offset landed inside a multi-byte scalar.
    #[error("UTF-8 byte offset {offset} is not a scalar boundary")]
    InvalidUtf8Boundary {
        /// Provided UTF-8 byte offset.
        offset: usize,
    },
    /// A line index exceeded the document's line count.
    #[error("line {line} is out of bounds for {lines} line(s)")]
    LineOutOfBounds {
        /// Provided 0-based line index.
        line: usize,
        /// Total number of lines (at least 1).
        lines: usize,
    },
    /// A column offset exceeded the scalar length of `line`.
    #[error("column {column} on line {line} exceeds line length {len}")]
    ColumnOutOfBounds {
        /// Provided 0-based line index.
        line: usize,
        /// Provided 0-based scalar column.
        column: usize,
        /// Scalar length of `line`, excluding any trailing `'\n'`.
        len: usize,
    },
}

impl CoordError {
    /// The name of the variant, which stays the same however the message changes.
    #[must_use]
    pub const fn code(&self) -> &'static str {
        match self {
            Self::ScalarOutOfBounds { .. } => "ScalarOutOfBounds",
            Self::Utf16OutOfBounds { .. } => "Utf16OutOfBounds",
            Self::InvalidUtf16Boundary { .. } => "InvalidUtf16Boundary",
            Self::Utf8OutOfBounds { .. } => "Utf8OutOfBounds",
            Self::InvalidUtf8Boundary { .. } => "InvalidUtf8Boundary",
            Self::LineOutOfBounds { .. } => "LineOutOfBounds",
            Self::ColumnOutOfBounds { .. } => "ColumnOutOfBounds",
        }
    }
}

/// Returns the total UTF-16 code-unit length of the visible text.
#[must_use]
pub fn utf16_len(text: impl AsRef<Snapshot>) -> usize {
    text.as_ref()
        .characters()
        .values()
        .copied()
        .map(char::len_utf16)
        .sum()
}

/// Returns the total UTF-8 byte length of the visible text.
#[must_use]
pub fn utf8_len(text: impl AsRef<Snapshot>) -> usize {
    text.as_ref()
        .characters()
        .values()
        .copied()
        .map(char::len_utf8)
        .sum()
}

/// Converts a Unicode scalar offset (`0..=len`) to a UTF-16 code-unit offset.
///
/// # Errors
///
/// Refuses an offset past the visible scalar length with [`CoordError::ScalarOutOfBounds`].
pub fn scalar_to_utf16(text: impl AsRef<Snapshot>, offset: usize) -> Result<usize, CoordError> {
    let snapshot = text.as_ref();
    let len = snapshot.sequence().order_len();
    if offset > len {
        return Err(CoordError::ScalarOutOfBounds { offset, len });
    }
    if offset == 0 {
        return Ok(0);
    }
    if offset == len {
        return Ok(utf16_len(snapshot));
    }
    Ok(snapshot
        .visible_chars()
        .take(offset)
        .map(char::len_utf16)
        .sum())
}

/// Converts a UTF-16 code-unit offset to a Unicode scalar offset.
///
/// # Errors
///
/// Refuses an offset landing inside a surrogate pair with
/// [`CoordError::InvalidUtf16Boundary`], or past the UTF-16 length with
/// [`CoordError::Utf16OutOfBounds`].
pub fn utf16_to_scalar(text: impl AsRef<Snapshot>, offset: usize) -> Result<usize, CoordError> {
    if offset == 0 {
        return Ok(0);
    }
    let snapshot = text.as_ref();
    let len = snapshot.sequence().order_len();
    if offset > len.saturating_mul(2) {
        return Err(CoordError::Utf16OutOfBounds {
            offset,
            len: utf16_len(snapshot),
        });
    }
    let mut utf16 = 0usize;
    for (scalar, ch) in snapshot.visible_chars().enumerate() {
        if utf16 == offset {
            return Ok(scalar);
        }
        let next = utf16 + ch.len_utf16();
        if offset < next {
            return Err(CoordError::InvalidUtf16Boundary { offset });
        }
        utf16 = next;
    }
    if utf16 == offset {
        Ok(len)
    } else {
        Err(CoordError::Utf16OutOfBounds { offset, len: utf16 })
    }
}

/// Converts a Unicode scalar offset (`0..=len`) to a UTF-8 byte offset.
///
/// # Errors
///
/// Refuses an offset past the visible scalar length with [`CoordError::ScalarOutOfBounds`].
pub fn scalar_to_utf8(text: impl AsRef<Snapshot>, offset: usize) -> Result<usize, CoordError> {
    let snapshot = text.as_ref();
    let len = snapshot.sequence().order_len();
    if offset > len {
        return Err(CoordError::ScalarOutOfBounds { offset, len });
    }
    if offset == 0 {
        return Ok(0);
    }
    if offset == len {
        return Ok(utf8_len(snapshot));
    }
    Ok(snapshot
        .visible_chars()
        .take(offset)
        .map(char::len_utf8)
        .sum())
}

/// Converts a UTF-8 byte offset to a Unicode scalar offset.
///
/// # Errors
///
/// Refuses an offset landing inside a multi-byte scalar with
/// [`CoordError::InvalidUtf8Boundary`], or past the UTF-8 length with
/// [`CoordError::Utf8OutOfBounds`].
pub fn utf8_to_scalar(text: impl AsRef<Snapshot>, offset: usize) -> Result<usize, CoordError> {
    if offset == 0 {
        return Ok(0);
    }
    let snapshot = text.as_ref();
    let len = snapshot.sequence().order_len();
    if offset > len.saturating_mul(4) {
        return Err(CoordError::Utf8OutOfBounds {
            offset,
            len: utf8_len(snapshot),
        });
    }
    let mut bytes = 0usize;
    for (scalar, ch) in snapshot.visible_chars().enumerate() {
        if bytes == offset {
            return Ok(scalar);
        }
        let next = bytes + ch.len_utf8();
        if offset < next {
            return Err(CoordError::InvalidUtf8Boundary { offset });
        }
        bytes = next;
    }
    if bytes == offset {
        Ok(len)
    } else {
        Err(CoordError::Utf8OutOfBounds { offset, len: bytes })
    }
}

/// Returns the number of LF-delimited lines (always at least `1`).
#[must_use]
pub fn line_count(text: impl AsRef<Snapshot>) -> usize {
    1 + text
        .as_ref()
        .characters()
        .values()
        .filter(|&&ch| ch == '\n')
        .count()
}

/// Converts a Unicode scalar offset (`0..=len`) to a 0-based LF [`LineCol`].
///
/// # Errors
///
/// Refuses an offset past the visible scalar length with [`CoordError::ScalarOutOfBounds`].
pub fn offset_to_line_col(
    text: impl AsRef<Snapshot>,
    offset: usize,
) -> Result<LineCol, CoordError> {
    let snapshot = text.as_ref();
    let len = snapshot.sequence().order_len();
    if offset > len {
        return Err(CoordError::ScalarOutOfBounds { offset, len });
    }
    if offset == 0 {
        return Ok(LineCol { line: 0, column: 0 });
    }
    let mut line = 0usize;
    let mut column = 0usize;
    for ch in snapshot.visible_chars().take(offset) {
        if ch == '\n' {
            line += 1;
            column = 0;
        } else {
            column += 1;
        }
    }
    Ok(LineCol { line, column })
}

/// Converts a 0-based LF [`LineCol`] to a Unicode scalar offset.
///
/// # Errors
///
/// Refuses a line index past the last line with [`CoordError::LineOutOfBounds`],
/// or a column past the scalar length of that line with
/// [`CoordError::ColumnOutOfBounds`].
pub fn line_col_to_offset(
    text: impl AsRef<Snapshot>,
    position: LineCol,
) -> Result<usize, CoordError> {
    if position.line == 0 && position.column == 0 {
        return Ok(0);
    }
    let snapshot = text.as_ref();
    let mut line = 0usize;
    let mut column = 0usize;
    for (scalar, ch) in snapshot.visible_chars().enumerate() {
        if line == position.line && column == position.column {
            return Ok(scalar);
        }
        if ch == '\n' {
            if line == position.line {
                return Err(CoordError::ColumnOutOfBounds {
                    line: position.line,
                    column: position.column,
                    len: column,
                });
            }
            line += 1;
            column = 0;
        } else {
            column += 1;
        }
    }
    if line == position.line {
        if column == position.column {
            Ok(snapshot.sequence().order_len())
        } else {
            Err(CoordError::ColumnOutOfBounds {
                line: position.line,
                column: position.column,
                len: column,
            })
        }
    } else {
        Err(CoordError::LineOutOfBounds {
            line: position.line,
            lines: line + 1,
        })
    }
}
