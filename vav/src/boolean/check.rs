//! Structural matching against a retained lowering.

use super::core;

/// Maximum size of an indexed Boolean term encoding, in bytes.
pub const MAX_ENCODING_BYTES: usize = 256 * 1024;

/// The part of an encoding that failed validation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EncodingErrorKind {
    /// The candidate exceeds [`MAX_ENCODING_BYTES`].
    ByteLimit,
    /// The declared arity differs from the retained term's scope.
    Arity,
    /// The candidate contains malformed or unclassified syntax.
    Syntax,
    /// A constructor differs from the retained term.
    Constructor,
    /// A Boolean literal differs from the retained value.
    Literal,
    /// A parameter index differs from the resolved slot.
    Parameter,
    /// Non-whitespace input follows the complete term.
    TrailingInput,
}

/// A bounded diagnostic containing no candidate text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EncodingError {
    kind: EncodingErrorKind,
    offset: usize,
}

impl EncodingError {
    /// The failed encoding invariant.
    pub fn kind(self) -> EncodingErrorKind {
        self.kind
    }

    /// Byte offset of the refusal; zero for size or declared-arity errors.
    pub fn offset(self) -> usize {
        self.offset
    }

    fn new(kind: EncodingErrorKind, offset: usize) -> Self {
        Self { kind, offset }
    }
}

pub(super) fn validate(
    term: &core::Term,
    expected_arity: usize,
    arity: usize,
    bytes: &[u8],
) -> Result<(), EncodingError> {
    if bytes.len() > MAX_ENCODING_BYTES {
        return Err(EncodingError::new(EncodingErrorKind::ByteLimit, 0));
    }
    if arity != expected_arity {
        return Err(EncodingError::new(EncodingErrorKind::Arity, 0));
    }
    let mut cursor = Cursor { bytes, offset: 0 };
    cursor.term(term)?;
    cursor.whitespace();
    if cursor.offset != bytes.len() {
        return Err(EncodingError::new(
            EncodingErrorKind::TrailingInput,
            cursor.offset,
        ));
    }
    Ok(())
}

struct Cursor<'a> {
    bytes: &'a [u8],
    offset: usize,
}

impl Cursor<'_> {
    fn whitespace(&mut self) {
        while self.offset < self.bytes.len() && whitespace(self.bytes[self.offset]) {
            self.offset += 1;
        }
    }

    fn expect(&mut self, expected: &[u8], kind: EncodingErrorKind) -> Result<(), EncodingError> {
        let previous = self.offset;
        self.whitespace();
        let start = self.offset;
        let closing = expected.len() == 1 && expected[0] == b')';
        if start == previous && start != 0 && self.bytes[start - 1] != b'(' && !closing {
            return Err(EncodingError::new(EncodingErrorKind::Syntax, start));
        }
        match self.bytes.get(start) {
            Some(b'(' | b')') => self.offset += 1,
            Some(byte) if b'a' <= *byte && *byte <= b'z' => {
                while self.offset < self.bytes.len()
                    && b'a' <= self.bytes[self.offset]
                    && self.bytes[self.offset] <= b'z'
                {
                    self.offset += 1;
                }
            }
            _ => return Err(EncodingError::new(EncodingErrorKind::Syntax, start)),
        }
        if &self.bytes[start..self.offset] != expected {
            return Err(EncodingError::new(kind, start));
        }
        Ok(())
    }

    // Aeneas requires fallible loops to return their result after the loop.
    fn index(&mut self, index: usize) -> Result<(), EncodingError> {
        use EncodingErrorKind::Parameter;

        let mut remaining = index;
        let mut result = Ok(());
        while remaining > 0 && result.is_ok() {
            result = match self.expect(b"(", Parameter) {
                Ok(()) => self.expect(b"fsuc", Parameter),
                Err(error) => Err(error),
            };
            remaining -= 1;
        }
        result?;
        self.expect(b"fzero", Parameter)?;
        remaining = index;
        while remaining > 0 && result.is_ok() {
            result = self.expect(b")", Parameter);
            remaining -= 1;
        }
        result
    }

    // Recursion follows the admitted tree, never a candidate-controlled tree.
    fn term(&mut self, expected: &core::Term) -> Result<(), EncodingError> {
        use EncodingErrorKind::{Constructor, Literal, Syntax};

        self.expect(b"(", Syntax)?;
        match expected {
            core::Term::Literal(value) => {
                self.expect(b"lit", Constructor)?;
                self.expect(if *value { b"true" } else { b"false" }, Literal)?;
            }
            core::Term::Parameter(index) => {
                self.expect(b"param", Constructor)?;
                self.index(*index)?;
            }
            core::Term::Choose(condition, yes, no) => {
                self.expect(b"branch", Constructor)?;
                self.term(condition)?;
                self.term(yes)?;
                self.term(no)?;
            }
        }
        self.expect(b")", Syntax)
    }
}

fn whitespace(byte: u8) -> bool {
    byte == b' ' || byte == b'\n' || byte == b'\r' || byte == b'\t'
}
