use core::fmt;

use crate::{Formula, FormulaLimit, MAX_ATOM_BYTES, MAX_DEPTH};

/// Byte cap applied before scanning or allocating syntax.
///
/// A maximum-sized canonical formula needs at most 9,081 bytes.
pub const MAX_SOURCE_BYTES: usize = 16 * 1024;

/// Stable classifications for admission refusals.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParseErrorKind {
    /// The input exceeds [`MAX_SOURCE_BYTES`].
    SourceLimit,
    /// An identifier exceeds [`MAX_ATOM_BYTES`].
    AtomLimit,
    /// Parentheses and implication parsing exceed the nesting budget.
    NestingLimit,
    /// The constructed syntax exceeds a tree budget.
    FormulaLimit(FormulaLimit),
    /// An identifier or opening parenthesis was required.
    ExpectedProposition,
    /// A parenthesized proposition has no closing parenthesis.
    ExpectedClose,
    /// Non-whitespace input follows the complete proposition.
    TrailingInput,
}

/// A bounded diagnostic that never retains or echoes source text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParseError {
    kind: ParseErrorKind,
    offset: usize,
}

impl ParseError {
    /// The admission rule that refused the input.
    pub const fn kind(self) -> ParseErrorKind {
        self.kind
    }

    /// Byte position of refusal; end-of-input positions are permitted.
    pub const fn offset(self) -> usize {
        self.offset
    }
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} at byte {}", self.kind, self.offset)
    }
}

impl core::error::Error for ParseError {}

impl Formula {
    /// Parses identifiers, parentheses, and right-associative `==>`.
    ///
    /// Identifiers match `[A-Za-z][A-Za-z0-9_]*`; whitespace is ASCII space,
    /// tab, CR, or LF. Comments, Unicode symbols, and theory commands are refused.
    pub fn parse(source: &str) -> Result<Self, ParseError> {
        let mut parser = Parser { source, offset: 0 };
        if source.len() > MAX_SOURCE_BYTES {
            return Err(parser.error(ParseErrorKind::SourceLimit));
        }
        let formula = parser.proposition(0)?;
        parser.whitespace();
        if parser.offset != source.len() {
            return Err(parser.error(ParseErrorKind::TrailingInput));
        }
        Ok(formula)
    }
}

struct Parser<'a> {
    source: &'a str,
    offset: usize,
}

impl Parser<'_> {
    fn error(&self, kind: ParseErrorKind) -> ParseError {
        ParseError {
            kind,
            offset: self.offset,
        }
    }

    fn whitespace(&mut self) {
        while self
            .source
            .as_bytes()
            .get(self.offset)
            .is_some_and(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n'))
        {
            self.offset += 1;
        }
    }

    fn consume(&mut self, token: &str) -> bool {
        self.whitespace();
        if self.source[self.offset..].starts_with(token) {
            self.offset += token.len();
            true
        } else {
            false
        }
    }

    fn proposition(&mut self, nesting: usize) -> Result<Formula, ParseError> {
        // Canonical parentheses and right branches use at most two frames per level.
        if nesting >= 2 * MAX_DEPTH {
            return Err(self.error(ParseErrorKind::NestingLimit));
        }
        self.whitespace();
        let premise = if self.consume("(") {
            let inner = self.proposition(nesting + 1)?;
            if !self.consume(")") {
                return Err(self.error(ParseErrorKind::ExpectedClose));
            }
            inner
        } else {
            let start = self.offset;
            let bytes = self.source.as_bytes();
            if !bytes.get(start).is_some_and(u8::is_ascii_alphabetic) {
                return Err(self.error(ParseErrorKind::ExpectedProposition));
            }
            self.offset += 1;
            while bytes
                .get(self.offset)
                .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_')
            {
                self.offset += 1;
            }
            if self.offset - start > MAX_ATOM_BYTES {
                return Err(self.error(ParseErrorKind::AtomLimit));
            }
            Formula::atom(&self.source[start..self.offset])
        };
        if self.consume("==>") {
            let consequent = self.proposition(nesting + 1)?;
            premise
                .implies(&consequent)
                .map_err(|limit| self.error(ParseErrorKind::FormulaLimit(limit)))
        } else {
            Ok(premise)
        }
    }
}

impl fmt::Display for ParseErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SourceLimit => write!(f, "input exceeds {MAX_SOURCE_BYTES} bytes"),
            Self::AtomLimit => write!(f, "identifier exceeds {MAX_ATOM_BYTES} bytes"),
            Self::NestingLimit => f.write_str("nesting exceeds the budget"),
            Self::FormulaLimit(limit) => limit.fmt(f),
            Self::ExpectedProposition => f.write_str("expected an identifier or `(`"),
            Self::ExpectedClose => f.write_str("expected `)`"),
            Self::TrailingInput => f.write_str("input follows the complete proposition"),
        }
    }
}
