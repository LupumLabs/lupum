//! Lossless outer tokens for a fixed, bounded Isar text profile.
//!
//! The lexer and restricted statement parser do not check proofs. The profile
//! uses ASCII identifiers, symbolic identifiers, quoted strings, encoded
//! cartouches (`\<open>...\<close>`), informal comments, and ASCII whitespace.
//! Embedded text remains opaque. Isabelle symbols are preserved in that text;
//! editor Unicode abbreviations are not expanded. Numbers, qualified names,
//! schematic variables, type variables, and control antiquotations are excluded.
//!
//! An obligation can retain a native proof body verbatim after its header.
//! Isabelle owns that body's grammar; the restrictions above apply to lexed
//! headers, not to native proof syntax. Admission does not establish truth.
//!
//! Keyword classification is fixed by [`COMMANDS`] and [`KEYWORDS`], not by a
//! loaded Isabelle theory. Rust token streams and hygienic Rust bindings belong
//! to the separate `frontend` boundary.

mod obligation;
mod statement;

pub use obligation::{Obligation, parse_obligation};
pub use statement::{Expected, Statement, StatementError, parse_statement};

use alloc::{borrow::Cow, vec::Vec};
use core::{fmt, ops::Range};

/// Commands recognized by this lexical profile, without their command semantics.
pub const COMMANDS: &[&str] = &["definition", "lemma", "theorem", "term"];
/// Minor keywords of this profile. Longer identifiers and symbols win.
pub const KEYWORDS: &[&str] = &["where", "::", ":", "=", "(", ")"];
/// Byte cap checked before token allocation.
pub const MAX_SOURCE_BYTES: usize = 16 * 1024;
/// Token cap, including whitespace and comments.
pub const MAX_TOKENS: usize = 4096;
/// Maximum nesting of a comment or cartouche, including its outer delimiter.
pub const MAX_NESTING: usize = 64;

/// Lexical classes, independent of any elaborated context.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A member of [`COMMANDS`].
    Command,
    /// A member of [`KEYWORDS`].
    Keyword,
    /// `[A-Za-z][A-Za-z0-9_']*`.
    Ident,
    /// An ASCII symbolic identifier, except schematic-variable prefixes.
    SymIdent,
    /// Double-quoted text with Isabelle escapes.
    String,
    /// Backquoted text with Isabelle escapes.
    AltString,
    /// Nested encoded cartouches with only the outer delimiters removed.
    Cartouche,
    /// Nested `(* ... *)` comments with only the outer delimiters removed.
    Comment,
    /// ASCII blanks, ending at the first newline if present.
    Space,
}

/// A token retains original UTF-8 bytes and independently decoded content.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token<'a> {
    kind: Kind,
    raw: &'a str,
    start: usize,
    content: Cow<'a, [u8]>,
}

impl Token<'_> {
    /// Classification within the fixed profile.
    pub const fn kind(&self) -> Kind {
        self.kind
    }

    /// Exact source spelling, including delimiters and escapes.
    pub const fn raw(&self) -> &str {
        self.raw
    }

    /// Half-open UTF-8 byte range in the original source, not Isabelle symbol offsets.
    pub fn range(&self) -> Range<usize> {
        self.start..self.start + self.raw.len()
    }

    /// Content bytes. Decimal string escapes may produce non-UTF-8 bytes.
    pub fn content(&self) -> &[u8] {
        &self.content
    }
}

/// Refusal classifications. Unsupported syntax may be legal in full Isabelle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    /// Source exceeds [`MAX_SOURCE_BYTES`].
    SourceLimit,
    /// Tokens exceed [`MAX_TOKENS`].
    TokenLimit,
    /// A comment or cartouche exceeds [`MAX_NESTING`].
    NestingLimit,
    /// A lexical form lies outside this profile.
    Unsupported,
    /// Source contains a control byte other than ASCII whitespace.
    ControlCharacter,
    /// A delimited token reaches end of input.
    Unclosed,
    /// A quoted string contains an invalid Isabelle escape.
    Escape,
}

/// A bounded diagnostic that does not retain or echo source text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Error {
    kind: ErrorKind,
    offset: usize,
}

impl Error {
    /// Reason for refusal.
    pub const fn kind(self) -> ErrorKind {
        self.kind
    }

    /// Original UTF-8 byte offset, possibly end of input.
    pub const fn offset(self) -> usize {
        self.offset
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} at byte {}", self.kind, self.offset)
    }
}

impl core::error::Error for Error {}

/// Tokenize the complete text, preserving comments and whitespace.
///
/// Allocation and work are bounded by the source and token caps; nesting is
/// scanned iteratively. Source spelling is retained; content normalizes CR and
/// CRLF to LF, as Isabelle does. No Rust-name resolution occurs.
///
/// # Errors
/// Refuses unsupported or malformed input and exhausted bounds. No partial
/// token sequence is returned.
pub fn lex(source: &str) -> Result<Vec<Token<'_>>, Error> {
    validate_source(source)?;
    let mut scanner = Scanner { source, offset: 0 };
    let mut tokens = Vec::new();
    while scanner.offset < source.len() {
        if tokens.len() == MAX_TOKENS {
            return Err(scanner.error(ErrorKind::TokenLimit));
        }
        tokens.push(scanner.token()?);
    }
    Ok(tokens)
}

fn validate_source(source: &str) -> Result<(), Error> {
    if source.len() > MAX_SOURCE_BYTES {
        return Err(Error {
            kind: ErrorKind::SourceLimit,
            offset: 0,
        });
    }
    if let Some(offset) = source
        .bytes()
        .position(|b| b.is_ascii_control() && !blank(b))
    {
        return Err(Error {
            kind: ErrorKind::ControlCharacter,
            offset,
        });
    }
    Ok(())
}

fn blank(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\r' | 11 | 12)
}

fn letter_tail(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'_' | b'\'')
}

fn symbolic(b: u8) -> bool {
    b"!#$%&*+-/<=>?@^_|~".contains(&b)
}

struct Scanner<'a> {
    source: &'a str,
    offset: usize,
}

impl<'a> Scanner<'a> {
    fn error(&self, kind: ErrorKind) -> Error {
        Error {
            kind,
            offset: self.offset,
        }
    }

    fn rest(&self) -> &'a str {
        &self.source[self.offset..]
    }

    fn token(&mut self) -> Result<Token<'a>, Error> {
        let start = self.offset;
        let rest = self.rest();
        let first = rest.as_bytes()[0];
        let (kind, content) = if matches!(first, b'"' | b'`') {
            let kind = if first == b'"' {
                Kind::String
            } else {
                Kind::AltString
            };
            (kind, self.string(first)?)
        } else if rest.starts_with("(*") {
            (Kind::Comment, self.nested("(*", "*)")?)
        } else if rest.starts_with("\\<open>") {
            (Kind::Cartouche, self.nested("\\<open>", "\\<close>")?)
        } else {
            let kind = if blank(first) {
                while self.offset < self.source.len() && blank(self.source.as_bytes()[self.offset])
                {
                    let b = self.source.as_bytes()[self.offset];
                    self.offset += 1;
                    if b == b'\r' {
                        if self.source.as_bytes().get(self.offset) == Some(&b'\n') {
                            self.offset += 1;
                        }
                        break;
                    }
                    if b == b'\n' {
                        break;
                    }
                }
                Kind::Space
            } else if first.is_ascii_alphabetic() {
                self.offset += rest.bytes().take_while(|b| letter_tail(*b)).count();
                Kind::Ident
            } else if symbolic(first) {
                // A leading '?' may begin Isabelle's longer schematic-variable token.
                if first == b'?'
                    && rest
                        .as_bytes()
                        .get(1)
                        .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'\'')
                {
                    return Err(self.error(ErrorKind::Unsupported));
                }
                self.offset += rest.bytes().take_while(|b| symbolic(*b)).count();
                Kind::SymIdent
            } else if rest.starts_with("::") {
                self.offset += 2;
                Kind::Keyword
            } else if matches!(first, b':' | b'(' | b')') {
                self.offset += 1;
                Kind::Keyword
            } else {
                return Err(self.error(ErrorKind::Unsupported));
            };
            let raw = &self.source[start..self.offset];
            let kind = if COMMANDS.contains(&raw) {
                Kind::Command
            } else if KEYWORDS.contains(&raw) {
                Kind::Keyword
            } else {
                kind
            };
            (kind, normalized(raw))
        };
        Ok(Token {
            kind,
            raw: &self.source[start..self.offset],
            start,
            content,
        })
    }

    fn nested(&mut self, open: &str, close: &str) -> Result<Cow<'a, [u8]>, Error> {
        self.offset += open.len();
        let start = self.offset;
        let mut depth = 1;
        while !self.rest().is_empty() {
            if self.rest().starts_with(open) {
                if depth == MAX_NESTING {
                    return Err(self.error(ErrorKind::NestingLimit));
                }
                depth += 1;
                self.offset += open.len();
            } else if self.rest().starts_with(close) {
                depth -= 1;
                let end = self.offset;
                self.offset += close.len();
                if depth == 0 {
                    return Ok(normalized(&self.source[start..end]));
                }
            } else {
                self.offset += symbol(self.rest()).len();
            }
        }
        Err(self.error(ErrorKind::Unclosed))
    }

    fn string(&mut self, quote: u8) -> Result<Cow<'a, [u8]>, Error> {
        self.offset += 1;
        let mut content = Vec::new();
        while !self.rest().is_empty() {
            let next = symbol(self.rest());
            if next.as_bytes() == [quote] {
                self.offset += 1;
                return Ok(Cow::Owned(content));
            }
            if next != "\\" {
                content.extend_from_slice(if next.starts_with('\r') {
                    b"\n"
                } else {
                    next.as_bytes()
                });
                self.offset += next.len();
                continue;
            }
            self.offset += 1;
            let escaped = symbol(self.rest());
            if escaped == "\\" || escaped.as_bytes() == [quote] {
                content.extend_from_slice(escaped.as_bytes());
                self.offset += 1;
            } else {
                let Some(digits) = self.rest().as_bytes().get(..3) else {
                    return Err(self.error(ErrorKind::Escape));
                };
                if !digits.iter().all(u8::is_ascii_digit) {
                    return Err(self.error(ErrorKind::Escape));
                }
                let value = digits
                    .iter()
                    .fold(0_u16, |n, b| 10 * n + u16::from(b - b'0'));
                let Ok(value) = u8::try_from(value) else {
                    return Err(self.error(ErrorKind::Escape));
                };
                content.push(value);
                self.offset += 3;
            }
        }
        Err(self.error(ErrorKind::Unclosed))
    }
}

/// Byte ranges of ASCII identifiers in opaque embedded text, such as a proposition.
///
/// Identifiers are lexed as [`Kind::Ident`], outside `\<...>` symbols. A run
/// led by a digit or `'` is a numeral or type variable and is skipped. Isabelle's
/// inner syntax can join runs that this scan separates, through letter symbols,
/// subscripts or qualified names. Use it only to refuse; it admits nothing.
#[cfg(feature = "frontend")]
pub(crate) fn identifiers(text: &str) -> impl Iterator<Item = Range<usize>> {
    let mut offset = 0;
    core::iter::from_fn(move || {
        while let Some(&first) = text.as_bytes().get(offset) {
            let start = offset;
            // Outside an identifier, `_` is symbolic, as in `lex`.
            if first.is_ascii_alphanumeric() || first == b'\'' {
                offset += text[start..]
                    .bytes()
                    .take_while(|b| letter_tail(*b))
                    .count();
                if first.is_ascii_alphabetic() {
                    return Some(start..offset);
                }
            } else {
                offset += symbol(&text[start..]).len();
            }
        }
        None
    })
}

// Isabelle symbol boundaries precede string escape processing.
fn symbol(source: &str) -> &str {
    if source.starts_with("\r\n") {
        return &source[..2];
    }
    if source.starts_with("\\<") {
        let bytes = source.as_bytes();
        let mut end = 2;
        if bytes.get(end) == Some(&b'^') {
            end += 1;
        }
        if bytes.get(end).is_some_and(u8::is_ascii_alphabetic) {
            while bytes.get(end).is_some_and(|b| letter_tail(*b)) {
                end += 1;
            }
        }
        if bytes.get(end) == Some(&b'>') {
            end += 1;
        }
        return &source[..end];
    }
    &source[..source.chars().next().map_or(0, char::len_utf8)]
}

fn normalized(source: &str) -> Cow<'_, [u8]> {
    if !source.contains('\r') {
        return Cow::Borrowed(source.as_bytes());
    }
    let mut content = Vec::with_capacity(source.len());
    let mut bytes = source.bytes().peekable();
    while let Some(b) = bytes.next() {
        if b == b'\r' {
            if bytes.peek() == Some(&b'\n') {
                bytes.next();
            }
            content.push(b'\n');
        } else {
            content.push(b);
        }
    }
    Cow::Owned(content)
}

impl fmt::Display for ErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SourceLimit => write!(f, "source exceeds {MAX_SOURCE_BYTES} bytes"),
            Self::TokenLimit => write!(f, "source exceeds {MAX_TOKENS} tokens"),
            Self::NestingLimit => write!(f, "comment or cartouche nesting exceeds {MAX_NESTING}"),
            Self::Unsupported => f.write_str("unsupported lexical form"),
            Self::ControlCharacter => f.write_str("control character in source"),
            Self::Unclosed => f.write_str("unclosed token"),
            Self::Escape => f.write_str("invalid string escape"),
        }
    }
}
