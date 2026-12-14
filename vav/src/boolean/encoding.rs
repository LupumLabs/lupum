use std::{error::Error, fmt};

use super::{Program, Term, check};
use check::{EncodingError, EncodingErrorKind};

/// An immutable encoding checked against its retained lowering.
///
/// Construction checks structural correspondence. Agda proof checking is a
/// separate boundary. The original term must outlive this value.
pub struct Encoding<'term> {
    term: &'term Term,
    source: String,
}

/// Immutable bytes checked against the exact retained term and its scope.
///
/// Copying this view copies only shared borrows, without rerunning validation.
#[derive(Clone, Copy)]
pub struct CheckedBytes<'a> {
    term: &'a Term,
    bytes: &'a [u8],
}

impl<'a> CheckedBytes<'a> {
    /// Term whose constructors, literals, and resolved slots match these bytes.
    pub fn term(self) -> &'a Term {
        self.term
    }

    /// Exact candidate bytes, including accepted whitespace.
    pub fn as_bytes(self) -> &'a [u8] {
        self.bytes
    }
}

impl Encoding<'_> {
    /// The exact term against which these bytes were checked.
    pub fn term(&self) -> &Term {
        self.term
    }

    /// Checked indexed constructor syntax.
    pub fn as_str(&self) -> &str {
        &self.source
    }

    /// Borrow the checked subject without copying or validating its bytes again.
    pub fn checked_bytes(&self) -> CheckedBytes<'_> {
        CheckedBytes {
            term: self.term,
            bytes: self.source.as_bytes(),
        }
    }
}

/// An owned fresh source, its lowering, and an exact checked target encoding.
///
/// Quotation preserves the lowering, without recovering the original Rust
/// syntax. The bytes encode the target constructors, not the source expression.
/// Checked views borrow this owner; no syntax or bytes can be replaced in place.
///
/// ```compile_fail
/// use vav::boolean::{CheckedBytes, Quotation};
/// fn escape(quotation: Quotation) -> CheckedBytes<'static> {
///     quotation.checked_bytes()
/// }
/// ```
pub struct Quotation {
    source: Program,
    term: Term,
    bytes: Vec<u8>,
}

impl Quotation {
    /// Check supplied target bytes, then quote the admitted lowering.
    ///
    /// The source uses literals, parameters, and total conditionals. Its size
    /// and depth equal the retained target's; no Rust text is parsed here.
    /// Candidate allocation precedes this call. Physical allocation failure
    /// during quotation follows the allocator's behavior.
    ///
    /// # Errors
    /// Uses the existing byte limit and exact structural checker before
    /// allocating the fresh source. Refusal consumes both inputs.
    pub fn new(lowered: Term, bytes: Vec<u8>) -> Result<Self, EncodingError> {
        lowered.check_bytes(lowered.arity(), &bytes)?;
        let source = Program::quote(&lowered);
        Ok(Self {
            source,
            term: lowered,
            bytes,
        })
    }

    /// Fresh numbered source whose lowering is the retained target.
    pub fn source(&self) -> &Program {
        &self.source
    }

    pub(crate) fn into_source(self) -> Program {
        self.source
    }

    /// Borrow the exact retained term and accepted bytes without revalidation.
    pub fn checked_bytes(&self) -> CheckedBytes<'_> {
        CheckedBytes {
            term: &self.term,
            bytes: &self.bytes,
        }
    }
}

impl fmt::Display for EncodingError {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        let message = match self.kind() {
            EncodingErrorKind::ByteLimit => "encoding exceeds 256 KiB",
            EncodingErrorKind::Arity => "encoding arity differs from the lowering",
            EncodingErrorKind::Syntax => "unsupported indexed Boolean syntax",
            EncodingErrorKind::Constructor => "constructor differs from the lowering",
            EncodingErrorKind::Literal => "literal differs from the lowering",
            EncodingErrorKind::Parameter => "parameter differs from the resolved slot",
            EncodingErrorKind::TrailingInput => "trailing input after the indexed term",
        };
        write!(output, "{message} at byte {}", self.offset())
    }
}

impl Error for EncodingError {}

pub(super) fn check(
    term: &Term,
    arity: usize,
    source: String,
) -> Result<Encoding<'_>, EncodingError> {
    check_bytes(term, arity, source.as_bytes())?;
    Ok(Encoding { term, source })
}

pub(super) fn check_bytes<'a>(
    term: &'a Term,
    arity: usize,
    bytes: &'a [u8],
) -> Result<CheckedBytes<'a>, EncodingError> {
    check::validate(&term.body, term.arity, arity, bytes)?;
    Ok(CheckedBytes { term, bytes })
}

#[cfg(test)]
mod tests;
