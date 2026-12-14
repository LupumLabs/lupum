//! A bounded statement envelope with an optional native Isabelle proof body.

use super::{
    ErrorKind, Expected, Kind, MAX_TOKENS, Scanner, Statement, StatementError, parse_statement,
    validate_source,
};

/// Source supplied for checking, without claiming that its proof is valid.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Obligation<'a> {
    statement: Statement<'a>,
    proof: Option<&'a str>,
}

impl<'a> Obligation<'a> {
    /// Parsed header, ending at the embedded proposition.
    pub const fn statement(&self) -> &Statement<'a> {
        &self.statement
    }

    /// Original proof bytes, including leading whitespace and comments.
    pub const fn proof(&self) -> Option<&'a str> {
        self.proof
    }
}

/// Parse a named header and retain an optional `proof` or `by` body verbatim.
///
/// The body belongs to Isabelle's parser. Acceptance checks the total byte and
/// control-character bounds plus the header profile, not proof syntax or truth.
/// Header-only callers retain [`parse_statement`]'s stricter lexical contract.
///
/// # Errors
/// Refuses invalid headers, resource limits, and unsupported body openers.
pub fn parse_obligation(source: &str) -> Result<Obligation<'_>, StatementError> {
    validate_source(source).map_err(StatementError::Lexical)?;
    let mut scanner = Scanner { source, offset: 0 };
    let mut count = 0;
    let mut significant = 0;
    while scanner.offset < source.len() && significant < 4 {
        if count == MAX_TOKENS {
            return Err(StatementError::Lexical(
                scanner.error(ErrorKind::TokenLimit),
            ));
        }
        let token = scanner.token().map_err(StatementError::Lexical)?;
        count += 1;
        if !matches!(token.kind(), Kind::Space | Kind::Comment) {
            significant += 1;
        }
    }
    let statement = parse_statement(&source[..scanner.offset])?;
    let end = scanner.offset;
    while scanner.offset < source.len() {
        if count == MAX_TOKENS {
            return Err(StatementError::Lexical(
                scanner.error(ErrorKind::TokenLimit),
            ));
        }
        let token = scanner.token().map_err(StatementError::Lexical)?;
        count += 1;
        if matches!(token.kind(), Kind::Space | Kind::Comment) {
            continue;
        }
        if token.kind() != Kind::Ident || !matches!(token.raw(), "proof" | "by") {
            return Err(StatementError::Expected {
                expected: Expected::Proof,
                offset: token.range().start,
            });
        }
        return Ok(Obligation {
            statement,
            proof: Some(&source[end..]),
        });
    }
    Ok(Obligation {
        statement,
        proof: None,
    })
}
