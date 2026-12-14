//! A total continuation over a record's empty case or its two endpoint entries.

use core::fmt;

use crate::boolean;

use super::{Position, Record, evaluate};

/// The nonempty body must have exactly two local Boolean inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScopeError;

impl fmt::Display for ScopeError {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        output.write_str("record continuation requires first and last entry slots")
    }
}

impl core::error::Error for ScopeError {}

/// An owned pure continuation with an explicit empty case.
///
/// The nonempty body's slots zero and one are the first and last entries of
/// the same record. Captures and the observed label belong to the record's
/// template; this body introduces no additional capture context or authority.
pub struct Continuation {
    empty: bool,
    nonempty: boolean::Quotation,
}

impl Continuation {
    /// Retain the exact checked body with its two local entry binders.
    ///
    /// # Errors
    /// Refuses any body arity other than two, including unused extra slots.
    pub fn new(empty: bool, nonempty: boolean::Quotation) -> Result<Self, ScopeError> {
        if nonempty.checked_bytes().term().arity() != 2 {
            return Err(ScopeError);
        }
        Ok(Self { empty, nonempty })
    }

    /// The result for an empty record.
    pub fn empty(&self) -> bool {
        self.empty
    }

    /// The retained source, lowering, and checked bytes for the nonempty case.
    pub fn nonempty(&self) -> &boolean::Quotation {
        &self.nonempty
    }

    /// Evaluate at most two entries, independently of the represented length.
    ///
    /// A singleton supplies the same entry to both binders. The record retains
    /// its witness, captures, and source; evaluation allocates no output vector.
    pub fn apply<W>(&self, record: &Record<'_, W>) -> bool {
        if record.length == 0 {
            return self.empty;
        }
        let first = evaluate(
            &record.body.expression,
            record.label,
            record.captures,
            Position {
                index: 0,
                length: record.length,
            },
        );
        let last = evaluate(
            &record.body.expression,
            record.label,
            record.captures,
            Position {
                index: record.length - 1,
                length: record.length,
            },
        );
        self.nonempty
            .checked_bytes()
            .term()
            .evaluate(first, &[last])
    }
}
