use super::{agda, check::EncodingError, core, encoding};
use encoding::{CheckedBytes, Encoding};

/// A lowered Boolean term paired with its admitted parameter scope.
///
/// Construction retains an admitted or freshly quoted source. Its arity and
/// resolved parameter indices cannot be replaced independently.
pub struct Term {
    pub(super) arity: usize,
    pub(super) body: core::Term,
}

impl Term {
    pub(crate) fn as_literal(&self) -> Option<bool> {
        match &self.body {
            core::Term::Literal(value) => Some(*value),
            _ => None,
        }
    }

    pub(crate) fn as_parameter(&self) -> Option<usize> {
        match &self.body {
            core::Term::Parameter(index) => Some(*index),
            _ => None,
        }
    }

    pub(crate) fn evaluate(&self, head: bool, captures: &[bool]) -> bool {
        core::evaluate(&self.body, head, captures)
    }

    pub(crate) fn size(&self) -> Result<(usize, usize), ()> {
        core::size(&self.body)
    }

    pub(crate) fn visit_preorder<E>(
        &self,
        emit: &mut impl FnMut(Option<Result<bool, usize>>) -> Result<(), E>,
    ) -> Result<(), E> {
        fn walk<E>(
            term: &core::Term,
            emit: &mut impl FnMut(Option<Result<bool, usize>>) -> Result<(), E>,
        ) -> Result<(), E> {
            match term {
                core::Term::Literal(v) => emit(Some(Ok(*v))),
                core::Term::Parameter(i) => emit(Some(Err(*i))),
                core::Term::Choose(c, y, n) => {
                    emit(None)?;
                    walk(c, emit)?;
                    walk(y, emit)?;
                    walk(n, emit)
                }
            }
        }
        walk(&self.body, emit)
    }

    pub(super) fn lower(expression: &core::Expression, arity: usize) -> Self {
        Self {
            arity,
            body: core::lower(expression),
        }
    }

    /// Number of inputs, in declaration order.
    pub fn arity(&self) -> usize {
        self.arity
    }

    /// Checked lowered syntax node count.
    pub fn node_count(&self) -> Option<usize> {
        self.size().ok().map(|(nodes, _)| nodes)
    }

    /// Render and check indexed constructors at the retained arity.
    ///
    /// The text uses `lit`, `param`, `branch`, `fzero`, and `fsuc` from the
    /// packaged Agda modules. It contains no contract or imports.
    ///
    /// # Errors
    /// Refuses printer output that exceeds the byte limit or differs from this
    /// term under the independent structural checker.
    pub fn agda(&self) -> Result<Encoding<'_>, EncodingError> {
        self.check_agda(self.arity, agda::render(&self.body))
    }

    /// Check a candidate's arity and exact constructor, literal, and slot order.
    ///
    /// Only the printer's parenthesized constructors and ASCII whitespace are
    /// admitted. Recursion follows the retained tree, never candidate nesting.
    ///
    /// # Errors
    /// Refuses excessive bytes, differing arity, malformed syntax, and any
    /// structural mismatch, including extensionally equal replacements.
    pub fn check_agda(&self, arity: usize, source: String) -> Result<Encoding<'_>, EncodingError> {
        encoding::check(self, arity, source)
    }

    /// Check borrowed candidate bytes against this term's exact indexed syntax.
    ///
    /// # Errors
    /// Uses the same scope, byte, and structural checks as [`Self::check_agda`].
    pub fn check_bytes<'a>(
        &'a self,
        arity: usize,
        bytes: &'a [u8],
    ) -> Result<CheckedBytes<'a>, EncodingError> {
        encoding::check_bytes(self, arity, bytes)
    }

    /// Evaluate inputs in declaration order, without allocation.
    ///
    /// Zero-arity terms accept only an empty slice. Unused parameters still
    /// occupy their declared slots.
    ///
    /// # Errors
    /// Returns the expected and actual arities before evaluation on mismatch.
    pub fn apply(&self, inputs: &[bool]) -> Result<bool, ArityError> {
        if inputs.len() != self.arity {
            return Err(ArityError {
                expected: self.arity,
                actual: inputs.len(),
            });
        }
        if inputs.is_empty() {
            Ok(self.evaluate(false, inputs))
        } else {
            Ok(self.evaluate(inputs[0], &inputs[1..]))
        }
    }
}

/// The supplied Boolean inputs do not match the retained parameter scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArityError {
    /// Number of declared parameters, including unused ones.
    pub expected: usize,
    /// Number of supplied input values.
    pub actual: usize,
}

impl ::core::fmt::Display for ArityError {
    fn fmt(&self, output: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
        write!(
            output,
            "expected {} Boolean inputs, received {}",
            self.expected, self.actual
        )
    }
}

impl ::core::error::Error for ArityError {}
