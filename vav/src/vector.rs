//! A finite code site over an immutable length-indexed Boolean capture.

use core::fmt;

use crate::boolean;

/// The vector does not inhabit the supplied length's fiber.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LengthError {
    /// Length supplied by the dependent prefix.
    pub expected: usize,
    /// Length of the supplied vector.
    pub actual: usize,
}

impl fmt::Display for LengthError {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            output,
            "vector length {} differs from captured length {}",
            self.actual, self.expected
        )
    }
}

impl core::error::Error for LengthError {}

/// An owned `(n, Vec(Bool, n))` environment.
///
/// Admission makes `n` recoverable from the vector. Immutable views preserve
/// that relation without storing a second length or copying any elements.
pub struct Environment {
    values: Vec<bool>,
}

impl Environment {
    /// Bind the vector to its actual preceding length without allocating.
    ///
    /// # Errors
    /// A length mismatch consumes the supplied vector.
    pub fn new(length: usize, values: Vec<bool>) -> Result<Self, LengthError> {
        if values.len() != length {
            return Err(LengthError {
                expected: length,
                actual: values.len(),
            });
        }
        Ok(Self { values })
    }

    /// The captured dependent index.
    pub fn len(&self) -> usize {
        self.values.len()
    }

    /// Whether the captured index admits no positions.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Every entry at the captured length, in order.
    pub fn values(&self) -> &[bool] {
        &self.values
    }
}

/// The body must have exactly one local Boolean input, the selected entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScopeError;

impl fmt::Display for ScopeError {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        output.write_str("vector code requires one selected-entry slot")
    }
}

impl core::error::Error for ScopeError {}

/// A checked finite site computing `body(values[index])`.
///
/// Its argument belongs to `Fin(n)` in the captured `(n, values)` environment,
/// including when the body ignores its entry. The site contains no authority.
pub struct Program {
    body: boolean::Quotation,
}

impl Program {
    /// Retain the exact source, lowering, and checked bytes of the body.
    ///
    /// # Errors
    /// Refuses every arity other than one, including unused extra slots.
    pub fn new(body: boolean::Quotation) -> Result<Self, ScopeError> {
        if body.checked_bytes().term().arity() != 1 {
            return Err(ScopeError);
        }
        Ok(Self { body })
    }

    /// The exact admitted body at this site.
    pub fn body(&self) -> &boolean::Quotation {
        &self.body
    }

    /// Fix this site's immutable environment without copying its vector.
    pub fn capture(self, environment: Environment) -> Captured {
        Captured {
            program: self,
            environment,
        }
    }
}

/// A finite site and its exact dependent environment.
pub struct Captured {
    program: Program,
    environment: Environment,
}

impl Captured {
    /// The source to which this environment is bound.
    pub fn source(&self) -> &Program {
        &self.program
    }

    /// The complete immutable captured prefix.
    pub fn environment(&self) -> &Environment {
        &self.environment
    }

    /// Apply at a position in this environment's captured length.
    ///
    /// An invalid position returns `None` before body evaluation. A valid
    /// application reads one entry and evaluates the bounded checked body.
    /// No vector is allocated or traversed.
    pub fn apply(&self, index: usize) -> Option<Application<'_>> {
        if index >= self.environment.values.len() {
            return None;
        }
        let input = self.environment.values[index];
        let value = self
            .program
            .body
            .checked_bytes()
            .term()
            .evaluate(input, &[]);
        Some(Application {
            captured: self,
            index,
            value,
        })
    }
}

/// A result tied to its actual source, captures, and bounded argument.
///
/// ```compile_fail
/// use vav::vector::{Application, Captured};
/// fn escape(captured: Captured) -> Application<'static> {
///     captured.apply(0).unwrap()
/// }
/// ```
pub struct Application<'a> {
    captured: &'a Captured,
    index: usize,
    value: bool,
}

impl<'a> Application<'a> {
    /// The exact source and complete environment used by this application.
    pub fn captured(&self) -> &'a Captured {
        self.captured
    }

    /// The actual argument, strictly below the captured length.
    pub fn index(&self) -> usize {
        self.index
    }

    /// The admitted body evaluated at that argument's captured entry.
    pub fn value(&self) -> bool {
        self.value
    }
}

/// A checked body bound to one vector field of a complete borrowed telescope.
///
/// The selected slice borrows the view's original storage, not the view itself.
/// Captures retain borrows of both the substitution and input owners.
///
/// ```compile_fail
/// use vav::telescope::{Environment, substitution::Substitution};
/// use vav::vector::{CapturedView, Program};
/// fn escape<'a, 't>(program: Program, map: &'a Substitution<'t, 't>,
///     input: Environment<'t>) -> CapturedView<'a, 't> {
///     program.capture_view(map.view(&input).unwrap(), 1).unwrap()
/// }
/// ```
pub struct CapturedView<'a, 't> {
    program: Program,
    environment: crate::telescope::substitution::View<'a, 't>,
    field: usize,
    entries: &'a [bool],
}

impl Program {
    /// Select a vector field while retaining the complete dependent environment.
    ///
    /// Returns `None` for an absent or non-vector field, consuming the program
    /// and view. Binding allocates nothing and does not traverse vector entries.
    pub fn capture_view<'a, 't>(
        self,
        environment: crate::telescope::substitution::View<'a, 't>,
        field: usize,
    ) -> Option<CapturedView<'a, 't>> {
        match environment.get(field) {
            Some(crate::telescope::Value::Vector(entries)) => Some(CapturedView {
                program: self,
                environment,
                field,
                entries,
            }),
            _ => None,
        }
    }
}

impl<'a, 't> CapturedView<'a, 't> {
    /// The exact checked source bound at this site.
    pub fn source(&self) -> &Program {
        &self.program
    }

    /// Every captured target field, including fields unused by the body.
    pub fn environment(&self) -> &crate::telescope::substitution::View<'a, 't> {
        &self.environment
    }

    /// The actual selected coordinate in the target telescope.
    pub fn field(&self) -> usize {
        self.field
    }

    /// Evaluate the checked body at this vector's actual bounded index.
    ///
    /// An invalid index returns `None` before evaluation. A valid application
    /// reads one entry without allocating or traversing the vector.
    pub fn apply(&self, index: usize) -> Option<ViewApplication<'_, 'a, 't>> {
        if index >= self.entries.len() {
            return None;
        }
        let input = self.entries[index];
        let value = self
            .program
            .body
            .checked_bytes()
            .term()
            .evaluate(input, &[]);
        Some(ViewApplication {
            captured: self,
            index,
            value,
        })
    }
}

/// A result retaining its complete site, selected field, and actual argument.
///
/// ```compile_fail
/// use vav::vector::{CapturedView, ViewApplication};
/// fn escape<'a, 't>(captured: CapturedView<'a, 't>) -> ViewApplication<'static, 'a, 't> {
///     captured.apply(0).unwrap()
/// }
/// ```
pub struct ViewApplication<'c, 'a, 't> {
    captured: &'c CapturedView<'a, 't>,
    index: usize,
    value: bool,
}

impl<'c, 'a, 't> ViewApplication<'c, 'a, 't> {
    /// The actual source and complete captures used for this result.
    pub fn captured(&self) -> &'c CapturedView<'a, 't> {
        self.captured
    }

    /// The actual index in the selected vector's length fiber.
    pub fn index(&self) -> usize {
        self.index
    }

    /// The selected source body evaluated at the captured entry.
    pub fn value(&self) -> bool {
        self.value
    }
}
