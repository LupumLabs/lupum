//! Finite owned sequences with one pure first argument and ordered record tails.
//!
//! Admission checks every tail, even behind a stopping operation. Each tail
//! reads only its immediate producer's actual return and the shared captures.
//! Plans and captures contain no store token or execution capability.

use super::{Operation, Pure, continuation::TailView};
use crate::record::{self, continuation::Continuation};
use core::fmt;

/// The first invocation, before a returned snapshot is available.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct First {
    /// The operation to invoke.
    pub operation: Operation,
    /// A literal or coordinate in the immutable input context.
    pub argument: Pure,
}

/// An admitted record template and closed consumer selecting one later argument.
pub struct Tail {
    operation: Operation,
    template: record::Program,
    consumer: Continuation,
}

impl Tail {
    /// Retain the exact existing checked components. Shared scope is checked by admission.
    pub fn new(operation: Operation, template: record::Program, consumer: Continuation) -> Self {
        Self {
            operation,
            template,
            consumer,
        }
    }

    /// The operation selected after the preceding successful invocation.
    pub fn operation(&self) -> Operation {
        self.operation
    }

    /// The exact retained record template.
    pub fn template(&self) -> &record::Program {
        &self.template
    }

    /// The exact retained closed consumer.
    pub fn consumer(&self) -> &Continuation {
        &self.consumer
    }
}

/// Submitted syntax, retained without rewriting on successful admission.
pub struct Source {
    /// Immutable Boolean inputs, at most eight.
    pub parameters: u8,
    /// The invocation that requires no returned snapshot.
    pub first: First,
    /// Ordered continuations, each reading its immediately preceding return.
    pub tails: Vec<Tail>,
}

/// A source formation error before any runtime authority is supplied.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdmissionError {
    /// Adding the first invocation overflows the machine count.
    InvocationOverflow,
    /// The complete source exceeds the caller's explicit invocation bound.
    InvocationLimit {
        /// Invocations required by the source.
        required: usize,
        /// Invocations permitted by the caller.
        limit: usize,
    },
    /// The pure context exceeds the existing eight-input fragment.
    Parameters(u8),
    /// The first argument names an unavailable coordinate.
    Parameter(u8),
    /// A tail template has a different immutable context.
    TailCaptures {
        /// Zero-based invocation index; the first tail is stage one.
        stage: usize,
        /// Inputs declared by the whole source.
        expected: usize,
        /// Captures required by this template.
        actual: usize,
    },
}

fn invocation_count(tails: usize, limit: usize) -> Result<usize, AdmissionError> {
    let count = match tails.checked_add(1) {
        Some(count) => count,
        None => return Err(AdmissionError::InvocationOverflow),
    };
    if count > limit {
        Err(AdmissionError::InvocationLimit {
            required: count,
            limit,
        })
    } else {
        Ok(count)
    }
}

/// Admission refusal retaining the complete submitted source for correction.
pub struct AdmissionFailure {
    error: AdmissionError,
    source: Source,
}

impl AdmissionFailure {
    /// The formation error, with its original precedence and coordinates.
    pub fn error(&self) -> AdmissionError {
        self.error
    }

    /// Recover every submitted source component.
    pub fn into_parts(self) -> (AdmissionError, Source) {
        (self.error, self.source)
    }
}

/// A complete admitted finite source. Its components cannot be replaced independently.
pub struct Program {
    source: Source,
}

impl Program {
    /// Check the count, first scope and every tail against one shared context.
    ///
    /// The caller chooses the invocation bound. A tail reserves its template's
    /// readout slot, so tail-bearing sources inherit the seven-capture limit.
    /// A source with no tails can use all eight pure inputs.
    ///
    /// # Errors
    /// Returns the first count, pure-scope or declaration-ordered tail error,
    /// retaining the complete source. No store is read or changed.
    pub fn admit(source: Source, max_invocations: usize) -> Result<Self, AdmissionFailure> {
        let checked = Self::check(&source, max_invocations);
        match checked {
            Ok(()) => Ok(Self { source }),
            Err(error) => Err(AdmissionFailure { error, source }),
        }
    }

    fn check(source: &Source, limit: usize) -> Result<(), AdmissionError> {
        invocation_count(source.tails.len(), limit)?;
        if source.parameters > 8 {
            return Err(AdmissionError::Parameters(source.parameters));
        }
        if let Pure::Parameter(index) = source.first.argument
            && index >= source.parameters
        {
            return Err(AdmissionError::Parameter(index));
        }
        let mut index = 0;
        while index < source.tails.len() {
            let actual = source.tails[index]
                .template
                .assignment()
                .declaration()
                .parameters();
            if actual != usize::from(source.parameters) {
                return Err(AdmissionError::TailCaptures {
                    stage: index + 1,
                    expected: usize::from(source.parameters),
                    actual,
                });
            }
            index += 1;
        }
        Ok(())
    }

    /// The exact submitted source, including unused and unreachable tails.
    pub fn source(&self) -> &Source {
        &self.source
    }

    /// Number of immutable Boolean inputs.
    pub fn parameters(&self) -> usize {
        usize::from(self.source.parameters)
    }

    /// Number of invocations, including the first.
    pub fn invocations(&self) -> usize {
        self.source.tails.len() + 1
    }

    /// Own the complete immutable input vector before execution.
    ///
    /// # Errors
    /// A mismatch returns both the admitted program and all supplied inputs.
    pub fn capture(self, captures: Vec<bool>) -> Result<Captured, CaptureFailure> {
        if captures.len() != self.parameters() {
            return Err(CaptureFailure {
                error: CaptureError {
                    expected: self.parameters(),
                    actual: captures.len(),
                },
                program: self,
                captures,
            });
        }
        Ok(Captured {
            program: self,
            captures,
        })
    }
}

/// Input count mismatch without losing the supplied data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CaptureError {
    /// Inputs required by the source.
    pub expected: usize,
    /// Inputs supplied by the caller.
    pub actual: usize,
}

/// Capture refusal retaining both the admitted program and supplied inputs.
pub struct CaptureFailure {
    error: CaptureError,
    program: Program,
    captures: Vec<bool>,
}

impl CaptureFailure {
    /// The exact expected and actual counts.
    pub fn error(&self) -> CaptureError {
        self.error
    }

    /// Recover the source owner and all input values.
    pub fn into_parts(self) -> (CaptureError, Program, Vec<bool>) {
        (self.error, self.program, self.captures)
    }
}

/// The unchanged admitted source and its one immutable capture environment.
pub struct Captured {
    program: Program,
    captures: Vec<bool>,
}

impl Captured {
    /// The exact admitted source owner.
    pub fn program(&self) -> &Program {
        &self.program
    }

    /// All immutable inputs, including unused values.
    pub fn captures(&self) -> &[bool] {
        &self.captures
    }

    /// Evaluate the first argument in the already checked capture context.
    pub fn first(&self) -> (Operation, bool) {
        let first = self.program.source.first;
        let bit = match first.argument {
            Pure::Constant(bit) => bit,
            Pure::Parameter(index) => self.captures[usize::from(index)],
        };
        (first.operation, bit)
    }

    /// Borrow a tail by its zero-based position in the submitted tail list.
    pub fn tail(&self, index: usize) -> Option<TailView<'_>> {
        if index < self.program.source.tails.len() {
            let tail = &self.program.source.tails[index];
            Some(TailView::new(
                tail.operation,
                &tail.template,
                &tail.consumer,
                &self.captures,
            ))
        } else {
            None
        }
    }
}

impl fmt::Display for AdmissionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvocationOverflow => f.write_str("sequence invocation count overflows"),
            Self::InvocationLimit { required, limit } => write!(
                f,
                "sequence requires {required} invocations, limit is {limit}"
            ),
            Self::Parameters(count) => {
                write!(f, "sequence declares {count} pure inputs, limit is eight")
            }
            Self::Parameter(index) => write!(f, "first argument projects missing input {index}"),
            Self::TailCaptures {
                stage,
                expected,
                actual,
            } => write!(
                f,
                "stage {stage} requires {actual} captures, shared context has {expected}"
            ),
        }
    }
}
impl core::error::Error for AdmissionError {}

impl fmt::Debug for AdmissionFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AdmissionFailure")
            .field("error", &self.error)
            .finish_non_exhaustive()
    }
}
impl fmt::Display for AdmissionFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.error.fmt(f)
    }
}
impl core::error::Error for AdmissionFailure {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        Some(&self.error)
    }
}

impl fmt::Debug for CaptureFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CaptureFailure")
            .field("error", &self.error)
            .finish_non_exhaustive()
    }
}
impl fmt::Display for CaptureFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "sequence requires {} captures, received {}",
            self.error.expected, self.error.actual
        )
    }
}
impl core::error::Error for CaptureFailure {}

impl Program {
    // Named composition moves the checked record components into one source.
    pub(crate) fn into_source(self) -> Source {
        self.source
    }
}

#[cfg(test)]
mod count_tests {
    use super::*;
    #[test]
    fn count_edges_do_not_require_impossible_vectors() {
        assert_eq!(invocation_count(0, 1), Ok(1));
        assert_eq!(
            invocation_count(0, 0),
            Err(AdmissionError::InvocationLimit {
                required: 1,
                limit: 0
            })
        );
        assert_eq!(
            invocation_count(usize::MAX, usize::MAX),
            Err(AdmissionError::InvocationOverflow)
        );
        assert_eq!(invocation_count(usize::MAX - 1, usize::MAX), Ok(usize::MAX));
    }
}
