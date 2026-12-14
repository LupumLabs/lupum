//! Finite supported assignments with a checked Boolean condition.
//!
//! Slot zero denotes the supported witness. Remaining inputs are immutable
//! parameters in declaration order. Lengths are static indices; declaring a
//! length does not allocate a vector or inspect runtime support.

use core::fmt;

use crate::boolean::{self, CheckedBytes, Term};

pub use boolean::substitution::{
    Error as SubstitutionError, MAX_OUTPUT_DEPTH, MAX_OUTPUT_NODES, Resource,
};

/// Supplied false and true indices for the condition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lengths {
    /// Length when the condition is false.
    pub when_false: usize,
    /// Length when the condition is true.
    pub when_true: usize,
}

/// A declaration borrows the checked bytes and their original term.
///
/// The condition requires one witness input and at most seven parameters.
/// It cannot be replaced independently of the admitted parameter count.
///
/// ```compile_fail
/// use vav::assignment::{Declaration, Lengths};
/// fn forge(condition: vav::boolean::CheckedBytes<'_>) {
///     let declaration = Declaration {
///         condition, parameters: 8,
///         lengths: Lengths { when_false: 0, when_true: 1 },
///     };
/// }
/// ```
pub struct Declaration<'a> {
    condition: CheckedBytes<'a>,
    parameters: usize,
    lengths: Lengths,
}

/// An owned freshly substituted condition and its unchanged static lengths.
///
/// Declaration views borrow the complete checked subject from this owner.
///
/// ```compile_fail
/// use vav::assignment::{Declaration, Quotation};
/// fn escape(quotation: Quotation) -> Declaration<'static> {
///     quotation.declaration()
/// }
/// ```
pub struct Quotation {
    condition: boolean::Quotation,
    parameters: usize,
    lengths: Lengths,
}

impl Quotation {
    /// Retain an owned checked condition and its static lengths.
    ///
    /// # Errors
    /// Refuses a condition without one witness slot and at most seven parameters.
    pub fn new(condition: boolean::Quotation, lengths: Lengths) -> Result<Self, Error> {
        let parameters = Declaration::new(condition.checked_bytes(), lengths)?.parameters();
        Ok(Self {
            condition,
            parameters,
            lengths,
        })
    }

    /// Fresh source, retained lowering, and exact checked target bytes.
    pub fn condition(&self) -> &boolean::Quotation {
        &self.condition
    }

    /// Borrow the complete declaration without rechecking or copying syntax.
    pub fn declaration(&self) -> Declaration<'_> {
        Declaration {
            condition: self.condition.checked_bytes(),
            parameters: self.parameters,
            lengths: self.lengths,
        }
    }
}

/// The checked condition does not have the assignment fragment's scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// One witness slot and at most seven parameter slots are required.
    WitnessArity,
}

impl<'a> Declaration<'a> {
    /// Reserve the first condition input for a witness and retain both lengths.
    ///
    /// This admits a finite declaration, without evaluating the condition or
    /// claiming a representation of every coherent semantic assignment.
    ///
    /// # Errors
    /// Refuses a condition with no witness slot or more than eight inputs.
    pub fn new(condition: CheckedBytes<'a>, lengths: Lengths) -> Result<Self, Error> {
        let arity = condition.term().arity();
        if arity == 0 || arity > 8 {
            return Err(Error::WitnessArity);
        }
        Ok(Self {
            condition,
            parameters: arity - 1,
            lengths,
        })
    }

    /// Exact checked condition, including its original bytes and term.
    pub fn condition(&self) -> CheckedBytes<'a> {
        self.condition
    }

    /// Number of immutable inputs following the witness slot.
    pub fn parameters(&self) -> usize {
        self.parameters
    }

    /// Static indices, with no runtime allocation guarantee.
    pub fn lengths(&self) -> Lengths {
        self.lengths
    }

    /// Replace immutable parameters and preserve witness slot zero.
    ///
    /// Each replacement uses exactly `parameters` inputs, without a witness.
    /// Every replacement is checked, including unused ones. Expansion follows
    /// complete node, depth, and byte accounting. The result owns fresh quoted
    /// source; this declaration and both static lengths remain unchanged.
    /// Physical allocation failure follows the allocator's behavior.
    ///
    /// # Errors
    /// Refuses an excessive parameter scope, incorrect replacement count or
    /// scope, size overflow, output budget excess, or an encoding mismatch.
    pub fn substitute(
        &self,
        parameters: usize,
        replacements: &[Term],
    ) -> Result<Quotation, SubstitutionError> {
        let condition =
            boolean::substitution::substitute(self.condition.term(), parameters, replacements)?;
        Ok(Quotation {
            condition,
            parameters,
            lengths: self.lengths,
        })
    }
}

impl fmt::Display for SubstitutionError {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::WitnessArity => {
                output.write_str("assignment requires one witness and at most seven parameters")
            }
            Self::ParameterArity => {
                output.write_str("substitution exceeds seven immutable parameters")
            }
            Self::ReplacementCount => {
                output.write_str("substitution needs one replacement per original parameter")
            }
            Self::ReplacementArity(position) => write!(
                output,
                "replacement {position} has a different parameter scope"
            ),
            Self::Overflow => output.write_str("substitution size or index arithmetic overflowed"),
            Self::Limit(resource) => match resource {
                Resource::Nodes => output.write_str("substitution exceeds 193 target nodes"),
                Resource::Depth => output.write_str("substitution exceeds target depth 32"),
                Resource::Bytes => output.write_str("substitution exceeds 256 KiB of target bytes"),
            },
            Self::Encoding(error) => write!(output, "substitution encoding: {error}"),
        }
    }
}

impl core::error::Error for SubstitutionError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Encoding(error) => Some(error),
            _ => None,
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::WitnessArity => {
                output.write_str("assignment requires one witness and at most seven parameters")
            }
        }
    }
}

impl core::error::Error for Error {}
