//! A finite producer whose actual return binds a retained record and selects a tail.

use core::fmt;

use crate::{
    boolean,
    record::{self, continuation::Continuation},
};

use super::{Operation, Pure};

/// A checked tail's immutable template, consumer and capture environment.
///
/// The view contains no resource authority. Only admitted capture owners issue it.
#[derive(Clone, Copy)]
pub struct TailView<'a> {
    operation: Operation,
    template: &'a record::Program,
    consumer: &'a Continuation,
    captures: &'a [bool],
}

impl<'a> TailView<'a> {
    pub(crate) fn new(
        operation: Operation,
        template: &'a record::Program,
        consumer: &'a Continuation,
        captures: &'a [bool],
    ) -> Self {
        Self {
            operation,
            template,
            consumer,
            captures,
        }
    }

    /// The operation whose argument the consumer selects.
    pub fn operation(&self) -> Operation {
        self.operation
    }

    /// The exact admitted template.
    pub fn template(&self) -> &'a record::Program {
        self.template
    }

    /// The exact closed record consumer.
    pub fn consumer(&self) -> &'a Continuation {
        self.consumer
    }

    /// The original immutable captures, including unused inputs.
    pub fn captures(&self) -> &'a [bool] {
        self.captures
    }

    /// Bind the interpreter's actual witness and readout without acquiring authority.
    pub fn bind<'w, W>(&self, witness: &'w W, readout: bool) -> record::Record<'w, W>
    where
        'a: 'w,
    {
        self.template.bind_captures(witness, readout, self.captures)
    }

    /// Select from the complete bound record, evaluating at most two entries.
    pub fn select<W>(&self, witness: &W, readout: bool) -> bool {
        self.consumer.apply(&self.bind(witness, readout))
    }
}

/// Formation fails before any runtime authority is supplied.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The producer coordinate lies outside the record's immutable captures.
    Parameter,
    /// The input count differs from the admitted capture context.
    Captures,
}

impl fmt::Display for Error {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        output.write_str(match self {
            Self::Parameter => "producer coordinate lies outside the record capture context",
            Self::Captures => "input count differs from the record capture context",
        })
    }
}

impl core::error::Error for Error {}

/// The producer and template share one Cartesian context; the tail consumes its return.
pub struct Program {
    first: Operation,
    argument: Pure,
    template: record::Program,
    consumer: Continuation,
    then: Operation,
}

impl Program {
    /// Admit a producer argument in the template's existing capture context.
    ///
    /// # Errors
    /// Refuses a producer coordinate outside that context, even if unused at runtime.
    pub fn new(
        first: Operation,
        argument: Pure,
        template: record::Program,
        consumer: Continuation,
        then: Operation,
    ) -> Result<Self, Error> {
        if let Pure::Parameter(index) = argument
            && usize::from(index) >= template.assignment().declaration().parameters()
        {
            return Err(Error::Parameter);
        }
        Ok(Self {
            first,
            argument,
            template,
            consumer,
            then,
        })
    }

    /// The producer's operation and admitted Cartesian argument.
    pub fn first(&self) -> (Operation, Pure) {
        (self.first, self.argument)
    }

    /// The canonical template retained by this source.
    pub fn template(&self) -> &record::Program {
        &self.template
    }

    /// The closed consumer of the actual bound record.
    pub fn consumer(&self) -> &Continuation {
        &self.consumer
    }

    /// The tail operation whose argument the consumer selects.
    pub fn then(&self) -> Operation {
        self.then
    }

    /// Own the exact immutable inputs before execution.
    ///
    /// # Errors
    /// Refuses a capture count different from the template's context.
    pub fn capture(self, captures: Vec<bool>) -> Result<Captured, Error> {
        if captures.len() != self.template.assignment().declaration().parameters() {
            return Err(Error::Captures);
        }
        Ok(Captured {
            program: self,
            captures,
        })
    }
}

/// An immutable source and its validated capture environment, without authority.
pub struct Captured {
    program: Program,
    captures: Vec<bool>,
}

impl Captured {
    /// The source whose context admitted these captures.
    pub fn program(&self) -> &Program {
        &self.program
    }

    /// The immutable capture environment.
    pub fn captures(&self) -> &[bool] {
        &self.captures
    }

    /// Borrow the admitted tail without replacing its source or captures.
    pub fn tail_view(&self) -> TailView<'_> {
        TailView::new(
            self.program.then,
            &self.program.template,
            &self.program.consumer,
            &self.captures,
        )
    }

    /// Evaluate the producer's already scoped argument.
    pub fn first(&self) -> (Operation, bool) {
        let bit = match self.program.argument {
            Pure::Constant(bit) => bit,
            Pure::Parameter(index) => self.captures[usize::from(index)],
        };
        (self.program.first, bit)
    }

    /// Bind an actual witness without repeating capture validation.
    ///
    /// The interpreter supplies the relation between this witness and readout.
    /// Binding borrows immutable data and acquires no resource authority.
    pub fn bind<'a, W>(&'a self, witness: &'a W, readout: bool) -> record::Record<'a, W> {
        self.tail_view().bind(witness, readout)
    }

    /// Select the tail argument from this source's actual bound record.
    pub fn select<W>(&self, witness: &W, readout: bool) -> bool {
        self.tail_view().select(witness, readout)
    }
}

/// Substitution preserves the producer's constant-or-coordinate grammar.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SubstitutionError {
    /// The complete record substitution was refused.
    Record(record::SubstitutionError),
    /// The producer's replacement is a compound Boolean term.
    Producer,
}

impl fmt::Display for SubstitutionError {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Record(error) => write!(output, "continuation record substitution: {error}"),
            Self::Producer => {
                output.write_str("producer replacement is not a constant or coordinate")
            }
        }
    }
}

impl core::error::Error for SubstitutionError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Record(error) => Some(error),
            Self::Producer => None,
        }
    }
}

impl Program {
    /// Substitute the producer and complete template through one capture map.
    ///
    /// Record substitution validates every replacement and applies its existing
    /// output budgets. The producer's selected replacement must then be exactly
    /// a literal or coordinate. Compound terms at other coordinates are allowed.
    /// The operations and closed consumer move unchanged into the result.
    ///
    /// # Errors
    /// Refuses a record substitution failure or a compound producer replacement,
    /// even when that term computes a constant. Refusal consumes this source.
    /// Physical allocation follows the allocator's behavior.
    pub fn substitute(
        self,
        parameters: usize,
        replacements: &[boolean::Term],
    ) -> Result<Self, SubstitutionError> {
        let template = match self.template.substitute(parameters, replacements) {
            Ok(template) => template,
            Err(error) => return Err(SubstitutionError::Record(error)),
        };
        let argument = match self.argument {
            Pure::Constant(bit) => Pure::Constant(bit),
            Pure::Parameter(index) => {
                let replacement = &replacements[usize::from(index)];
                if let Some(bit) = replacement.as_literal() {
                    Pure::Constant(bit)
                } else if let Some(index) = replacement.as_parameter() {
                    // Record admission bounds this replacement's scope by seven.
                    Pure::Parameter(index as u8)
                } else {
                    return Err(SubstitutionError::Producer);
                }
            }
        };
        Ok(Self {
            argument,
            template,
            ..self
        })
    }
}
