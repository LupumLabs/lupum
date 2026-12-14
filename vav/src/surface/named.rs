use super::{Sequence, direct_record};
use crate::{
    admission::Binder,
    boolean,
    owned::{
        Pure,
        sequence::{self, AdmissionError, Tail},
    },
};
use core::fmt;
use proc_macro2::Span;

#[derive(Debug)]
pub(super) struct PhaseNames {
    pub(super) function: Binder,
    pub(super) owners: Vec<Binder>,
}

impl Sequence {
    /// Admit the whole phase under its own bound, retaining its declared names.
    ///
    /// # Errors
    /// Returns the admission error and the original elaborated sequence.
    pub fn admit_named(
        self,
        max_invocations: usize,
    ) -> Result<NamedSequence, NamedAdmissionFailure> {
        let Self {
            source,
            phase,
            inputs,
        } = self;
        match sequence::Program::admit(source, max_invocations) {
            Ok(program) => Ok(NamedSequence {
                program,
                phase,
                inputs,
            }),
            Err(failure) => Err(NamedAdmissionFailure {
                failure: Box::new(failure),
                phase,
                inputs,
            }),
        }
    }
}

/// Admission refusal retaining the elaborated phase and all its names.
#[derive(Debug)]
pub struct NamedAdmissionFailure {
    failure: Box<sequence::AdmissionFailure>,
    phase: PhaseNames,
    inputs: Vec<Binder>,
}

impl NamedAdmissionFailure {
    /// Why admission failed.
    pub fn error(&self) -> AdmissionError {
        self.failure.error()
    }

    /// Recover the original elaborated phase.
    pub fn into_parts(self) -> (AdmissionError, Sequence) {
        let (error, source) = self.failure.into_parts();
        (
            error,
            Sequence {
                source,
                phase: self.phase,
                inputs: self.inputs,
            },
        )
    }
}

impl fmt::Display for NamedAdmissionFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.failure.fmt(f)
    }
}

impl core::error::Error for NamedAdmissionFailure {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        Some(&*self.failure)
    }
}

/// One independently written and admitted named phase.
pub struct NamedSequence {
    program: sequence::Program,
    phase: PhaseNames,
    inputs: Vec<Binder>,
}

impl NamedSequence {
    /// The function name declared by this phase.
    pub fn name(&self) -> &Binder {
        &self.phase.function
    }

    /// The normalized Boolean input names in declaration order.
    pub fn inputs(&self) -> &[Binder] {
        &self.inputs
    }

    /// The exact admitted source for this phase.
    pub fn program(&self) -> &sequence::Program {
        &self.program
    }

    /// Run `next` on the live owner returned by this phase.
    ///
    /// Both phases use one capture vector in their common declaration order.
    /// The first call of `next` becomes a one-entry record tail whose argument
    /// is independent of the preceding return. The other tails move unchanged.
    ///
    /// # Errors
    /// Returns both phases on invocation count overflow or limit, or capture
    /// context mismatch. Checks the combined count before the capture context.
    /// Allocation follows the surface parser.
    pub fn then(self, next: Self, max_invocations: usize) -> Result<Joined, JoinFailure> {
        let join = match self.join_tail(&next, max_invocations) {
            Ok(tail) => tail,
            Err(error) => {
                return Err(JoinFailure {
                    error,
                    phases: Box::new([self, next]),
                });
            }
        };
        let mut source = self.program.into_source();
        source.tails.reserve(next.program.invocations());
        source.tails.push(join);
        source.tails.append(&mut next.program.into_source().tails);
        let program = sequence::Program::admit(source, max_invocations)
            .expect("two admitted phases and the checked join form an admitted sequence");
        Ok(Joined {
            program,
            names: Box::new(JoinedNames {
                first: self.phase,
                second: next.phase,
                inputs: self.inputs,
            }),
        })
    }

    fn join_tail(&self, next: &Self, limit: usize) -> Result<Tail, JoinError> {
        let required = self
            .program
            .invocations()
            .checked_add(next.program.invocations())
            .ok_or(JoinError::InvocationOverflow)?;
        if required > limit {
            return Err(JoinError::InvocationLimit { required, limit });
        }
        if self.inputs != next.inputs {
            let index = self
                .inputs
                .iter()
                .zip(&next.inputs)
                .take_while(|(a, b)| a == b)
                .count();
            return Err(JoinError::CaptureContext { index });
        }

        let first = next.program.source().first;
        // Slot zero is the return readout. The first argument of a phase is pure.
        let arity = self.inputs.len() + 1;
        let condition = match first.argument {
            Pure::Constant(bit) => boolean::Program::literal(arity, bit),
            Pure::Parameter(index) => boolean::Program::projection(arity, usize::from(index) + 1)
                .expect("phase admission scopes the first argument"),
        };
        // A phase has at most seven inputs, so the scope has at most eight slots.
        // Every literal or projection condition over such a scope forms a
        // one-entry record; `every_admitted_join_argument_forms_a_tail` checks all.
        let (template, consumer) = direct_record(&condition, Span::call_site())
            .expect("a literal or projection over at most eight slots forms a join tail");
        Ok(Tail::new(first.operation, template, consumer))
    }
}

impl fmt::Debug for NamedSequence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NamedSequence")
            .field("phase", &self.phase)
            .field("inputs", &self.inputs)
            .finish_non_exhaustive()
    }
}

/// Refusal to join two admitted phases.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum JoinError {
    /// The combined invocation count overflowed.
    InvocationOverflow,
    /// The two phases together exceed the caller's bound.
    InvocationLimit {
        /// The number of invocations across both phases.
        required: usize,
        /// The combined bound supplied by the caller.
        limit: usize,
    },
    /// The declared input names or counts differ at this zero-based slot.
    CaptureContext {
        /// The first declaration index that differs or is missing.
        index: usize,
    },
}

impl fmt::Display for JoinError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvocationOverflow => f.write_str("combined invocation count overflows"),
            Self::InvocationLimit { required, limit } => {
                write!(
                    f,
                    "joined phases require {required} invocations, limit is {limit}"
                )
            }
            Self::CaptureContext { index } => {
                write!(f, "phase capture declarations differ at input {index}")
            }
        }
    }
}

impl core::error::Error for JoinError {}

/// Join refusal retaining both complete admitted phases in order.
#[derive(Debug)]
pub struct JoinFailure {
    error: JoinError,
    phases: Box<[NamedSequence; 2]>,
}

impl JoinFailure {
    /// Why the phases could not be joined.
    pub fn error(&self) -> &JoinError {
        &self.error
    }

    /// Recover both original phases in order.
    pub fn into_parts(self) -> (JoinError, [NamedSequence; 2]) {
        (self.error, *self.phases)
    }
}

impl fmt::Display for JoinFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.error.fmt(f)
    }
}

impl core::error::Error for JoinFailure {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        Some(&self.error)
    }
}

/// Two admitted phases lowered into one finite source alongside their names.
pub struct Joined {
    program: sequence::Program,
    names: Box<JoinedNames>,
}

impl Joined {
    /// The exact finite source with the checked join tail.
    pub fn program(&self) -> &sequence::Program {
        &self.program
    }

    /// The names issued by the two independently admitted sources.
    pub fn names(&self) -> &JoinedNames {
        &self.names
    }

    /// Supply the shared Boolean inputs once, in their declaration order.
    ///
    /// # Errors
    /// A count mismatch returns this joined source and the supplied values.
    pub fn capture(self, values: Vec<bool>) -> Result<JoinedCaptured, JoinedCaptureFailure> {
        let Self { program, names } = self;
        match program.capture(values) {
            Ok(source) => Ok(JoinedCaptured { source, names }),
            Err(failure) => Err(JoinedCaptureFailure { failure, names }),
        }
    }
}

impl fmt::Debug for Joined {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Joined")
            .field("names", &self.names)
            .finish_non_exhaustive()
    }
}

/// Capture refusal retaining the joined source, names and supplied values.
#[derive(Debug)]
pub struct JoinedCaptureFailure {
    failure: sequence::CaptureFailure,
    names: Box<JoinedNames>,
}

impl JoinedCaptureFailure {
    /// The expected and supplied capture counts.
    pub fn error(&self) -> sequence::CaptureError {
        self.failure.error()
    }

    /// Recover the joined source with its names and all supplied values.
    pub fn into_parts(self) -> (sequence::CaptureError, Joined, Vec<bool>) {
        let (error, program, values) = self.failure.into_parts();
        (
            error,
            Joined {
                program,
                names: self.names,
            },
            values,
        )
    }
}

impl fmt::Display for JoinedCaptureFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.failure.fmt(f)
    }
}

impl core::error::Error for JoinedCaptureFailure {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        Some(&self.failure)
    }
}

/// An admitted composition owning its one shared capture vector.
pub struct JoinedCaptured {
    source: sequence::Captured,
    names: Box<JoinedNames>,
}

impl JoinedCaptured {
    /// Transfer the exact captured source and its names together to an interpreter.
    pub fn into_parts(self) -> (sequence::Captured, Box<JoinedNames>) {
        (self.source, self.names)
    }
}

impl fmt::Debug for JoinedCaptured {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("JoinedCaptured")
            .field("names", &self.names)
            .finish_non_exhaustive()
    }
}

/// The two phase scopes and their common immutable capture declaration.
#[derive(Debug)]
pub struct JoinedNames {
    first: PhaseNames,
    second: PhaseNames,
    inputs: Vec<Binder>,
}

impl JoinedNames {
    /// The Boolean input declaration shared by both phases, in capture order.
    pub fn inputs(&self) -> &[Binder] {
        &self.inputs
    }

    /// The global invocation index of the second phase's first call.
    pub fn join(&self) -> usize {
        self.first.owners.len() - 1
    }

    /// The exclusive input owner's name in the selected phase's own scope.
    pub fn input(&self, phase: Phase) -> &Binder {
        match phase {
            Phase::First => &self.first.owners[0],
            Phase::Second => &self.second.owners[0],
        }
    }

    /// Resolve a global invocation index to its local scope and bound owner.
    pub fn stage(&self, invocation: usize) -> Option<Stage<'_>> {
        let (phase, names, local) = match invocation.checked_sub(self.join()) {
            None => (Phase::First, &self.first, invocation),
            Some(local) => (Phase::Second, &self.second, local),
        };
        Some(Stage {
            phase,
            local,
            function: &names.function,
            owner: names.owners.get(local.checked_add(1)?)?,
        })
    }
}

/// A phase's position, even when both phases declare the same function name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    /// The phase that receives the initial owner.
    First,
    /// The phase that receives the first phase's returned owner.
    Second,
}

/// A named invocation borrowed from its admitted phase scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage<'a> {
    phase: Phase,
    local: usize,
    function: &'a Binder,
    owner: &'a Binder,
}

impl<'a> Stage<'a> {
    /// Position of the phase in the composition.
    pub fn phase(&self) -> Phase {
        self.phase
    }

    /// Zero-based invocation index within this phase.
    pub fn invocation(&self) -> usize {
        self.local
    }

    /// Function name of this stage's phase.
    pub fn function(&self) -> &'a Binder {
        self.function
    }

    /// Owner name declared by the invocation.
    pub fn owner(&self) -> &'a Binder {
        self.owner
    }
}
