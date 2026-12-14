//! Execute the finite owned-source fragment using the actual Affectio store.
//!
//! Preparation contains no authority. Execution consumes store generations,
//! preserves protocol stops, and retains the first endpoint when the second
//! invocation cannot start. Handles remain subject to the store's lease checks.

use std::fmt;

pub mod cell;
pub mod continuation;
pub mod island;
pub mod petri;

pub use affectio::desc;
pub use hce;
pub use vav::owned;

use desc::{Handle, Kind, Outcome, Packet, Program, Refusal, State, Step, Store, Tag, Term};
use owned::{Body, Operation, Pure};
use vav::record;

/// The supplied input count differs from the admitted program's arity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InputError;

impl fmt::Display for InputError {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        output.write_str("input count differs from the admitted program's arity")
    }
}

impl std::error::Error for InputError {}

/// The invocation at which a protocol stop occurred.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    /// The producer.
    First,
    /// The continuation at the producer's actual return.
    Then,
}

/// The ordered observation of one invocation.
#[derive(Debug, PartialEq, Eq)]
pub struct Observation {
    history: Vec<Packet>,
    trace: Vec<desc::Event>,
}

impl Observation {
    /// Packets returned by this invocation.
    pub fn history(&self) -> &[Packet] {
        &self.history
    }

    /// Actions emitted by this invocation; the store retains the full sequence.
    pub fn trace(&self) -> &[desc::Event] {
        &self.trace
    }
}

/// An invocation's actual returned state and renewed handle.
///
/// Later store operations can consume the handle. Retaining this observation
/// neither reserves its generation nor grants authority to another store.
#[derive(Debug, PartialEq, Eq)]
pub struct Endpoint {
    owner: Handle,
    state: State,
    observation: Observation,
}

impl Endpoint {
    /// The renewed token, whose authority the store checks on use.
    pub fn owner(&self) -> Handle {
        self.owner
    }

    /// The immutable state observed at this return.
    pub fn state(&self) -> &State {
        &self.state
    }

    /// The terminal coordinate of this endpoint's support.
    pub fn cursor(&self) -> usize {
        self.state.prefix.len()
    }

    /// The parity of this immutable endpoint's terminal cursor.
    pub fn cursor_is_odd(&self) -> bool {
        !self.cursor().is_multiple_of(2)
    }

    /// Bind this endpoint as the witness, using its cursor parity as the readout.
    ///
    /// The record borrows this snapshot even if later operations consume its
    /// handle. Binding neither reserves authority nor observes a later store state.
    ///
    /// # Errors
    /// Returns [`record::Error::Captures`] unless the capture count matches the template.
    pub fn bind_cursor_record<'a>(
        &'a self,
        program: &'a record::Program,
        captures: &'a [bool],
    ) -> Result<record::Record<'a, Self>, record::Error> {
        program.bind(self, self.cursor_is_odd(), captures)
    }

    /// The observation that produced this endpoint.
    pub fn observation(&self) -> &Observation {
        &self.observation
    }
}

/// Execution preserves authority according to the actual stopping point.
#[derive(Debug, PartialEq, Eq)]
pub enum Execution {
    /// The producer did not start; the attempted token was not consumed.
    NotStarted {
        /// The store's startup refusal.
        reason: Refusal,
        /// The original token, which may already have been invalid.
        attempted: Handle,
    },
    /// The continuation did not start; the producer's endpoint is retained.
    Interrupted {
        /// The continuation's startup refusal.
        reason: Refusal,
        /// The successful producer's actual endpoint and renewed token.
        intermediate: Endpoint,
    },
    /// Both invocations succeeded.
    Returned(Endpoint),
    /// A primitive refused; its endpoint and renewed token are retained.
    Refused {
        /// The invocation that refused.
        stage: Stage,
        /// The refusing invocation's actual endpoint.
        endpoint: Endpoint,
    },
    /// A primitive faulted; its writes persist and no authority is returned.
    Faulted {
        /// The invocation that faulted.
        stage: Stage,
        /// The faulting invocation's complete observation.
        observation: Observation,
    },
}

#[derive(Debug)]
enum Continuation {
    Pure(Program),
    CursorParity { even: Program, odd: Program },
}

impl Continuation {
    fn select(&self, endpoint: &Endpoint) -> &Program {
        match self {
            Self::Pure(program) => program,
            Self::CursorParity { even, odd } => {
                if endpoint.cursor_is_odd() {
                    odd
                } else {
                    even
                }
            }
        }
    }
}

/// A reusable inert plan with its Cartesian inputs already substituted.
#[derive(Debug)]
pub struct Prepared {
    first: Program,
    then: Continuation,
}

impl Prepared {
    /// Prepare every possible primitive before executing either invocation.
    ///
    /// # Errors
    /// Returns [`InputError`] unless the input count equals the admitted arity.
    pub fn new(program: owned::Program, inputs: &[bool]) -> Result<Self, InputError> {
        if inputs.len() != usize::from(program.arity()) {
            return Err(InputError);
        }
        let (operation, argument) = program.first();
        let first = primitive(operation, pure(argument, inputs));
        let (operation, body) = program.then();
        let then = match body {
            Body::Pure(argument) => {
                Continuation::Pure(primitive(operation, pure(argument, inputs)))
            }
            Body::CursorParity => Continuation::CursorParity {
                even: primitive(operation, false),
                odd: primitive(operation, true),
            },
        };
        Ok(Self { first, then })
    }

    /// Execute at most two invocations, stopping at the first refusal or fault.
    ///
    /// The continuation observes the actual producer endpoint. Preparation
    /// promises no lease capacity, allowance, or allocation capacity for a run.
    pub fn run(&self, store: &mut Store, owner: Handle) -> Execution {
        let intermediate = match invoke(store, &self.first, owner) {
            Err(reason) => {
                return Execution::NotStarted {
                    reason,
                    attempted: owner,
                };
            }
            Ok(Invocation::Returned(endpoint)) => endpoint,
            Ok(Invocation::Refused(endpoint)) => {
                return Execution::Refused {
                    stage: Stage::First,
                    endpoint,
                };
            }
            Ok(Invocation::Faulted(observation)) => {
                return Execution::Faulted {
                    stage: Stage::First,
                    observation,
                };
            }
        };
        match invoke(store, self.then.select(&intermediate), intermediate.owner) {
            Err(reason) => Execution::Interrupted {
                reason,
                intermediate,
            },
            Ok(Invocation::Returned(endpoint)) => Execution::Returned(endpoint),
            Ok(Invocation::Refused(endpoint)) => Execution::Refused {
                stage: Stage::Then,
                endpoint,
            },
            Ok(Invocation::Faulted(observation)) => Execution::Faulted {
                stage: Stage::Then,
                observation,
            },
        }
    }
}

fn pure(argument: Pure, inputs: &[bool]) -> bool {
    match argument {
        Pure::Constant(bit) => bit,
        Pure::Parameter(coordinate) => inputs[usize::from(coordinate)],
    }
}

fn primitive(operation: Operation, bit: bool) -> Program {
    let kind = match operation {
        Operation::Append => Kind::Append,
        Operation::RefuseAfterAppend => Kind::RefuseAfterAppend,
        Operation::FaultAfterAppend => Kind::FaultAfterAppend,
    };
    match Program::new(
        0,
        vec![Step {
            kind,
            term: Term::Constant(bit),
            tag: false,
        }],
    ) {
        Ok(program) => program,
        Err(_) => unreachable!("a closed one-step primitive is scoped"),
    }
}

enum Invocation {
    Returned(Endpoint),
    Refused(Endpoint),
    Faulted(Observation),
}

fn invoke(store: &mut Store, program: &Program, owner: Handle) -> Result<Invocation, Refusal> {
    let (
        Outcome {
            tag,
            history,
            resource,
            trace,
        },
        renewed,
    ) = store.run(program, owner, &[])?;
    let observation = Observation { history, trace };
    match (tag, resource, renewed) {
        (Tag::Ok, Some(state), Some(owner)) => Ok(Invocation::Returned(Endpoint {
            owner,
            state,
            observation,
        })),
        (Tag::Refusal, Some(state), Some(owner)) => Ok(Invocation::Refused(Endpoint {
            owner,
            state,
            observation,
        })),
        (Tag::Fault, None, None) => Ok(Invocation::Faulted(observation)),
        _ => unreachable!("store results preserve the resource and renewed-handle invariant"),
    }
}

#[allow(dead_code)]
fn vave_prepare_extraction_root(
    program: owned::Program,
    inputs: &[bool],
) -> Result<Prepared, InputError> {
    Prepared::new(program, inputs)
}

#[allow(dead_code)]
fn vave_run_extraction_root(prepared: &Prepared, store: &mut Store, owner: Handle) -> Execution {
    prepared.run(store, owner)
}

#[allow(dead_code)]
fn vave_endpoint_extraction_root(endpoint: &Endpoint) -> (Handle, &State, usize, &Observation) {
    (
        endpoint.owner(),
        endpoint.state(),
        endpoint.cursor(),
        endpoint.observation(),
    )
}

#[allow(dead_code)]
fn vave_observation_extraction_root(observation: &Observation) -> (&[Packet], &[desc::Event]) {
    (observation.history(), observation.trace())
}

#[allow(dead_code)]
fn vave_record_extraction_root<'a>(
    endpoint: &'a Endpoint,
    program: &'a record::Program,
    captures: &'a [bool],
) -> Result<record::Record<'a, Endpoint>, record::Error> {
    endpoint.bind_cursor_record(program, captures)
}

#[allow(dead_code)]
fn vave_continuation_prepare_extraction_root(
    source: owned::continuation::Captured,
) -> continuation::Prepared {
    continuation::Prepared::new(source)
}

#[allow(dead_code)]
fn vave_continuation_run_extraction_root<'a>(
    prepared: &'a continuation::Prepared,
    store: &mut Store,
    owner: Handle,
) -> continuation::Execution<'a> {
    prepared.run(store, owner)
}

#[allow(dead_code)]
fn vave_continuation_record_extraction_root<'a>(
    retained: &'a continuation::Retained<'_>,
) -> record::Record<'a, Endpoint> {
    retained.record()
}

#[allow(dead_code)]
fn vave_continuation_result_extraction_root<'a>(
    execution: &'a continuation::Execution<'_>,
) -> (
    Option<continuation::Retained<'a>>,
    Stage,
    continuation::Outcome<'a>,
) {
    (execution.retained(), execution.stage(), execution.outcome())
}

#[allow(dead_code)]
fn vave_continuation_view_extraction_root<'a>(
    prepared: &'a continuation::Prepared,
    retained: &'a continuation::Retained<'_>,
) -> (&'a owned::continuation::Captured, &'a Endpoint) {
    (prepared.source(), retained.endpoint())
}
