//! Execute a finite record consumer and retain its actual producer through every tail outcome.

use vav::{owned::continuation::Captured, record::Record};

use crate::{Endpoint, Invocation, Observation, Stage, desc, invoke, primitive};

pub mod protected;

pub mod sequence;

#[allow(dead_code)]
mod caller;

/// An inert plan owning checked source, captures, and every possible primitive.
pub struct Prepared {
    source: Captured,
    first: desc::Program,
    when_false: desc::Program,
    when_true: desc::Program,
}

impl Prepared {
    /// Compile all primitives from the validated immutable source before effects.
    ///
    /// Physical allocation follows the allocator's behavior. Preparation supplies
    /// no lease, runtime allowance, or capacity guarantee for a later run.
    pub fn new(source: Captured) -> Self {
        let (operation, bit) = source.first();
        let first = primitive(operation, bit);
        let when_false = primitive(source.program().then(), false);
        let when_true = primitive(source.program().then(), true);
        Self {
            source,
            first,
            when_false,
            when_true,
        }
    }

    /// The owned source and captures, independent of any run's authority.
    pub fn source(&self) -> &Captured {
        &self.source
    }

    /// Run the producer and select the tail from its actual returned snapshot.
    ///
    /// Every tail outcome retains that snapshot. Refusal and fault stop sequencing;
    /// prior writes persist. Reusing this plan executes the producer again.
    pub fn run(&self, store: &mut desc::Store, owner: desc::Handle) -> Execution<'_> {
        let state = self.run_state(store, owner);
        Execution {
            source: &self.source,
            state,
        }
    }

    fn run_state(&self, store: &mut desc::Store, owner: desc::Handle) -> State {
        let endpoint = match invoke(store, &self.first, owner) {
            Err(reason) => {
                return State::NotStarted {
                    reason,
                    attempted: owner,
                };
            }
            Ok(Invocation::Refused(endpoint)) => {
                return State::Refused(endpoint);
            }
            Ok(Invocation::Faulted(observation)) => {
                return State::Faulted(observation);
            }
            Ok(Invocation::Returned(endpoint)) => endpoint,
        };
        let selected = self.source.select(&endpoint, endpoint.cursor_is_odd());
        let program = if selected {
            &self.when_true
        } else {
            &self.when_false
        };
        let tail = invoke(store, program, endpoint.owner());
        State::Continued {
            first: endpoint,
            tail,
        }
    }
}

/// A view of the producer snapshot owned by an execution and its prepared source.
///
/// Retention reserves no handle generation. Later calls may consume its authority.
///
/// ```compile_fail
/// fn escape(value: &vave::continuation::Retained<'_>)
///     -> vav::record::Record<'static, vave::Endpoint>
/// {
///     value.record()
/// }
/// ```
pub struct Retained<'p> {
    source: &'p Captured,
    endpoint: &'p Endpoint,
}

impl Retained<'_> {
    /// Borrow the complete record from its immutable source and actual endpoint.
    pub fn record(&self) -> Record<'_, Endpoint> {
        self.source
            .bind(self.endpoint, self.endpoint.cursor_is_odd())
    }

    /// The successful producer's historical endpoint, regardless of tail outcome.
    pub fn endpoint(&self) -> &Endpoint {
        self.endpoint
    }
}

enum State {
    NotStarted {
        reason: desc::Refusal,
        attempted: desc::Handle,
    },
    Refused(Endpoint),
    Faulted(Observation),
    Continued {
        first: Endpoint,
        tail: Result<Invocation, desc::Refusal>,
    },
}

/// An issued execution result; successful producer data cannot be replaced independently.
///
/// ```compile_fail
/// use vave::{continuation::{Execution, Prepared}, desc::{Handle, Store}};
/// fn escape(source: vav::owned::continuation::Captured, store: &mut Store, owner: Handle)
///     -> Execution<'static>
/// {
///     Prepared::new(source).run(store, owner)
/// }
/// ```
pub struct Execution<'p> {
    source: &'p Captured,
    state: State,
}

/// A borrowed observation of the invocation where execution stopped or returned.
pub enum Outcome<'a> {
    /// Startup refused without consuming the attempted handle.
    NotStarted {
        /// The store's startup refusal.
        reason: desc::Refusal,
        /// The attempted handle, which may already be invalid.
        attempted: desc::Handle,
    },
    /// The tail returned its actual endpoint and renewed handle.
    Returned(&'a Endpoint),
    /// The primitive refused with its actual endpoint and renewed handle.
    Refused(&'a Endpoint),
    /// The primitive faulted; its writes persist and no authority is returned.
    Faulted(&'a Observation),
}

impl Execution<'_> {
    /// The successful producer exists exactly when execution entered its continuation.
    pub fn retained(&self) -> Option<Retained<'_>> {
        match &self.state {
            State::Continued { first, .. } => Some(Retained {
                source: self.source,
                endpoint: first,
            }),
            _ => None,
        }
    }

    /// The invocation whose outcome ended execution.
    pub fn stage(&self) -> Stage {
        match &self.state {
            State::Continued { .. } => Stage::Then,
            _ => Stage::First,
        }
    }

    /// Observe the terminal outcome without detaching its retained producer.
    pub fn outcome(&self) -> Outcome<'_> {
        match &self.state {
            State::NotStarted { reason, attempted } => Outcome::NotStarted {
                reason: *reason,
                attempted: *attempted,
            },
            State::Refused(endpoint) => Outcome::Refused(endpoint),
            State::Faulted(observation) => Outcome::Faulted(observation),
            State::Continued { first, tail } => match tail {
                Err(reason) => Outcome::NotStarted {
                    reason: *reason,
                    attempted: first.owner(),
                },
                Ok(Invocation::Returned(endpoint)) => Outcome::Returned(endpoint),
                Ok(Invocation::Refused(endpoint)) => Outcome::Refused(endpoint),
                Ok(Invocation::Faulted(observation)) => Outcome::Faulted(observation),
            },
        }
    }
}

pub mod two_phase;
