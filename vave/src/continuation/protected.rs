//! Fallible two-call execution retaining complete receipts and displaced buffers.
//!
//! Each successful preparation protects its commit and receipt handoff. Preparing
//! the next invocation can allocate or release partial buffers. Allocation backing,
//! cleanup work, and the caller's reporting route remain separate obligations.

use std::collections::TryReserveError;

use vav::{owned::continuation::Captured, record::Record};

use crate::{Stage, desc};
use desc::prepared::{Limits, PrepareError, Receipt};

impl super::Prepared {
    /// Run at most two invocations, retaining each committed receipt.
    ///
    /// Limits bound each resulting prefix and the cumulative store trace. They
    /// do not bound total storage, retained earlier executions, or allocator work.
    /// A tail preparation error retains the successful producer and its handle.
    /// Reusing this plan invokes the producer again; it does not resume a stop.
    pub fn run_protected(
        &self,
        store: &mut desc::Store,
        owner: desc::Handle,
        limits: Limits,
    ) -> Execution<'_> {
        run(self, store, owner, limits, &mut Native)
    }
}

/// A nonfault receipt owning its returned state and displaced storage.
///
/// The observed handle can become stale after a later call. This owner preserves
/// historical data, not a reservation of the store generation.
pub struct Endpoint {
    receipt: Receipt,
}

impl Endpoint {
    /// The actual renewed handle, subject to the store's generation checks.
    pub fn owner(&self) -> desc::Handle {
        match self.receipt.owner() {
            Some(owner) => owner,
            None => unreachable!("a nonfault receipt returns its handle"),
        }
    }

    /// The immutable state returned by this invocation.
    pub fn state(&self) -> &desc::State {
        match &self.receipt.outcome().resource {
            Some(state) => state,
            None => unreachable!("a nonfault receipt returns its state"),
        }
    }

    /// The terminal coordinate of the returned support.
    pub fn cursor(&self) -> usize {
        self.state().prefix.len()
    }

    /// The readout of this actual immutable endpoint.
    pub fn cursor_is_odd(&self) -> bool {
        !self.cursor().is_multiple_of(2)
    }

    /// Every returned packet and ordered event, without releasing receipt storage.
    pub fn outcome(&self) -> &desc::Outcome {
        self.receipt.outcome()
    }
}

enum Invocation {
    Returned(Endpoint),
    Refused(Endpoint),
    Faulted(Receipt),
}

fn classify(receipt: Receipt) -> Invocation {
    match receipt.outcome().tag {
        desc::Tag::Ok => Invocation::Returned(Endpoint { receipt }),
        desc::Tag::Refusal => Invocation::Refused(Endpoint { receipt }),
        desc::Tag::Fault => Invocation::Faulted(receipt),
    }
}

fn invoke(
    store: &mut desc::Store,
    program: &desc::Program,
    owner: desc::Handle,
    limits: Limits,
) -> Result<Receipt, PrepareError> {
    let prepared = desc::prepared::Prepared::new(store, program, owner, &[], limits)?;
    Ok(prepared.commit())
}

pub(super) trait Invoker {
    type Error;

    fn invoke(
        &mut self,
        store: &mut desc::Store,
        program: &desc::Program,
        owner: desc::Handle,
        limits: Limits,
    ) -> Result<Receipt, PrepareError<Self::Error>>;
}

pub(super) struct Native;

impl Invoker for Native {
    type Error = TryReserveError;

    fn invoke(
        &mut self,
        store: &mut desc::Store,
        program: &desc::Program,
        owner: desc::Handle,
        limits: Limits,
    ) -> Result<Receipt, PrepareError> {
        invoke(store, program, owner, limits)
    }
}

#[expect(
    clippy::large_enum_variant,
    reason = "Both receipts stay inline so reporting introduces no fallible allocation."
)]
enum State<E> {
    NotStarted {
        error: PrepareError<E>,
        attempted: desc::Handle,
    },
    Refused(Endpoint),
    Faulted(Receipt),
    Continued {
        first: Endpoint,
        tail: Result<Invocation, PrepareError<E>>,
    },
}

fn run_state<I: Invoker>(
    prepared: &super::Prepared,
    store: &mut desc::Store,
    owner: desc::Handle,
    limits: Limits,
    invoker: &mut I,
) -> State<I::Error> {
    let first = match invoker.invoke(store, &prepared.first, owner, limits) {
        Err(error) => {
            return State::NotStarted {
                error,
                attempted: owner,
            };
        }
        Ok(receipt) => match classify(receipt) {
            Invocation::Returned(endpoint) => endpoint,
            Invocation::Refused(endpoint) => return State::Refused(endpoint),
            Invocation::Faulted(receipt) => return State::Faulted(receipt),
        },
    };
    let selected = prepared.source.select(&first, first.cursor_is_odd());
    let program = if selected {
        &prepared.when_true
    } else {
        &prepared.when_false
    };
    let tail = match invoker.invoke(store, program, first.owner(), limits) {
        Ok(receipt) => Ok(classify(receipt)),
        Err(error) => Err(error),
    };
    State::Continued { first, tail }
}

fn run<'p, I: Invoker>(
    prepared: &'p super::Prepared,
    store: &mut desc::Store,
    owner: desc::Handle,
    limits: Limits,
    invoker: &mut I,
) -> Execution<'p, I::Error> {
    Execution {
        source: &prepared.source,
        state: run_state(prepared, store, owner, limits, invoker),
    }
}

/// The successful producer's complete record, borrowed from its retained receipt.
///
/// ```compile_fail
/// fn escape(value: &vave::continuation::protected::Retained<'_>)
///     -> vav::record::Record<'static, vave::continuation::protected::Endpoint>
/// {
///     value.record()
/// }
/// ```
pub struct Retained<'p> {
    source: &'p Captured,
    endpoint: &'p Endpoint,
}

impl Retained<'_> {
    /// Bind the actual receipt-backed endpoint as the record's witness.
    pub fn record(&self) -> Record<'_, Endpoint> {
        self.source
            .bind(self.endpoint, self.endpoint.cursor_is_odd())
    }

    /// The producer's historical return, even after a tail stop or later call.
    pub fn endpoint(&self) -> &Endpoint {
        self.endpoint
    }
}

/// An issued execution owning every committed receipt through observation.
///
/// The error parameter follows the backing provider; native execution uses
/// [`TryReserveError`]. Dropping this execution releases its receipts.
///
/// ```compile_fail
/// use vave::{continuation::Prepared, desc::{Handle, Store, prepared::Limits}};
/// fn escape(source: vav::owned::continuation::Captured, store: &mut Store, owner: Handle)
///     -> vave::continuation::protected::Execution<'static>
/// {
///     Prepared::new(source).run_protected(store, owner, Limits { prefix: 2, trace: 4 })
/// }
/// ```
#[must_use = "retain the execution through the protected reporting route"]
pub struct Execution<'p, E = TryReserveError> {
    source: &'p Captured,
    state: State<E>,
}

/// Borrowed observations preserve the execution's complete retained receipts.
pub enum Outcome<'a, E = TryReserveError> {
    /// Preparation returned an error without consuming the attempted handle.
    NotStarted {
        /// The admission, entry-limit, or storage error.
        error: &'a PrepareError<E>,
        /// The attempted handle, which may already be invalid.
        attempted: desc::Handle,
    },
    /// The tail returned its actual endpoint.
    Returned(&'a Endpoint),
    /// The primitive refused with its actual endpoint.
    Refused(&'a Endpoint),
    /// The primitive faulted; writes persist and no authority is returned.
    Faulted(&'a desc::Outcome),
}

impl<E> Execution<'_, E> {
    /// The successful producer exists exactly when its continuation was entered.
    pub fn retained(&self) -> Option<Retained<'_>> {
        match &self.state {
            State::Continued { first, .. } => Some(Retained {
                source: self.source,
                endpoint: first,
            }),
            _ => None,
        }
    }

    /// The invocation whose preparation or execution ended this run.
    pub fn stage(&self) -> Stage {
        match &self.state {
            State::Continued { .. } => Stage::Then,
            _ => Stage::First,
        }
    }

    /// Observe the terminal outcome without detaching any retained producer.
    pub fn outcome(&self) -> Outcome<'_, E> {
        match &self.state {
            State::NotStarted { error, attempted } => Outcome::NotStarted {
                error,
                attempted: *attempted,
            },
            State::Refused(endpoint) => Outcome::Refused(endpoint),
            State::Faulted(receipt) => Outcome::Faulted(receipt.outcome()),
            State::Continued { first, tail } => match tail {
                Err(error) => Outcome::NotStarted {
                    error,
                    attempted: first.owner(),
                },
                Ok(Invocation::Returned(endpoint)) => Outcome::Returned(endpoint),
                Ok(Invocation::Refused(endpoint)) => Outcome::Refused(endpoint),
                Ok(Invocation::Faulted(receipt)) => Outcome::Faulted(receipt.outcome()),
            },
        }
    }
}

#[cfg(test)]
mod tests;

#[allow(dead_code)]
fn protected_result_extraction_root<'a, E>(
    execution: &'a Execution<'_, E>,
) -> (Option<Retained<'a>>, Stage, Outcome<'a, E>) {
    (execution.retained(), execution.stage(), execution.outcome())
}

#[allow(dead_code)]
fn protected_record_extraction_root<'a>(retained: &'a Retained<'_>) -> Record<'a, Endpoint> {
    retained.record()
}

#[allow(dead_code)]
fn protected_endpoint_extraction_root(
    endpoint: &Endpoint,
) -> (desc::Handle, &desc::State, usize, &desc::Outcome) {
    (
        endpoint.owner(),
        endpoint.state(),
        endpoint.cursor(),
        endpoint.outcome(),
    )
}
