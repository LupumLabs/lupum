//! A prepared single-step transition with an allocation-free commit.
//!
//! Preparation leaves the store and handle unchanged. It constructs the complete
//! outcome, private endpoint, and cumulative trace before consuming authority.
//! Commit moves those buffers and retains the displaced buffers in its receipt;
//! neither allocation nor deallocation occurs until the caller releases owners.
//! The opt-in [`bank`] route validates pre-acquired backing and supports explicit
//! cancellation and receipt retirement without heap activity.
//!
//! This relies on the description protocol having no external effects. It is
//! not a preparation protocol for arbitrary I/O. Allocators may still abort
//! during heap-backed preparation; successful preparation protects its own commit.

use alloc::collections::TryReserveError;
use alloc::vec::Vec;
use core::{fmt, mem};

use super::{Event, Handle, Kind, Outcome, Packet, Program, Refusal, RunError, ScopeError};
use super::{State, Store, Tag, Term, Witness};

pub mod bank;

/// Bounds on the resulting prefix and cumulative store trace, measured in entries.
///
/// These bound copying work and requested vector lengths, not allocator overhead,
/// stack space, previously retained receipts, or a process-wide memory budget.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Maximum prefix length, including a write performed by this step.
    pub prefix: usize,
    /// Maximum cumulative trace length, including this step's events.
    pub trace: usize,
}

/// Preparation failed before consuming authority.
///
/// The storage error belongs to the backing provider; heap preparation uses
/// [`TryReserveError`]. Other variants are independent of that provider.
#[derive(Debug)]
pub enum PrepareError<E = TryReserveError> {
    /// The handle or environment was refused by the existing protocol.
    Refused(Refusal),
    /// The source must contain exactly one closed step.
    StepCount,
    /// The resulting prefix would exceed its limit or the machine length bound.
    PrefixLimit,
    /// The cumulative trace would exceed its limit or the machine length bound.
    TraceLimit,
    /// The backing provider rejected a vector reservation.
    Storage(E),
}

impl<E: fmt::Display> fmt::Display for PrepareError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Refused(error) => write!(f, "prepare: {error}"),
            Self::StepCount => f.write_str("preparation requires exactly one step"),
            Self::PrefixLimit => f.write_str("prepared prefix exceeds its limit"),
            Self::TraceLimit => f.write_str("prepared store trace exceeds its limit"),
            Self::Storage(error) => write!(f, "prepared storage: {error}"),
        }
    }
}

impl<E: core::error::Error + 'static> core::error::Error for PrepareError<E> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Refused(error) => Some(error),
            Self::Storage(error) => Some(error),
            _ => None,
        }
    }
}

/// An exclusive, uncommitted transition. Dropping it consumes no authority.
///
/// The store borrow prevents the admitted generation from changing before
/// commit. No predicted outcome or renewed handle is exposed before commit.
///
/// ```compile_fail,E0499
/// use affectio::desc::{Program, Step, Store, Term};
/// use affectio::desc::prepared::{Limits, Prepared};
/// let mut store = Store::new().unwrap();
/// let handle = store.allocate(2);
/// let program = Program::new(0, vec![Step::append(Term::Constant(true))]).unwrap();
/// let prepared = Prepared::new(&mut store, &program, handle, &[],
///     Limits { prefix: 1, trace: 1 }).unwrap();
/// store.advance(handle).unwrap();
/// let receipt = prepared.commit();
/// ```
///
/// ```compile_fail,E0382
/// use affectio::desc::{Program, Step, Store, Term};
/// use affectio::desc::prepared::{Limits, Prepared};
/// let mut store = Store::new().unwrap();
/// let handle = store.allocate(2);
/// let program = Program::new(0, vec![Step::append(Term::Constant(true))]).unwrap();
/// let prepared = Prepared::new(&mut store, &program, handle, &[],
///     Limits { prefix: 1, trace: 1 }).unwrap();
/// let first = prepared.commit();
/// let second = prepared.commit();
/// ```
#[must_use = "commit the prepared transition or drop it to leave the store unchanged"]
pub struct Prepared<'a> {
    store: &'a mut Store,
    renewed: Handle,
    state: State,
    trace: Vec<Event>,
    outcome: Outcome,
}

impl<'a> Prepared<'a> {
    /// Prepare the complete transition using fallible storage reservations.
    ///
    /// Handle, environment, and generation errors precede the step-count and
    /// resource checks. Limits are checked before allocating any buffers.
    /// Preparation and cancellation can allocate or release storage.
    ///
    /// # Errors
    ///
    /// [`PrepareError`] leaves the original handle and store unchanged.
    pub fn new(
        store: &'a mut Store,
        program: &Program,
        handle: Handle,
        env: &[bool],
        limits: Limits,
    ) -> Result<Self, PrepareError> {
        prepare(store, program, handle, env, limits, &mut Heap)
    }

    /// Consume authority and hand off the complete receipt without heap activity.
    ///
    /// The exclusive borrow and private construction establish every index and
    /// generation used here. The caller must retain the receipt through any
    /// protected reporting route; dropping it releases storage.
    pub fn commit(self) -> Receipt {
        let Self {
            store,
            renewed,
            state,
            trace,
            outcome,
        } = self;
        store.leases[renewed.key] = renewed.lease;
        let retired_state = mem::replace(&mut store.resources[renewed.key], state);
        let retired_trace = mem::replace(&mut store.trace, trace);
        let owner = if outcome.resource.is_some() {
            Some(renewed)
        } else {
            None
        };
        Receipt {
            outcome,
            owner,
            retired_state,
            retired_trace,
        }
    }
}

/// A complete committed outcome and the storage displaced by its transition.
///
/// Historical buffers carry no authority. They remain private, including on
/// fault. Moving or borrowing this owner performs no heap activity; dropping it
/// or calling [`Self::into_parts`] releases the displaced buffers.
#[must_use = "retain the receipt through the protected reporting route"]
pub struct Receipt {
    outcome: Outcome,
    owner: Option<Handle>,
    retired_state: State,
    retired_trace: Vec<Event>,
}

impl Receipt {
    /// The actual complete outcome, including every packet and ordered event.
    #[must_use]
    pub fn outcome(&self) -> &Outcome {
        &self.outcome
    }

    /// The renewed generation, absent on fault and stale after any later move.
    #[must_use]
    pub const fn owner(&self) -> Option<Handle> {
        self.owner
    }

    /// Release the displaced buffers and transfer the existing interpreter result.
    ///
    /// This may deallocate and therefore ends the protected handoff route.
    #[must_use]
    pub fn into_parts(self) -> (Outcome, Option<Handle>) {
        let Self {
            outcome,
            owner,
            retired_state,
            retired_trace,
        } = self;
        drop(retired_state);
        drop(retired_trace);
        (outcome, owner)
    }
}

// Success returns an empty vector backed for at least the requested length.
// Errors may consume allocator resources but cannot change protocol state.
trait Reservation {
    type Error;
    fn booleans(&mut self, length: usize) -> Result<Vec<bool>, Self::Error>;
    fn events(&mut self, length: usize) -> Result<Vec<Event>, Self::Error>;
    fn packets(&mut self, length: usize) -> Result<Vec<Packet>, Self::Error>;
}

struct Heap;

impl Reservation for Heap {
    type Error = TryReserveError;

    fn booleans(&mut self, length: usize) -> Result<Vec<bool>, Self::Error> {
        Self::vector(length)
    }

    fn events(&mut self, length: usize) -> Result<Vec<Event>, Self::Error> {
        Self::vector(length)
    }

    fn packets(&mut self, length: usize) -> Result<Vec<Packet>, Self::Error> {
        Self::vector(length)
    }
}

impl Heap {
    fn vector<T>(length: usize) -> Result<Vec<T>, TryReserveError> {
        let mut values = Vec::new();
        values.try_reserve_exact(length)?;
        Ok(values)
    }
}

// Scalar pushes preserve the acquired allocation when the admitted length fits.
fn append_copy<T: Copy>(mut values: Vec<T>, source: &[T]) -> Vec<T> {
    let mut index = 0;
    while index < source.len() {
        values.push(source[index]);
        index += 1;
    }
    values
}

fn copy_state<R: Reservation>(
    state: &State,
    storage: &mut R,
) -> Result<State, PrepareError<R::Error>> {
    let prefix = reservation_result(storage.booleans(state.prefix.len()))?;
    let prefix = append_copy(prefix, &state.prefix);
    Ok(State {
        key: state.key,
        epoch: state.epoch,
        prefix,
        allowance: state.allowance,
        live: state.live,
    })
}

fn reservation_result<T, E>(result: Result<Vec<T>, E>) -> Result<Vec<T>, PrepareError<E>> {
    match result {
        Ok(values) => Ok(values),
        Err(error) => Err(PrepareError::Storage(error)),
    }
}

struct Admission {
    renewed: Handle,
    step: super::Step,
    bit: bool,
    refusal: Option<Event>,
    prefix_length: usize,
    trace_length: usize,
    event_count: usize,
}

fn admit<E>(
    store: &Store,
    program: &Program,
    handle: Handle,
    env: &[bool],
    limits: Limits,
) -> Result<Admission, PrepareError<E>> {
    let before = match store.view(handle) {
        Ok(state) => state,
        Err(error) => return Err(PrepareError::Refused(error)),
    };
    if env.len() != program.arity {
        return Err(PrepareError::Refused(Refusal::Run(RunError::Scope(
            ScopeError::Environment,
        ))));
    }
    let lease = match handle.lease.checked_add(1) {
        Some(lease) => lease,
        None => return Err(PrepareError::Refused(Refusal::Exhausted)),
    };
    if program.steps.len() != 1 {
        return Err(PrepareError::StepCount);
    }
    let step = program.steps[0];
    let bit = closed_argument(step.term, env);
    let refusal = initial_refusal(before.allowance, before.epoch);
    let writes = refusal.is_none();
    let event_count = event_count(writes, step.kind);
    let prefix_length =
        match bounded_length(before.prefix.len(), usize::from(writes), limits.prefix) {
            Some(length) => length,
            None => return Err(PrepareError::PrefixLimit),
        };
    let trace_length = match bounded_length(store.trace.len(), event_count, limits.trace) {
        Some(length) => length,
        None => return Err(PrepareError::TraceLimit),
    };

    Ok(Admission {
        renewed: Handle { lease, ..handle },
        step,
        bit,
        refusal,
        prefix_length,
        trace_length,
        event_count,
    })
}

fn closed_argument(term: Term, env: &[bool]) -> bool {
    match term {
        Term::Constant(bit) => bit,
        Term::Axis(axis) => env[axis],
        Term::Last | Term::Witness | Term::Allowance => {
            unreachable!("a closed single-step program has no dependent term")
        }
    }
}

fn initial_refusal(allowance: u64, epoch: u64) -> Option<Event> {
    if allowance == 0 {
        Some(Event::RefuseAllowance)
    } else if epoch == u64::MAX {
        Some(Event::RefuseEpoch)
    } else {
        None
    }
}

#[expect(
    clippy::manual_filter,
    reason = "the pinned extractor has no Option::filter or residual model"
)]
fn bounded_length(length: usize, extra: usize, limit: usize) -> Option<usize> {
    match length.checked_add(extra) {
        Some(total) => {
            if total <= limit {
                Some(total)
            } else {
                None
            }
        }
        None => None,
    }
}

fn event_count(writes: bool, kind: Kind) -> usize {
    if writes && kind != Kind::Append { 2 } else { 1 }
}

fn fill_prefix(mut prefix: Vec<bool>, before: &[bool], writes: bool, bit: bool) -> Vec<bool> {
    prefix = append_copy(prefix, before);
    if writes {
        prefix.push(bit);
    }
    prefix
}

fn fill_trace(
    mut trace: Vec<Event>,
    refusal: Option<Event>,
    key: usize,
    kind: Kind,
    bit: bool,
) -> (Tag, Vec<Event>) {
    let tag = if let Some(event) = refusal {
        trace.push(event);
        Tag::Refusal
    } else {
        trace.push(Event::Write { key, bit });
        match kind {
            Kind::Append => Tag::Ok,
            Kind::RefuseAfterAppend => {
                trace.push(Event::RefuseDomain);
                Tag::Refusal
            }
            Kind::FaultAfterAppend => {
                trace.push(Event::Fault);
                Tag::Fault
            }
        }
    };
    (tag, trace)
}

fn fill_cumulative<R: Reservation>(
    storage: &mut R,
    length: usize,
    before: &[Event],
    extra: &[Event],
) -> Result<Vec<Event>, PrepareError<R::Error>> {
    let values = reservation_result(storage.events(length))?;
    let values = append_copy(values, before);
    Ok(append_copy(values, extra))
}

struct Materialized {
    renewed: Handle,
    state: State,
    trace: Vec<Event>,
    outcome: Outcome,
}

#[expect(
    clippy::question_mark,
    reason = "the pinned extractor cannot reconstruct the residual of this returned borrow"
)]
fn prepare<'a, R: Reservation>(
    store: &'a mut Store,
    program: &Program,
    handle: Handle,
    env: &[bool],
    limits: Limits,
    storage: &mut R,
) -> Result<Prepared<'a>, PrepareError<R::Error>> {
    let ready = match materialize(store, program, handle, env, limits, storage) {
        Ok(ready) => ready,
        Err(error) => return Err(error),
    };
    Ok(Prepared {
        store,
        renewed: ready.renewed,
        state: ready.state,
        trace: ready.trace,
        outcome: ready.outcome,
    })
}

fn materialize<R: Reservation>(
    store: &Store,
    program: &Program,
    handle: Handle,
    env: &[bool],
    limits: Limits,
    storage: &mut R,
) -> Result<Materialized, PrepareError<R::Error>> {
    let Admission {
        renewed,
        step,
        bit,
        refusal,
        prefix_length,
        trace_length,
        event_count,
    } = admit::<R::Error>(store, program, handle, env, limits)?;
    let before = &store.resources[handle.key];
    let writes = refusal.is_none();
    let prefix = reservation_result(storage.booleans(prefix_length))?;
    let prefix = fill_prefix(prefix, &before.prefix, writes, bit);
    let state = State {
        key: before.key,
        epoch: before.epoch + u64::from(writes),
        prefix,
        allowance: before.allowance - u64::from(writes),
        live: before.live,
    };
    let trace = reservation_result(storage.events(event_count))?;
    let (tag, trace) = fill_trace(trace, refusal, before.key, step.kind, bit);
    let (history, resource) = if tag == Tag::Fault {
        (Vec::new(), None)
    } else {
        let mut history = reservation_result(storage.packets(1))?;
        history.push(Packet {
            value: bit,
            view: copy_state(&state, storage)?,
            witness: Witness {
                before: before.epoch,
                after: state.epoch,
                bit,
                tag: step.tag,
            },
        });
        (history, Some(copy_state(&state, storage)?))
    };
    let cumulative = fill_cumulative(storage, trace_length, &store.trace, &trace)?;
    let outcome = Outcome {
        tag,
        history,
        resource,
        trace,
    };
    Ok(Materialized {
        renewed,
        state,
        trace: cumulative,
        outcome,
    })
}

#[cfg(test)]
mod tests;

#[allow(dead_code)]
fn prepared_commit_extraction_root(prepared: Prepared<'_>) -> Receipt {
    prepared.commit()
}

#[allow(dead_code)]
fn receipt_outcome_extraction_root(receipt: &Receipt) -> &Outcome {
    receipt.outcome()
}

#[allow(dead_code)]
fn receipt_owner_extraction_root(receipt: &Receipt) -> Option<Handle> {
    receipt.owner()
}

#[allow(dead_code)]
fn prepared_factory_extraction_root<'a, R: Reservation>(
    store: &'a mut Store,
    program: &Program,
    handle: Handle,
    env: &[bool],
    limits: Limits,
    storage: &mut R,
) -> Result<Prepared<'a>, PrepareError<R::Error>> {
    prepare(store, program, handle, env, limits, storage)
}
