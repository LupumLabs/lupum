//! A first-order description interpreter over an owned resource protocol.
//!
//! A [`Program`] is inert syntax over Boolean coordinates. It stores no
//! callback, closure, or trait object. [`evaluate`] is the reference
//! semantics: it threads one resource [`State`] through the steps and returns
//! the complete [`Outcome`], including every returned [`Packet`] and the
//! ordered [`Event`] trace. A [`Store`] owns the resources and hands out
//! one-generation [`Handle`]s bound to that store; running a program consumes
//! the handle and returns the renewed one only when the run returns a
//! resource. [`Once`] suspends a program over a captured handle; entering and
//! discarding consume it, so a second entry does not compile.
//!
//! Reusable descriptions are duplicable: the same program runs on separately
//! supplied handles. Ownership is not duplicable: a moved, stale, or foreign
//! handle is refused, and neither a store nor a suspension can be cloned.
//! Refusal returns the actual state; a fault returns no resource and keeps
//! its visible writes. Coordinate substitution rewrites syntax and copies no
//! handle.
//!
//! The protocol is fixed and small: a resource has a slot identity, an epoch,
//! a written Boolean prefix, a logical allowance, and a live flag. Each
//! successful append raises the epoch, extends the prefix, and spends one
//! allowance. An exhausted allowance or epoch is a refusal that witnesses no
//! transition. The evaluator fails only before the first step runs: for an
//! environment of the wrong length or a closed state.
//!
//! Extraction roots avoid trait objects, early returns inside loops, and
//! enum matches behind borrows, which the pinned translators cannot lower.
//! The process-wide identity mint stays outside those roots.
//!
//! ```
//! use affectio::desc::{Program, Step, Store, Term};
//!
//! let description =
//!     Program::new(1, vec![Step::append(Term::Axis(0)), Step::append(Term::Witness)]).unwrap();
//! let mut store = Store::new().unwrap();
//! let handle = store.allocate(3);
//! let (outcome, renewed) = store.run(&description, handle, &[true]).unwrap();
//! assert_eq!(outcome.history.len(), 2);
//! // Tag `false` and a prefix of length one read `true` at the actual endpoint.
//! assert_eq!(store.view(renewed.unwrap()).unwrap().prefix, [true, true]);
//! // The consumed generation is refused.
//! assert!(store.run(&description, handle, &[true]).is_err());
//! ```

use alloc::vec::Vec;
use core::fmt;
use core::sync::atomic::{AtomicU32, Ordering};

/// A pure or returned-data coordinate expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Term {
    /// A Boolean constant.
    Constant(bool),
    /// A source coordinate, checked by [`Program::new`].
    Axis(usize),
    /// The bit returned by the previous step.
    Last,
    /// The parity of the previous witness tag and the current prefix length.
    Witness,
    /// The parity of the current allowance.
    Allowance,
}

impl Term {
    /// Whether the term reads a returned packet.
    #[must_use]
    pub const fn is_dependent(self) -> bool {
        matches!(self, Self::Last | Self::Witness | Self::Allowance)
    }

    /// Evaluate at a Boolean vertex, against the previous packet and the
    /// current state.
    ///
    /// A returned packet authorizes a read only when its view is the current
    /// state. A view of an earlier endpoint is data, not authority.
    ///
    /// # Errors
    ///
    /// [`TermError::Scope`] if an axis is out of bounds, [`TermError::Prior`]
    /// if a dependent term has no packet, and [`TermError::StaleView`] if the
    /// packet's view is not the current state.
    pub fn evaluate(
        self,
        env: &[bool],
        prior: Option<&Packet>,
        state: &State,
    ) -> Result<bool, TermError> {
        match self {
            Self::Constant(value) => Ok(value),
            Self::Axis(axis) => match env.get(axis) {
                Some(bit) => Ok(*bit),
                None => Err(TermError::Scope),
            },
            Self::Last | Self::Witness | Self::Allowance => {
                let Some(packet) = prior else {
                    return Err(TermError::Prior);
                };
                if !same_state(&packet.view, state) {
                    return Err(TermError::StaleView);
                }
                Ok(read_dependent(self, packet, state))
            }
        }
    }

    /// Substitute source coordinates: `Axis(i)` becomes `sigma[i]`.
    ///
    /// Dependent terms and constants are unchanged.
    #[must_use]
    pub fn reindex(self, sigma: &[Term]) -> Self {
        match self {
            Self::Axis(axis) => match sigma.get(axis) {
                Some(term) => *term,
                None => self,
            },
            _ => self,
        }
    }
}

/// Whether two states are equal, field by field, so that the pinned
/// translators see no library equality on vectors.
fn same_state(left: &State, right: &State) -> bool {
    let mut same = left.key == right.key
        && left.epoch == right.epoch
        && left.allowance == right.allowance
        && left.live == right.live
        && left.prefix.len() == right.prefix.len();
    let mut index = 0;
    while same && index < left.prefix.len() {
        same = left.prefix[index] == right.prefix[index];
        index += 1;
    }
    same
}

/// Read a dependent term against its packet and the current state.
fn read_dependent(term: Term, packet: &Packet, state: &State) -> bool {
    match term {
        Term::Last => packet.value,
        Term::Witness => packet.witness.tag ^ (state.prefix.len() % 2 == 1),
        _ => state.allowance % 2 == 1,
    }
}

/// Read the term of an admitted step: its axis is in range, and a dependent
/// term follows the packet of the previous step.
fn read(term: Term, env: &[bool], prior: &Packet, state: &State) -> bool {
    match term {
        Term::Constant(value) => value,
        Term::Axis(axis) => env[axis],
        _ => read_dependent(term, prior, state),
    }
}

/// A term read failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TermError {
    /// An axis names no coordinate of the environment.
    Scope,
    /// A dependent term has no returned packet to read.
    Prior,
    /// The packet's view is not the current resource state.
    StaleView,
}

impl fmt::Display for TermError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Scope => "term axis is out of bounds",
            Self::Prior => "dependent term has no returned packet",
            Self::StaleView => "stale view cannot authorize a transition",
        })
    }
}

impl core::error::Error for TermError {}

/// The primitive a step invokes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// Append one bit.
    Append,
    /// Append one bit, then refuse with the written state.
    RefuseAfterAppend,
    /// Append one bit, then fault without returning the resource.
    FaultAfterAppend,
}

/// One primitive invocation with its argument term and witness tag.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Step {
    /// The primitive.
    pub kind: Kind,
    /// The argument bit.
    pub term: Term,
    /// A proof-relevant tag carried by the returned witness.
    pub tag: bool,
}

impl Step {
    /// A plain append of `term` with tag `false`.
    #[must_use]
    pub const fn append(term: Term) -> Self {
        Self {
            kind: Kind::Append,
            term,
            tag: false,
        }
    }
}

/// A program was ill-scoped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScopeError {
    /// A step reads an axis beyond the arity.
    Axis,
    /// A dependent term occurs before any returned packet.
    Dependent,
    /// A substitution has the wrong length or names a missing source axis.
    Substitution,
    /// An environment has the wrong length.
    Environment,
}

impl fmt::Display for ScopeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Axis => "step axis exceeds the program arity",
            Self::Dependent => "dependent term precedes returned evidence",
            Self::Substitution => "substitution does not fit the program arity",
            Self::Environment => "environment does not fit the program arity",
        })
    }
}

impl core::error::Error for ScopeError {}

/// Inert program syntax over `arity` Boolean coordinates.
///
/// Programs are `Clone`: a description is duplicable. Duplicating it copies
/// syntax only; every run supplies its own handle. A program is closed: its
/// first step reads no packet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    arity: usize,
    steps: Vec<Step>,
}

impl Program {
    /// Check axes against `arity` and require a returned packet before any
    /// dependent term.
    ///
    /// # Errors
    ///
    /// [`ScopeError::Axis`] or [`ScopeError::Dependent`].
    pub fn new(arity: usize, steps: Vec<Step>) -> Result<Self, ScopeError> {
        let mut index = 0;
        let mut error = None;
        while index < steps.len() && error.is_none() {
            let step = steps[index];
            if let Term::Axis(axis) = step.term
                && axis >= arity
            {
                error = Some(ScopeError::Axis);
            } else if step.term.is_dependent() && index == 0 {
                error = Some(ScopeError::Dependent);
            }
            index += 1;
        }
        match error {
            Some(error) => Err(error),
            None => Ok(Self { arity, steps }),
        }
    }

    /// The empty program: the unit of sequencing.
    #[must_use]
    pub const fn empty(arity: usize) -> Self {
        Self {
            arity,
            steps: Vec::new(),
        }
    }

    /// The number of Boolean coordinates.
    #[must_use]
    pub const fn arity(&self) -> usize {
        self.arity
    }

    /// The steps in execution order.
    #[must_use]
    pub fn steps(&self) -> &[Step] {
        &self.steps
    }

    /// Sequence `next` after this program over the same coordinates.
    ///
    /// Both programs are closed, so the result opens with a step that reads
    /// no packet. Later steps of `next` read the packets this program
    /// returned before them.
    ///
    /// # Errors
    ///
    /// [`ScopeError::Axis`] if the arities differ.
    pub fn then(mut self, next: &Self) -> Result<Self, ScopeError> {
        if self.arity != next.arity {
            return Err(ScopeError::Axis);
        }
        let mut index = 0;
        while index < next.steps.len() {
            self.steps.push(next.steps[index]);
            index += 1;
        }
        Ok(self)
    }

    /// Pull the program back along a substitution from `source_arity`
    /// coordinates: `sigma` gives one source term per coordinate of this
    /// program.
    ///
    /// Only pure syntax changes. Dependent terms, tags, and primitives are
    /// unchanged, and no handle is copied.
    ///
    /// # Errors
    ///
    /// [`ScopeError::Substitution`] if `sigma` does not have `arity` entries,
    /// names an axis beyond `source_arity`, or contains a dependent term.
    pub fn reindex(&self, source_arity: usize, sigma: &[Term]) -> Result<Self, ScopeError> {
        if !substitution_fits(self.arity, source_arity, sigma) {
            return Err(ScopeError::Substitution);
        }
        let mut steps = Vec::new();
        let mut index = 0;
        while index < self.steps.len() {
            let step = self.steps[index];
            steps.push(Step {
                kind: step.kind,
                term: step.term.reindex(sigma),
                tag: step.tag,
            });
            index += 1;
        }
        Ok(Self {
            arity: source_arity,
            steps,
        })
    }
}

/// Whether `sigma` substitutes `arity` coordinates by pure terms over
/// `source_arity` coordinates.
fn substitution_fits(arity: usize, source_arity: usize, sigma: &[Term]) -> bool {
    let mut fits = sigma.len() == arity;
    let mut index = 0;
    while index < sigma.len() && fits {
        let term = sigma[index];
        fits = match term {
            Term::Axis(axis) => axis < source_arity,
            Term::Constant(_) => true,
            _ => false,
        };
        index += 1;
    }
    fits
}

/// The immutable view of a resource at one endpoint.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    /// The resource identity: its slot in the store that allocated it.
    pub key: usize,
    /// The generation, raised by every successful append.
    pub epoch: u64,
    /// The written prefix.
    pub prefix: Vec<bool>,
    /// The remaining logical allowance.
    pub allowance: u64,
    /// Whether the resource is open.
    pub live: bool,
}

impl State {
    /// A fresh open resource with an empty prefix.
    #[must_use]
    pub const fn fresh(key: usize, allowance: u64) -> Self {
        Self {
            key,
            epoch: 0,
            prefix: Vec::new(),
            allowance,
            live: true,
        }
    }
}

/// The computational witness of one step: the epochs before and after, the
/// attempted bit, and the tag. An allowance or epoch refusal witnesses no
/// transition, so its two epochs are equal; a domain refusal or a fault
/// after an append witnesses that append.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Witness {
    /// The epoch before the step.
    pub before: u64,
    /// The epoch after the step.
    pub after: u64,
    /// The bit the step attempted to write.
    pub bit: bool,
    /// The proof-relevant tag of the step.
    pub tag: bool,
}

/// The duplicable half of a returned packet: value, view, and witness.
///
/// The owned half is the actual resource state threaded by the interpreter
/// or the renewed [`Handle`] returned by a [`Store`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Packet {
    /// The returned bit.
    pub value: bool,
    /// The view of the resource after the step.
    pub view: State,
    /// The witness of the step.
    pub witness: Witness,
}

/// A visible action.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// One bit was written to a resource.
    Write {
        /// The resource identity.
        key: usize,
        /// The written bit.
        bit: bool,
    },
    /// The allowance was exhausted; nothing was written.
    RefuseAllowance,
    /// The epoch cannot be raised; nothing was written.
    RefuseEpoch,
    /// The primitive refused after writing.
    RefuseDomain,
    /// The primitive faulted after writing.
    Fault,
    /// A resource was closed with the given number of written bits.
    Close {
        /// The resource identity.
        key: usize,
        /// The length of the written prefix at close.
        written: usize,
    },
}

/// The terminal tag of a run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tag {
    /// Every step returned.
    Ok,
    /// A step refused and returned its actual state.
    Refusal,
    /// A step faulted and returned no resource.
    Fault,
}

/// The complete observation of one run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Outcome {
    /// The terminal tag.
    pub tag: Tag,
    /// Every returned packet, in order. Each packet keeps its complete view,
    /// prefix included, so this storage grows quadratically with the number
    /// of successful appends in one run.
    pub history: Vec<Packet>,
    /// The returned resource, absent after a fault.
    pub resource: Option<State>,
    /// The ordered visible actions.
    pub trace: Vec<Event>,
}

/// A program cannot start.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RunError {
    /// The environment was ill-scoped.
    Scope(ScopeError),
    /// The resource is closed.
    Closed,
}

impl fmt::Display for RunError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Scope(error) => write!(f, "scope: {error}"),
            Self::Closed => f.write_str("resource is closed"),
        }
    }
}

impl core::error::Error for RunError {}

/// The result of one admitted step.
enum StepResult {
    /// The step returned a packet and the next state; the run continues.
    Returned { packet: Packet, next: State },
    /// The step stopped the run with its complete outcome.
    Stopped(Outcome),
}

/// Use `push` because the pinned translators cannot lower `vec!` here.
#[allow(
    clippy::vec_init_then_push,
    reason = "the translators lower push, not the macro"
)]
fn single<T>(item: T) -> Vec<T> {
    let mut items = Vec::new();
    items.push(item);
    items
}

/// A two-element vector in the given order.
fn pair<T>(first: T, second: T) -> Vec<T> {
    let mut items = single(first);
    items.push(second);
    items
}

/// Run one admitted step against a live state.
fn primitive(step: Step, env: &[bool], prior: &Packet, state: State) -> StepResult {
    let bit = read(step.term, env, prior, &state);
    let key = state.key;
    let refusal = if state.allowance == 0 {
        Some(Event::RefuseAllowance)
    } else if state.epoch == u64::MAX {
        Some(Event::RefuseEpoch)
    } else {
        None
    };
    if let Some(event) = refusal {
        let packet = Packet {
            value: bit,
            view: state.clone(),
            witness: Witness {
                before: state.epoch,
                after: state.epoch,
                bit,
                tag: step.tag,
            },
        };
        return StepResult::Stopped(Outcome {
            tag: Tag::Refusal,
            history: single(packet),
            resource: Some(state),
            trace: single(event),
        });
    }
    let before = state.epoch;
    let mut after = state;
    after.epoch = before + 1;
    after.prefix.push(bit);
    after.allowance -= 1;
    let packet = Packet {
        value: bit,
        view: after.clone(),
        witness: Witness {
            before,
            after: after.epoch,
            bit,
            tag: step.tag,
        },
    };
    let write = Event::Write { key, bit };
    match step.kind {
        Kind::Append => StepResult::Returned {
            packet,
            next: after,
        },
        Kind::RefuseAfterAppend => StepResult::Stopped(Outcome {
            tag: Tag::Refusal,
            history: single(packet),
            resource: Some(after),
            trace: pair(write, Event::RefuseDomain),
        }),
        Kind::FaultAfterAppend => StepResult::Stopped(Outcome {
            tag: Tag::Fault,
            history: Vec::new(),
            resource: None,
            trace: pair(write, Event::Fault),
        }),
    }
}

/// The reference semantics: thread `state` through every step.
///
/// The continuation of each step is the rest of the program. It reads the
/// actual returned packet and receives the actual returned state. A refusal
/// or fault stops the run; nothing later executes. Every packet that a step
/// returned is kept, whatever stops the run.
///
/// # Errors
///
/// Only before the first step runs: [`RunError::Scope`] if `env` does not
/// fit the arity, and [`RunError::Closed`] if the state is closed.
pub fn evaluate(program: &Program, env: &[bool], state: State) -> Result<Outcome, RunError> {
    if env.len() != program.arity {
        return Err(RunError::Scope(ScopeError::Environment));
    }
    if !state.live {
        return Err(RunError::Closed);
    }
    Ok(run_admitted(program, env, state))
}

/// Run an admitted program at a fitting environment on a live state.
fn run_admitted(program: &Program, env: &[bool], state: State) -> Outcome {
    let mut current = state;
    // The seed packet stands for "no step ran": a closed program never reads it.
    let mut prior = Packet {
        value: false,
        view: current.clone(),
        witness: Witness {
            before: current.epoch,
            after: current.epoch,
            bit: false,
            tag: false,
        },
    };
    let mut history: Vec<Packet> = Vec::new();
    let mut trace: Vec<Event> = Vec::new();
    let mut index = 0;
    let mut stopped: Option<Outcome> = None;
    while index < program.steps.len() && stopped.is_none() {
        match primitive(program.steps[index], env, &prior, current.clone()) {
            StepResult::Returned { packet, next } => {
                trace.push(Event::Write {
                    key: next.key,
                    bit: packet.value,
                });
                history.push(packet.clone());
                prior = packet;
                current = next;
            }
            StepResult::Stopped(outcome) => {
                append_all(&mut trace, &outcome.trace);
                append_packets(&mut history, &outcome.history);
                stopped = Some(outcome);
            }
        }
        index += 1;
    }
    match stopped {
        Some(mut outcome) => {
            outcome.history = history;
            outcome.trace = trace;
            outcome
        }
        None => Outcome {
            tag: Tag::Ok,
            history,
            resource: Some(current),
            trace,
        },
    }
}

fn append_all(trace: &mut Vec<Event>, events: &[Event]) {
    let mut index = 0;
    while index < events.len() {
        trace.push(events[index]);
        index += 1;
    }
}

fn append_packets(history: &mut Vec<Packet>, packets: &[Packet]) {
    let mut index = 0;
    while index < packets.len() {
        history.push(packets[index].clone());
        index += 1;
    }
}

/// A one-generation ownership token for a resource in the store that
/// minted it.
///
/// The token is `Copy` so that it can be named after it was consumed; the
/// store refuses a consumed generation and every other store refuses the
/// token. A copy of a current token acts with its authority until the
/// generation advances; every copy of a consumed generation is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Handle {
    store: u32,
    key: usize,
    lease: u64,
}

/// The store refused an ownership token or a store could not be minted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The token was minted by another store.
    Foreign,
    /// The token's generation was consumed by an earlier move.
    Stale,
    /// The resource is closed.
    Closed,
    /// The identity mint or the generation counter cannot advance further.
    Exhausted,
    /// The program cannot start.
    Run(RunError),
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Foreign => f.write_str("handle was minted by another store"),
            Self::Stale => f.write_str("stale or moved ownership handle"),
            Self::Closed => f.write_str("resource has been closed"),
            Self::Exhausted => f.write_str("identity or generation counter is exhausted"),
            Self::Run(error) => write!(f, "run: {error}"),
        }
    }
}

impl core::error::Error for Refusal {}

/// The next store identity in this process. It only advances, and it never
/// wraps: minting refuses at the last identity.
static NEXT_STORE: AtomicU32 = AtomicU32::new(0);

fn mint_identity(counter: &AtomicU32) -> Result<u32, Refusal> {
    // Relaxed suffices: minting an identity publishes no resource data.
    counter
        .try_update(Ordering::Relaxed, Ordering::Relaxed, |current| {
            current.checked_add(1)
        })
        .map_err(|_| Refusal::Exhausted)
}

/// The owner of resources and generations, with the store-wide trace.
///
/// A store is not `Clone`: duplicating it would duplicate every current
/// generation. Each store carries a distinct identity in this process, and
/// its handles carry that identity.
#[derive(Debug, PartialEq, Eq)]
pub struct Store {
    identity: u32,
    resources: Vec<State>,
    leases: Vec<u64>,
    trace: Vec<Event>,
}

impl Store {
    /// An empty store with a fresh identity.
    ///
    /// # Errors
    ///
    /// [`Refusal::Exhausted`] once every identity of this process is spent;
    /// identities are never reused.
    pub fn new() -> Result<Self, Refusal> {
        Ok(Self {
            identity: mint_identity(&NEXT_STORE)?,
            resources: Vec::new(),
            leases: Vec::new(),
            trace: Vec::new(),
        })
    }

    /// Allocate a fresh open resource and return its first-generation handle.
    pub fn allocate(&mut self, allowance: u64) -> Handle {
        let key = self.resources.len();
        self.resources.push(State::fresh(key, allowance));
        self.leases.push(0);
        Handle {
            store: self.identity,
            key,
            lease: 0,
        }
    }

    /// The store-wide ordered trace.
    #[must_use]
    pub fn trace(&self) -> &[Event] {
        &self.trace
    }

    /// The current view of a resource, if the handle is current.
    ///
    /// # Errors
    ///
    /// [`Refusal::Foreign`], [`Refusal::Stale`], or [`Refusal::Closed`].
    pub fn view(&self, handle: Handle) -> Result<&State, Refusal> {
        if handle.store != self.identity {
            return Err(Refusal::Foreign);
        }
        match self.leases.get(handle.key) {
            Some(lease) if *lease == handle.lease => {}
            _ => return Err(Refusal::Stale),
        }
        let state = &self.resources[handle.key];
        if !state.live {
            return Err(Refusal::Closed);
        }
        Ok(state)
    }

    /// Consume the handle and return the next generation.
    ///
    /// # Errors
    ///
    /// [`Refusal::Foreign`], [`Refusal::Stale`], [`Refusal::Closed`], or
    /// [`Refusal::Exhausted`]; a refused handle is not consumed.
    pub fn advance(&mut self, handle: Handle) -> Result<Handle, Refusal> {
        let _ = self.view(handle)?;
        let Some(lease) = handle.lease.checked_add(1) else {
            return Err(Refusal::Exhausted);
        };
        self.leases[handle.key] = lease;
        Ok(Handle {
            store: self.identity,
            key: handle.key,
            lease,
        })
    }

    /// Run a program on the resource the handle owns.
    ///
    /// A refused handle or environment consumes nothing. An accepted handle
    /// is consumed even when the run refuses or faults. On a returned
    /// resource the renewed handle owns the actual endpoint. After a fault the
    /// store keeps the visible writes, no handle is returned, and no later
    /// handle reaches the resource.
    ///
    /// # Errors
    ///
    /// The refusals of [`Store::advance`], or [`Refusal::Run`] for an
    /// environment that does not fit the program.
    pub fn run(
        &mut self,
        program: &Program,
        handle: Handle,
        env: &[bool],
    ) -> Result<(Outcome, Option<Handle>), Refusal> {
        let state = self.view(handle)?.clone();
        if env.len() != program.arity {
            return Err(Refusal::Run(RunError::Scope(ScopeError::Environment)));
        }
        let renewed = self.advance(handle)?;
        let Outcome {
            tag,
            history,
            resource,
            trace,
        } = run_admitted(program, env, state);
        append_all(&mut self.trace, &trace);
        match resource {
            Some(state) => {
                self.resources[handle.key] = state.clone();
                let outcome = Outcome {
                    tag,
                    history,
                    resource: Some(state),
                    trace,
                };
                Ok((outcome, Some(renewed)))
            }
            None => {
                let outcome = Outcome {
                    tag,
                    history,
                    resource: None,
                    trace,
                };
                self.resources[handle.key] =
                    private_after_fault(&outcome, &self.resources[handle.key]);
                Ok((outcome, None))
            }
        }
    }

    /// Close the resource the handle owns, recording a visible close.
    ///
    /// # Errors
    ///
    /// The refusals of [`Store::advance`].
    pub fn close(&mut self, handle: Handle) -> Result<(), Refusal> {
        let _ = self.advance(handle)?;
        let state = &mut self.resources[handle.key];
        state.live = false;
        self.trace.push(Event::Close {
            key: state.key,
            written: state.prefix.len(),
        });
        Ok(())
    }
}

/// The private state after a fault: every visible write persists.
fn private_after_fault(outcome: &Outcome, before: &State) -> State {
    let mut state = before.clone();
    let mut index = 0;
    while index < outcome.trace.len() {
        let event = outcome.trace[index];
        if let Event::Write { bit, .. } = event {
            state.epoch = state.epoch.saturating_add(1);
            state.prefix.push(bit);
            state.allowance = state.allowance.saturating_sub(1);
        }
        index += 1;
    }
    state
}

/// A one-entry suspension of a program over a captured handle.
///
/// Construction validates the environment, then moves the handle into the
/// suspension. [`Once::force`] and [`Once::discard`] consume the suspension,
/// so exactly one of them runs and neither runs twice. A refused entry or
/// discard hands the suspension back with the refusal, so the captured owner
/// is not lost. The suspension is not `Clone`:
///
/// ```compile_fail,E0599
/// use affectio::desc::{Once, Program, Store};
/// let mut store = Store::new().unwrap();
/// let handle = store.allocate(2);
/// let once = Once::suspend(&mut store, Program::empty(0), handle, Vec::new()).unwrap();
/// let copy = once.clone();
/// ```
///
/// ```compile_fail,E0382
/// use affectio::desc::{Once, Program, Store, Term, Step};
/// let mut store = Store::new().unwrap();
/// let handle = store.allocate(2);
/// let program = Program::new(0, vec![Step::append(Term::Constant(true))]).unwrap();
/// let once = Once::suspend(&mut store, program, handle, Vec::new()).unwrap();
/// let _ = once.force(&mut store);
/// let _ = once.force(&mut store);
/// ```
///
/// ```compile_fail,E0382
/// use affectio::desc::{Once, Program, Store};
/// let mut store = Store::new().unwrap();
/// let handle = store.allocate(2);
/// let once = Once::suspend(&mut store, Program::empty(0), handle, Vec::new()).unwrap();
/// let _ = once.discard(&mut store);
/// let _ = once.force(&mut store);
/// ```
#[derive(Debug, PartialEq, Eq)]
#[must_use = "a suspension owns a handle; force it, discard it, or return it"]
pub struct Once {
    program: Program,
    handle: Handle,
    env: Vec<bool>,
}

impl Once {
    /// Move the handle into a suspension of `program` at `env`.
    ///
    /// The original handle is consumed: the store refuses it afterwards. A
    /// refused handle or environment consumes nothing.
    ///
    /// # Errors
    ///
    /// The refusals of [`Store::advance`], or [`Refusal::Run`] for an
    /// environment that does not fit the program.
    pub fn suspend(
        store: &mut Store,
        program: Program,
        handle: Handle,
        env: Vec<bool>,
    ) -> Result<Self, Refusal> {
        if env.len() != program.arity {
            return Err(Refusal::Run(RunError::Scope(ScopeError::Environment)));
        }
        let handle = store.advance(handle)?;
        Ok(Self {
            program,
            handle,
            env,
        })
    }

    /// The suspended program.
    #[must_use]
    pub const fn program(&self) -> &Program {
        &self.program
    }

    /// Enter the suspension once.
    ///
    /// # Errors
    ///
    /// The refusals of [`Store::run`], with the unentered suspension.
    pub fn force(self, store: &mut Store) -> Result<(Outcome, Option<Handle>), (Refusal, Self)> {
        match store.run(&self.program, self.handle, &self.env) {
            Ok(entered) => Ok(entered),
            Err(refusal) => Err((refusal, self)),
        }
    }

    /// Dispose of the suspension without entering it: close the captured
    /// resource visibly.
    ///
    /// # Errors
    ///
    /// The refusals of [`Store::close`], with the undisposed suspension.
    pub fn discard(self, store: &mut Store) -> Result<(), (Refusal, Self)> {
        match store.close(self.handle) {
            Ok(()) => Ok(()),
            Err(refusal) => Err((refusal, self)),
        }
    }
}

// Each extraction root delegates to one public operation. The pinned
// translators select them by name; `Store::new` stays outside because its
// identity mint is an atomic.
#[allow(dead_code)]
fn desc_term_evaluate_extraction_root(
    term: Term,
    env: &[bool],
    prior: Option<&Packet>,
    state: &State,
) -> Result<bool, TermError> {
    term.evaluate(env, prior, state)
}

#[allow(dead_code)]
fn desc_term_reindex_extraction_root(term: Term, sigma: &[Term]) -> Term {
    term.reindex(sigma)
}

#[allow(dead_code)]
fn desc_program_new_extraction_root(arity: usize, steps: Vec<Step>) -> Result<Program, ScopeError> {
    Program::new(arity, steps)
}

#[allow(dead_code)]
fn desc_program_then_extraction_root(
    program: Program,
    next: &Program,
) -> Result<Program, ScopeError> {
    program.then(next)
}

#[allow(dead_code)]
fn desc_program_reindex_extraction_root(
    program: &Program,
    source_arity: usize,
    sigma: &[Term],
) -> Result<Program, ScopeError> {
    program.reindex(source_arity, sigma)
}

#[allow(dead_code)]
fn desc_evaluate_extraction_root(
    program: &Program,
    env: &[bool],
    state: State,
) -> Result<Outcome, RunError> {
    evaluate(program, env, state)
}

#[allow(dead_code)]
fn desc_store_allocate_extraction_root(store: &mut Store, allowance: u64) -> Handle {
    store.allocate(allowance)
}

#[allow(dead_code)]
fn desc_store_view_extraction_root(store: &Store, handle: Handle) -> Result<&State, Refusal> {
    store.view(handle)
}

#[allow(dead_code)]
fn desc_store_advance_extraction_root(
    store: &mut Store,
    handle: Handle,
) -> Result<Handle, Refusal> {
    store.advance(handle)
}

#[allow(dead_code)]
fn desc_store_run_extraction_root(
    store: &mut Store,
    program: &Program,
    handle: Handle,
    env: &[bool],
) -> Result<(Outcome, Option<Handle>), Refusal> {
    store.run(program, handle, env)
}

#[allow(dead_code)]
fn desc_store_close_extraction_root(store: &mut Store, handle: Handle) -> Result<(), Refusal> {
    store.close(handle)
}

#[allow(dead_code)]
fn desc_once_suspend_extraction_root(
    store: &mut Store,
    program: Program,
    handle: Handle,
    env: Vec<bool>,
) -> Result<Once, Refusal> {
    Once::suspend(store, program, handle, env)
}

#[allow(dead_code)]
fn desc_once_force_extraction_root(
    once: Once,
    store: &mut Store,
) -> Result<(Outcome, Option<Handle>), (Refusal, Once)> {
    once.force(store)
}

#[allow(dead_code)]
fn desc_once_discard_extraction_root(once: Once, store: &mut Store) -> Result<(), (Refusal, Once)> {
    once.discard(store)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fault_keeps_private_writes_without_issuing_a_handle() {
        // A fault keeps its visible writes in the private state, which no
        // later handle reaches.
        let description = Program::new(
            0,
            alloc::vec![Step {
                kind: Kind::FaultAfterAppend,
                term: Term::Constant(true),
                tag: false,
            }],
        )
        .unwrap();
        let mut store = Store::new().unwrap();
        let handle = store.allocate(2);
        let (outcome, renewed) = store.run(&description, handle, &[]).unwrap();
        assert_eq!(outcome.tag, Tag::Fault);
        assert_eq!(renewed, None);
        let private = &store.resources[0];
        assert_eq!(private.prefix, [true]);
        assert_eq!(private.epoch, 1);
        assert_eq!(private.allowance, 1);
        assert!(private.live);
        // The generation the run minted was never issued.
        assert_eq!(store.leases[0], 1);
        assert_eq!(store.view(handle), Err(Refusal::Stale));
    }

    #[test]
    fn identity_mint_stays_exhausted_without_wrapping() {
        let counter = AtomicU32::new(u32::MAX - 1);
        assert_eq!(mint_identity(&counter), Ok(u32::MAX - 1));
        assert_eq!(mint_identity(&counter), Err(Refusal::Exhausted));
        assert_eq!(mint_identity(&counter), Err(Refusal::Exhausted));
        assert_eq!(counter.load(Ordering::Relaxed), u32::MAX);
    }

    #[test]
    fn stores_have_distinct_identities() {
        let first = Store::new().unwrap();
        let second = Store::new().unwrap();
        assert_ne!(first.identity, second.identity);
    }
}

// Keep the existing extraction source locations stable.
pub mod prepared;
