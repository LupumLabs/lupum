//! Bounded, action-labelled exploration of caller-defined state models.
//!
//! [`check`] visits every reachable state in breadth-first discovery order and
//! checks an [`Invariant`] at each discovery. Each expanded state without a step
//! is tested against a [`Final`] designation. It returns [`Outcome::Complete`],
//! a replayable [`Outcome::Violation`] or [`Outcome::Stuck`], or
//! [`Outcome::Incomplete`]. Completion is relative to the supplied model:
//! Minerva cannot detect an omitted outcome.
//!
//! The semantic reference is `MinervaOrder.Spine.LTS`, its labelled `Path`, and
//! the outgoing-completeness obligation in `Spine.Checked.Enumerator`. The
//! explorer is extracted through Charon and Aeneas; `MinervaExtract.Kripke`
//! proves at the generated code, under stated totality and equality premises,
//! that a complete run covers every enumerated reachable state, that the
//! designation accepts every such state without an enumerated step, and that a
//! violation or stuck trace is a real enumerated path. Translation adequacy remains
//! assumed. The result establishes neither provider guarantees nor production
//! authority.
//!
//! Model state retains everything that changes future behavior or the invariant.
//! An actor's observations may be a projection of that state; equal observations
//! do not license merging states. History-sensitive safety can use a passive
//! monitor in the state. Resource counters that enable actions are protocol state.
//!
//! # Internal fixture (external access is rejected)
//!
//! ```compile_fail,E0603
//! use core::convert::Infallible;
//! use minerva::kripke::{Final, Limits, Model, Outcome, Successor, check_with};
//!
//! struct Permit;
//! impl Model for Permit {
//!     type State = bool;
//!     type Action = &'static str;
//!     type Error = Infallible;
//!     fn initial(&self, index: usize) -> Result<Option<bool>, Infallible> {
//!         Ok((index == 0).then_some(false))
//!     }
//!     fn successor(&self, spent: &bool, index: usize)
//!         -> Result<Successor<bool, Self::Action>, Infallible>
//!     {
//!         Ok(if index != 0 { Successor::End }
//!            else if *spent { Successor::Disabled }
//!            else { Successor::Step { action: "consume", state: true } })
//!     }
//! }
//! // The spent permit is the one designated final state.
//! struct Spent;
//! impl Final<bool> for Spent {
//!     type Refusal = ();
//!     fn accepts(&self, spent: &bool) -> Result<(), ()> {
//!         if *spent { Ok(()) } else { Err(()) }
//!     }
//! }
//! let limits = Limits { states: 2, edges: 1, work: 32, trace_links: 1 };
//! let result = check_with(&Permit, &Spent, limits, |_| Ok::<(), Infallible>(()), || false);
//! assert!(matches!(result, Outcome::Complete(stats)
//!     if stats.states == 2 && stats.expanded == 2 && stats.terminals == 1));
//! ```
#![allow(dead_code, clippy::redundant_pub_crate)]
extern crate alloc;

use alloc::vec::Vec;
use core::convert::Infallible;

mod search;

pub use search::check;

/// One slot in a state's outgoing enumeration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Successor<S, A> {
    /// A real labelled edge, including self-loops and repeated labels.
    Step {
        /// Actor/action/outcome identity chosen by the model.
        action: A,
        /// Complete successor state.
        state: S,
    },
    /// This slot is disabled. Enumeration continues at the next index.
    Disabled,
    /// The entire outgoing row is exhausted. Later indices are never queried.
    End,
}

/// A deterministic enumeration of a possibly nondeterministic state model.
///
/// Calls must terminate and depend only on the model, state, and index supplied.
/// `State::eq` must agree with equality of complete modeled states. A behavioral
/// quotient needs its own state type, exact transitions, and invariant transport.
/// No `Clone`, hashing, or serialization is required. States and actions are
/// retained by the consuming explorer or admitted presentation.
///
/// Enumerations start at zero. Every root and every enabled labelled successor
/// must occur before the first end marker. Duplicate roots and edges are allowed;
/// distinct targets under the same label remain distinct. Return an error when
/// a model operation fails, overflows, or encounters an unsupported state.
/// Silently ending or disabling that row would change the model being checked.
///
/// The generated-model theorems quantify over the enumerated rows: the slots
/// before the first end marker. Agreement between those rows and an intended
/// transition relation is the caller's obligation, not a certificate checked
/// by Rust.
pub trait Model {
    /// Complete modeled state, compared by exact equality.
    type State: Eq;
    /// Label retained for this successor occurrence.
    type Action;
    /// Failure to enumerate the declared model.
    type Error;

    /// One initial state, or `None` when the initial enumeration is exhausted.
    ///
    /// # Errors
    /// Returns the model's error when this slot cannot be enumerated.
    fn initial(&self, index: usize) -> Result<Option<Self::State>, Self::Error>;

    /// One outgoing slot, including disabled choices and explicit row exhaustion.
    ///
    /// # Errors
    /// Returns the model's error when this slot cannot be enumerated.
    fn successor(
        &self,
        state: &Self::State,
        index: usize,
    ) -> Result<Successor<Self::State, Self::Action>, Self::Error>;
}

/// The checked state property and the cooperative cancellation probe.
///
/// [`Invariant::holds`] runs once per distinct discovery, including roots and
/// intermediate states. It must depend only on the supplied state and fixed
/// parameters; encode relevant history in the state. [`Invariant::cancelled`]
/// is probed before every charged work unit. Neither call can enable, disable,
/// or reorder a transition: the explorer reads them and never lets them veto
/// a step.
///
/// Implement this trait to keep an invariant beside its model, or pass closures
/// to [`check_with`].
pub trait Invariant<S> {
    /// Caller-defined diagnostic returned when the property fails.
    type Violation;

    /// `Ok(())` when `state` satisfies the property.
    ///
    /// # Errors
    /// Returns the diagnostic for a violating state.
    fn holds(&self, state: &S) -> Result<(), Self::Violation>;

    /// Whether the caller requests a cooperative stop. Defaults to `false`.
    fn cancelled(&self) -> bool {
        false
    }
}

/// The designation of the terminal states that count as completion.
///
/// `accepts` must depend only on the supplied state and fixed parameters.
/// It cannot enable, disable, or reorder a transition. An admitted presentation
/// calls it only for a represented row without an outgoing generator, after
/// admission reached that row's end marker.
///
/// The explorer calls it once for each expanded source whose enumerated row
/// had no step. A refusal ends that run with `Outcome::Stuck` and a trace to
/// the state. A row that never reaches its end marker is never tested: the run
/// exhausts its work and is incomplete.
pub trait Final<S> {
    /// Caller-defined diagnostic returned for a terminal state that is not final.
    type Refusal;

    /// `Ok(())` when the terminal `state` is a designated final state.
    ///
    /// # Errors
    /// Returns the diagnostic for a stuck state.
    fn accepts(&self, state: &S) -> Result<(), Self::Refusal>;
}

/// Accepts every terminal state. Under it, [`Outcome::Stuck`] is uninhabited.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AnyTerminal;

impl<S> Final<S> for AnyTerminal {
    type Refusal = Infallible;

    fn accepts(&self, _: &S) -> Result<(), Infallible> {
        Ok(())
    }
}

/// Refuses every terminal state: every reachable state must have a step.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NoTerminal;

/// The refusal of [`NoTerminal`]: a reachable state has no step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Terminated;

impl<S> Final<S> for NoTerminal {
    type Refusal = Terminated;

    fn accepts(&self, _: &S) -> Result<(), Terminated> {
        Err(Terminated)
    }
}

/// Closure-backed [`Invariant`] used by [`check_with`].
struct Closures<F, C> {
    holds: F,
    cancelled: C,
}

impl<S, V, F, C> Invariant<S> for Closures<F, C>
where
    F: Fn(&S) -> Result<(), V>,
    C: Fn() -> bool,
{
    type Violation = V;

    fn holds(&self, state: &S) -> Result<(), V> {
        (self.holds)(state)
    }

    fn cancelled(&self) -> bool {
        (self.cancelled)()
    }
}

/// [`check`] with the invariant and cancellation probe supplied as closures.
///
/// The closures are adapted into an [`Invariant`] and the search runs
/// unchanged; every contract of [`check`] applies. The adapter is not part of
/// the extracted call graph, so the generated-model theorems cover the search
/// it delegates to, not this wrapper.
pub fn check_with<M: Model, V, F: Final<M::State>>(
    model: &M,
    terminal: &F,
    limits: Limits,
    invariant: impl Fn(&M::State) -> Result<(), V>,
    cancelled: impl Fn() -> bool,
) -> Outcome<M::State, M::Action, V, F::Refusal, M::Error> {
    check(
        model,
        &Closures {
            holds: invariant,
            cancelled,
        },
        terminal,
        limits,
    )
}

// Private extraction root for the kripke assurance lane. It delegates to the
// shipped explorer without restating it; ordinary builds eliminate it as
// unused. Charon selects the search call graph from here.
#[allow(dead_code)]
#[expect(
    clippy::type_complexity,
    reason = "the verdict names each caller-chosen type"
)]
pub(super) fn kripke_check_extraction_root<M: Model, I: Invariant<M::State>, F: Final<M::State>>(
    model: &M,
    invariant: &I,
    terminal: &F,
    limits: Limits,
) -> Outcome<M::State, M::Action, I::Violation, F::Refusal, M::Error> {
    check(model, invariant, terminal, limits)
}

/// Structural limits for one call to [`check`]. All limits are inclusive.
///
/// Work counts initial/successor calls (including end and disabled slots),
/// equality comparisons, invariant and acceptance calls, and each path-node
/// visit during trace counting and extraction. Cancellation is probed before each work unit.
/// This bounds operations under Minerva's control, not time inside a callback,
/// equality implementation, allocator, or destructor. Cancellation is cooperative.
///
/// States and labels may themselves own arbitrary storage. These limits count
/// retained records, not their transitive byte sizes or allocator overhead.
/// Use bounded model values when a byte bound matters. No edge table is retained.
/// Search stores one state record per discovery and one action per non-root;
/// trace extraction temporarily adds at most `trace_links` output records while
/// moving, rather than cloning, the path's values out of search storage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Maximum distinct discovered states, including roots.
    pub states: usize,
    /// Maximum emitted edges, including duplicates and self-loops.
    pub edges: usize,
    /// Maximum charged operations across exploration and trace extraction.
    pub work: usize,
    /// Maximum retained discovery-parent links, across the whole search.
    pub trace_links: usize,
}

/// Counts actually admitted before a result. Refused units are not included.
///
/// `expanded` and `terminals` are certificates of enumeration, not of
/// reachability: a source is expanded only when its row reached its end
/// marker, and a terminal is an expanded source whose row had no step. A
/// budget, cancellation, or error never expands a source. On an incomplete
/// result, `states - expanded` sources remain pending. A terminal is counted
/// before its acceptance call, so a stop at that call still counts it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Statistics {
    /// Distinct retained states, including a discovered violating state.
    pub states: usize,
    /// Emitted edges admitted by the edge limit, even if target retention fails.
    pub edges: usize,
    /// Charged operations, including trace extraction when applicable.
    pub work: usize,
    /// Retained discovery-parent links before trace extraction.
    pub trace_links: usize,
    /// Sources whose complete outgoing row was enumerated to its end marker.
    pub expanded: usize,
    /// Expanded sources whose row contained no step: certified terminals.
    pub terminals: usize,
}

/// Resource whose next unit could not be admitted.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum Resource {
    /// Another distinct state needs storage.
    #[error("state budget exhausted")]
    States,
    /// Another emitted edge needs accounting.
    #[error("edge budget exhausted")]
    Edges,
    /// Another callback, comparison, acceptance, or trace operation needs work.
    #[error("work budget exhausted")]
    Work,
    /// Another discovery-parent link needs storage.
    #[error("retained trace-link budget exhausted")]
    TraceLinks,
}

/// Why exploration or counterexample construction could not finish.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum Stop<E> {
    /// A declared structural limit refused further work.
    #[error("{0}")]
    Budget(Resource),
    /// The caller requested cancellation at a cooperative checkpoint.
    #[error("exploration cancelled")]
    Cancelled,
    /// Search or trace storage could not be reserved.
    #[error("could not allocate exploration storage")]
    Allocation,
    /// The model could not enumerate an initial state or outgoing slot.
    #[error("model enumeration failed: {0}")]
    Model(E),
}

/// One labelled step in a counterexample, following the preceding state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceStep<S, A> {
    /// Label of the actual model edge.
    pub action: A,
    /// Destination state of that edge.
    pub state: S,
}

/// An initial state followed by an ordered path to a violating or stuck state.
///
/// Labels alone need not identify a nondeterministic outcome. Replay checks
/// each label *and target state* against the model bound to this invocation.
/// Serialization and stable model/version identity belong to the consumer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trace<S, A> {
    initial: S,
    steps: Vec<TraceStep<S, A>>,
}

impl<S, A> Trace<S, A> {
    /// Initial state from the model's root enumeration.
    #[must_use]
    pub const fn initial(&self) -> &S {
        &self.initial
    }

    /// Actual labelled edges in forward execution order. Empty for a bad root.
    #[must_use]
    pub fn steps(&self) -> &[TraceStep<S, A>] {
        &self.steps
    }

    /// State that the invariant or the final designation refused.
    #[must_use]
    pub fn last(&self) -> &S {
        self.steps.last().map_or(&self.initial, |step| &step.state)
    }
}

/// Result relative to the exact supplied model, invariant, final designation,
/// and model scope.
///
/// `Complete` requires exhausting every initial slot and every reachable row.
/// An empty initial enumeration completes vacuously with zero states. A budget
/// refusal, cancellation, enumeration failure, or allocation failure never
/// completes verification. A failure while constructing a trace is incomplete
/// even when a violation or a stuck state has already been detected.
#[must_use]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome<S, A, V, R, E> {
    /// Every reachable state satisfied the invariant, and every reachable
    /// state without a step was accepted as final, in the declared model.
    Complete(Statistics),
    /// The invariant failed, with a path from an enumerated initial state.
    Violation {
        /// Caller-defined diagnostic returned by the invariant.
        violation: V,
        /// Path to the failing state, retaining actual nondeterministic targets.
        trace: Trace<S, A>,
        /// Exploration and trace-construction counts.
        statistics: Statistics,
    },
    /// A reachable state had no step, and the final designation refused it.
    Stuck {
        /// Caller-defined diagnostic returned by the designation.
        refusal: R,
        /// Path to the terminal state, retaining actual nondeterministic targets.
        trace: Trace<S, A>,
        /// Exploration and trace-construction counts.
        statistics: Statistics,
    },
    /// No successful verification result was established.
    Incomplete {
        /// Limit, cancellation, allocation failure, or model error.
        reason: Stop<E>,
        /// Counts before stopping; these do not imply coverage of all rows.
        statistics: Statistics,
    },
}

#[cfg(test)]
mod tests;
