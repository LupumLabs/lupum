use core::mem;

use super::{PetriNet, Vec, firing};

/// Structural or representability refusal before a local provider is called.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum PetriSelectionError {
    /// No transition has this table-local index.
    #[error("Petri action index is outside the net")]
    Action,
    /// At least one pre-arc requires unavailable tokens.
    #[error("Petri transition is disabled")]
    Disabled,
    /// No successful firings remain in this invocation.
    #[error("Petri firing budget exhausted")]
    Budget,
    /// Mathematical firing would exceed the token representation.
    #[error("Petri token overflow at place {place}")]
    Overflow {
        /// Index in the net's place order.
        place: usize,
    },
}

/// Owned marking and local state under one immutable net and firing budget.
#[derive(Debug)]
pub struct PetriExecution<'a, X> {
    pub(super) net: PetriNet<'a>,
    pub(super) state: ExecutionState<X>,
}

#[derive(Debug)]
pub(super) struct ExecutionState<X> {
    pub(super) marking: Vec<u64>,
    pub(super) candidate: Vec<u64>,
    pub(super) local: X,
    pub(super) remaining: u64,
}

impl<X> ExecutionState<X> {
    pub(super) const fn commit_firing(&mut self, next: X) -> X {
        let previous = mem::replace(&mut self.local, next);
        mem::swap(&mut self.marking, &mut self.candidate);
        self.remaining -= 1;
        previous
    }
}

#[allow(
    clippy::question_mark,
    reason = "Explicit refusals keep the pinned Aeneas borrow translation well typed."
)]
impl<X> PetriExecution<'_, X> {
    /// Current token counts in place order.
    #[must_use]
    pub fn marking(&self) -> &[u64] {
        &self.state.marking
    }

    /// Complete provider-owned state at the last committed firing.
    #[must_use]
    pub const fn local(&self) -> &X {
        &self.state.local
    }

    /// Remaining successful firings; cancelled and failed attempts do not count.
    #[must_use]
    pub const fn remaining(&self) -> u64 {
        self.state.remaining
    }

    /// Tests token availability independently of budget and output overflow.
    ///
    /// # Errors
    /// Returns [`PetriSelectionError::Action`] for an invalid table index.
    pub fn enabled(&self, action: usize) -> Result<bool, PetriSelectionError> {
        let transition = match self.net.transition(action) {
            Ok(transition) => transition,
            Err(error) => return Err(error),
        };
        Ok(firing::enabled(&self.state.marking, transition.pre))
    }

    /// Literal P/T deadlock, independent of the invocation's remaining budget.
    #[must_use]
    pub fn is_terminal(&self) -> bool {
        !self
            .net
            .transitions
            .iter()
            .any(|transition| firing::enabled(&self.state.marking, transition.pre))
    }

    /// Prepares one firing and borrows the execution until commit or cancellation.
    ///
    /// # Errors
    /// Checks the action index, token availability, budget, then checked output
    /// arithmetic, in that order. No refusal changes committed state or budget.
    pub fn prepare(&mut self, action: usize) -> Result<PetriFiring<'_, X>, PetriSelectionError> {
        let transition = match self.net.transition(action) {
            Ok(transition) => transition,
            Err(error) => return Err(error),
        };
        if let Err(error) = firing::prepare(
            &self.state.marking,
            transition.pre,
            transition.post,
            self.state.remaining,
            &mut self.state.candidate,
        ) {
            return Err(error);
        }
        Ok(PetriFiring {
            state: &mut self.state,
            action,
        })
    }
}

/// A prepared firing bound by exclusive borrow to one current execution.
///
/// Dropping this handle cancels without consuming budget. It cannot be cloned
/// or applied after another state change. Provider effects outside the owned
/// state, including interior mutation through shared references, are not rolled back.
///
/// ```compile_fail,E0499
/// use minerva::metis::{PetriLimits, PetriNet, PetriTransition};
/// let transitions = [PetriTransition { pre: &[], post: &[] }];
/// let net = PetriNet::check(&[], &transitions, PetriLimits { places: 0, transitions: 1 }).unwrap();
/// let mut execution = net.start((), 2).unwrap();
/// let first = execution.prepare(0).unwrap();
/// let second = execution.prepare(0).unwrap();
/// first.apply(|_, _, _| Ok::<_, ()>(())).unwrap();
/// second.apply(|_, _, _| Ok::<_, ()>(())).unwrap();
/// ```
#[derive(Debug)]
pub struct PetriFiring<'e, X> {
    state: &'e mut ExecutionState<X>,
    action: usize,
}

#[allow(
    clippy::question_mark,
    reason = "Keep the prepare/apply refusal boundary explicit."
)]
impl<X> PetriFiring<'_, X> {
    /// Invokes the provider on the pre-firing marking, local state, and action.
    ///
    /// Success commits both state components and consumes one budget unit.
    /// The retired local value is returned so its destructor runs outside commit.
    /// Providers must return a fresh valid state without mutating borrowed inputs
    /// through interior mutability. No purity or physical equivalence is implied.
    ///
    /// # Errors
    /// Returns the provider's error without changing committed state or budget.
    pub fn apply<E>(self, update: impl FnOnce(&[u64], &X, usize) -> Result<X, E>) -> Result<X, E> {
        let next = match update(&self.state.marking, &self.state.local, self.action) {
            Ok(next) => next,
            Err(error) => return Err(error),
        };
        Ok(self.state.commit_firing(next))
    }
}

impl<X: Copy> PetriFiring<'_, X> {
    /// Commits token movement without replacing the local content.
    pub(super) const fn preserve(self) -> X {
        self.state.commit_firing(self.state.local)
    }
}
