extern crate alloc;

use alloc::vec::Vec;

use thiserror::Error;

use super::CausalHistory;
use crate::metis::{ClosedCut, Dot, Event};

/// Why a traversal step is refused.
///
/// Every refusal names its causal coordinates and changes nothing: a
/// refused step leaves the walk exactly where it was.
#[non_exhaustive]
#[derive(Error, Clone, Copy, Debug, PartialEq, Eq)]
pub enum WalkError {
    /// The named occurrence is not retained by the interval.
    #[error("walk step {dot} is not retained by the interval")]
    UnretainedOccurrence {
        /// The identity the interval does not retain.
        dot: Dot,
    },
    /// The named occurrence is already delivered by this walk.
    #[error("walk step {dot} is already delivered")]
    AlreadyDelivered {
        /// The identity this walk already delivered.
        dot: Dot,
    },
    /// A strict predecessor of the named occurrence is undelivered, so the
    /// step would leave the delivered set unclosed.
    #[error("walk step {event} waits for undelivered predecessor {missing}")]
    UndeliveredPredecessor {
        /// The refused step.
        event: Dot,
        /// The least undelivered strict predecessor.
        missing: Dot,
    },
}

/// One traversal of a [`CausalHistory`]: a mutable cursor over the
/// interval's cut lattice, starting at the base.
///
/// Each [`deliver`](Self::deliver) adjoins one frontier event, so every
/// reachable position is a causally closed down-set by construction and
/// [`cut`](Self::cut) mints its [`ClosedCut`] witness. The walk is how a
/// schedule explorer drives the interval one chosen step at a time;
/// [`CausalHistory::schedules`] enumerates whole families instead.
///
/// The walk borrows the interval and owns only its position. Several walks
/// over one interval are independent.
#[derive(Clone, Debug)]
pub struct HistoryWalk<'h, 'a, T> {
    /// The validated interval this walk traverses.
    history: &'h CausalHistory<'a, T>,
    /// Delivered flags, by retained position.
    delivered: Vec<bool>,
    /// Count of delivered occurrences, kept beside the flags.
    delivered_len: usize,
}

impl<'h, 'a, T> HistoryWalk<'h, 'a, T> {
    /// A fresh walk at the base: nothing delivered.
    pub(super) fn new(history: &'h CausalHistory<'a, T>) -> Self {
        Self {
            history,
            delivered: alloc::vec![false; history.len()],
            delivered_len: 0,
        }
    }

    /// The frontier at this position: the retained occurrences whose
    /// strict predecessors are all delivered, ascending.
    ///
    /// Empty exactly when the walk [`is_complete`](Self::is_complete),
    /// because a validated interval is acyclic by theorem: a residue always
    /// has a frontier. `O(n^2)` in retained occurrences.
    pub fn frontier(&self) -> impl Iterator<Item = Dot> + '_ {
        self.history
            .frontier_indices(&self.delivered)
            .into_iter()
            .map(|event| self.history.dot_at(event))
    }

    /// Delivers one frontier occurrence, returning its event.
    ///
    /// # Errors
    ///
    /// [`WalkError`], naming the refused coordinate; a refused step changes
    /// nothing.
    pub fn deliver(&mut self, dot: Dot) -> Result<&'a Event<T>, WalkError> {
        let Some(position) = self.history.position(dot) else {
            return Err(WalkError::UnretainedOccurrence { dot });
        };
        if self.delivered[position] {
            return Err(WalkError::AlreadyDelivered { dot });
        }
        if let Some(&missing) = self
            .history
            .predecessors_of(position)
            .iter()
            .find(|&&predecessor| !self.delivered[predecessor])
        {
            return Err(WalkError::UndeliveredPredecessor {
                event: dot,
                missing: self.history.dot_at(missing),
            });
        }
        self.delivered[position] = true;
        self.delivered_len += 1;
        Ok(self.history.event_at(position))
    }

    /// The witnessed coordinate of this position.
    ///
    /// Closed by the construction theorem (ruling R-98): the delivered set
    /// is a down-set of the interval adjoined to a witnessed base, so every
    /// cause of a covered event is at or below the base or already
    /// delivered. This is the door that makes non-genesis bases reachable:
    /// walk `H[b, c]` once, take its cut, and build `H[c, t]` above it
    /// without replaying `H[b, c]`.
    #[must_use]
    pub fn cut(&self) -> ClosedCut {
        ClosedCut::from_witnessed(self.history.cut_vector(&self.delivered))
    }

    /// The delivered occurrences, ascending.
    pub fn delivered(&self) -> impl Iterator<Item = Dot> + '_ {
        self.walked(true)
    }

    /// The undelivered occurrences, ascending: the suffix interval's
    /// evidence, valid above [`cut`](Self::cut) by the decomposition law.
    pub fn undelivered(&self) -> impl Iterator<Item = Dot> + '_ {
        self.walked(false)
    }

    /// The number of delivered occurrences.
    #[must_use]
    pub const fn delivered_len(&self) -> usize {
        self.delivered_len
    }

    /// The number of undelivered occurrences.
    #[must_use]
    pub const fn remaining(&self) -> usize {
        self.history.len() - self.delivered_len
    }

    /// Whether every retained occurrence is delivered, so
    /// [`cut`](Self::cut) equals the interval's tip.
    #[must_use]
    pub const fn is_complete(&self) -> bool {
        self.delivered_len == self.history.len()
    }

    /// The occurrences whose delivered flag equals `present`, ascending.
    fn walked(&self, present: bool) -> impl Iterator<Item = Dot> + '_ {
        self.delivered
            .iter()
            .enumerate()
            .filter(move |&(_, &delivered)| delivered == present)
            .map(|(position, _)| self.history.dot_at(position))
    }
}
