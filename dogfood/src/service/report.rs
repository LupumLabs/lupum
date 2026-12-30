use super::{Mark, STEP_LIMIT, Ticket};
use core::fmt;

/// What a driver saw of a body that kept its promises.
#[must_use]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Survey {
    pub(super) runs: u64,
    pub(super) steps: u32,
    pub(super) faults: u64,
}

impl Survey {
    /// The runs of the body, those included that a sweep repeats to find its way.
    pub const fn runs(&self) -> u64 {
        self.runs
    }

    /// The steps of the longest run.
    pub const fn steps(&self) -> u32 {
        self.steps
    }

    /// The faults taken, over all runs. A pick is not a fault.
    pub const fn faults(&self) -> u64 {
        self.faults
    }
}

/// Why a driver cannot vouch for a body.
///
/// `Debug` and `Display` show the ticket and never `error`, which may hold a secret.
#[must_use]
#[non_exhaustive]
pub enum Failure<E> {
    /// A promise is broken, and was again on the same path.
    Broke {
        /// The path that breaks it.
        ticket: Ticket,
        /// What the body said on that path.
        error: E,
    },
    /// A promise was broken, but the same path did not break it again: the body
    /// depends on more than its answers.
    Flaky {
        /// The path that broke it once.
        ticket: Ticket,
        /// What the body said on that path.
        error: E,
    },
    /// The first mark that did not land on a step with the same `ways`, or the last
    /// one, where the steps up to it are not those of the ticket.
    Drift(Mark),
    /// The body did not hand back the service it was lent. See [`Service::lend`](super::Service::lend).
    Astray,
    /// No run left way 0, or none took a fault although there were some to take.
    Vacuous,
    /// Out of runs before the sweep was complete.
    Unfinished,
    /// A run took more than [`STEP_LIMIT`] steps, and broke no promise.
    Overrun,
}

/// As `Display`, so that `unwrap` tells the ticket.
impl<E> fmt::Debug for Failure<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl<E> fmt::Display for Failure<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Broke { ticket, .. } => write!(f, "broke on {ticket}"),
            Self::Flaky { ticket, .. } => write!(f, "broke on {ticket}, but not again"),
            Self::Drift(mark) => write!(f, "mark {mark} did not land on its own step"),
            Self::Astray => f.write_str("the body did not hand back its service"),
            Self::Vacuous => f.write_str("no run took a fault"),
            Self::Unfinished => f.write_str("out of runs before the sweep was complete"),
            Self::Overrun => write!(f, "a run took more than {STEP_LIMIT} steps"),
        }
    }
}

impl<E> core::error::Error for Failure<E> {}
