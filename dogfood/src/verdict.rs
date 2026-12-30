#[cfg(feature = "alloc")]
use crate::service::{Failure, Survey};

/// What a check says of a promise.
///
/// Exhaustive on purpose. Neither a `bool` nor a plain `Result` converts into it:
/// an error on the way to the promise is no broken promise.
#[must_use]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The promise is kept.
    Held,
    /// The promise is broken.
    Broke,
    /// The check cannot tell, which is neither a pass nor a catch.
    Undecided,
}

impl Verdict {
    /// `Held`, or else `Broke`.
    pub const fn held_if(held: bool) -> Self {
        if held { Self::Held } else { Self::Broke }
    }
}

/// Only [`Failure::Broke`] is `Broke`. A driver that failed otherwise cannot tell.
#[cfg(feature = "alloc")]
impl<E> From<Result<Survey, Failure<E>>> for Verdict {
    fn from(result: Result<Survey, Failure<E>>) -> Self {
        match result {
            Ok(_) => Self::Held,
            Err(Failure::Broke { .. }) => Self::Broke,
            Err(_) => Self::Undecided,
        }
    }
}
