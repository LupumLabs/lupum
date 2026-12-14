//! Four-outcome verification vocabulary separating proof, refutation,
//! inconclusiveness, and resource/input refusal.

use crate::budget::WorkUsage;

/// Exact verification outcome for a mathematical or physical claim.
///
/// The four variants enforce an explicit soundness boundary:
/// - [`Verdict::Certified`] establishes the claim.
/// - [`Verdict::Refuted`] carries a witness disproving the claim.
/// - [`Verdict::Inconclusive`] records valid evidence that leaves the claim
///   unsettled (for example a wide enclosure interval).
/// - [`Verdict::Refused`] reports invalid input, identity mismatch, or
///   arithmetic/work budget exhaustion; it proves nothing about the claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict<C, W, I, R> {
    /// Claim established by exact replay.
    Certified(C),
    /// Claim disproved by an exact counterexample or lower-failure witness.
    Refuted(W),
    /// Evidence is valid, but does not settle the decision threshold.
    Inconclusive(I),
    /// Input, schema, or resource check failed; no mathematical conclusion.
    Refused(R),
}

impl<C, W, I, R> Verdict<C, W, I, R> {
    /// Returns `true` iff the mathematical claim was settled (`Certified` or `Refuted`).
    pub const fn is_settled(&self) -> bool {
        matches!(self, Self::Certified(_) | Self::Refuted(_))
    }

    /// Borrows the certified payload if accepted.
    pub const fn certified(&self) -> Option<&C> {
        match self {
            Self::Certified(c) => Some(c),
            _ => None,
        }
    }

    /// Borrows the refutation witness if disproved.
    pub const fn refuted(&self) -> Option<&W> {
        match self {
            Self::Refuted(w) => Some(w),
            _ => None,
        }
    }

    /// Borrows the inconclusive payload if valid but unsettled.
    pub const fn inconclusive(&self) -> Option<&I> {
        match self {
            Self::Inconclusive(i) => Some(i),
            _ => None,
        }
    }

    /// Borrows the refusal cause if rejected prior to a mathematical decision.
    pub const fn refused(&self) -> Option<&R> {
        match self {
            Self::Refused(r) => Some(r),
            _ => None,
        }
    }

    /// Maps the certified payload while preserving all other outcomes.
    pub fn map_certified<C2>(self, f: impl FnOnce(C) -> C2) -> Verdict<C2, W, I, R> {
        match self {
            Self::Certified(c) => Verdict::Certified(f(c)),
            Self::Refuted(w) => Verdict::Refuted(w),
            Self::Inconclusive(i) => Verdict::Inconclusive(i),
            Self::Refused(r) => Verdict::Refused(r),
        }
    }

    /// Maps the refusal payload while preserving all mathematical outcomes.
    pub fn map_refused<R2>(self, f: impl FnOnce(R) -> R2) -> Verdict<C, W, I, R2> {
        match self {
            Self::Certified(c) => Verdict::Certified(c),
            Self::Refuted(w) => Verdict::Refuted(w),
            Self::Inconclusive(i) => Verdict::Inconclusive(i),
            Self::Refused(r) => Verdict::Refused(f(r)),
        }
    }
}

/// A verification [`Verdict`] paired with the exact [`WorkUsage`] billed to reach it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Checked<C, W, I, R> {
    /// Verification outcome.
    pub verdict: Verdict<C, W, I, R>,
    /// Logical work charged during verification, including partial work on refusal.
    pub usage: WorkUsage,
}

impl<C, W, I, R> Checked<C, W, I, R> {
    /// Wraps a verdict and its exact charged usage.
    pub const fn new(verdict: Verdict<C, W, I, R>, usage: WorkUsage) -> Self {
        Self { verdict, usage }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn settled_distinguishes_mathematical_outcomes_from_refusal() {
        let cert: Verdict<u32, u32, u32, u32> = Verdict::Certified(1);
        let refut: Verdict<u32, u32, u32, u32> = Verdict::Refuted(2);
        let inconcl: Verdict<u32, u32, u32, u32> = Verdict::Inconclusive(3);
        let refused: Verdict<u32, u32, u32, u32> = Verdict::Refused(4);

        assert!(cert.is_settled());
        assert!(refut.is_settled());
        assert!(!inconcl.is_settled());
        assert!(!refused.is_settled());
        assert_eq!(cert.certified(), Some(&1));
        assert_eq!(refut.refuted(), Some(&2));
        assert_eq!(inconcl.inconclusive(), Some(&3));
        assert_eq!(refused.refused(), Some(&4));
    }
}
