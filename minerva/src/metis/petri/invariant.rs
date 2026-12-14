//! Checked P-semiflows over dense nets.

use super::PetriNet;

/// Nonnegative place weights that each transition of one net conserves.
///
/// Every transition satisfies `weights · pre = weights · post` in exact integer
/// arithmetic, so a firing keeps the weighted marking sum. For each marking
/// reachable from the initial marking, [`weight`](Self::weight) returns
/// `Some(self.conserved())`: all terms are nonnegative, so no partial sum exceeds
/// the conserved value. The Lean theorem `Minerva.Petri.Semiflow.runs_invariant`
/// states this law for the mathematical net model; it is not a proof of this code.
///
/// ```
/// use minerva::metis::{PetriInvariant, PetriLimits, PetriNet, PetriTransition};
/// # fn main() -> Result<(), Box<dyn std::error::Error>> {
/// // One transition turns one token of the first place into two of the second.
/// let transitions = [PetriTransition { pre: &[1, 0], post: &[0, 2] }];
/// let limits = PetriLimits { places: 2, transitions: 1 };
/// let net = PetriNet::check(&[3, 0], &transitions, limits)?;
/// let invariant = PetriInvariant::check(net, &[2, 1])?;
/// assert_eq!(invariant.conserved(), 6);
/// assert_eq!(invariant.weight(&[0, 6]), Some(6));
/// assert!(PetriInvariant::check(net, &[1, 1]).is_err());
/// # Ok(())
/// # }
/// ```
#[derive(Clone, Copy, Debug)]
pub struct PetriInvariant<'a> {
    net: PetriNet<'a>,
    weights: &'a [u64],
    conserved: u128,
}

/// Refusal to certify a weight vector.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum PetriInvariantError {
    /// The weight vector must match the marking width.
    #[error("Petri invariant weights do not match the place count")]
    Width,
    /// The transition changes the weighted marking sum.
    #[error("Petri transition {action} changes the weighted marking sum")]
    Unbalanced {
        /// Index in the net's transition table.
        action: usize,
    },
    /// A weighted arc row of the transition sums past `u128::MAX`.
    #[error("a weighted arc row of Petri transition {action} exceeds u128")]
    Overflow {
        /// Index in the net's transition table.
        action: usize,
    },
    /// The weighted initial marking sums past `u128::MAX`.
    #[error("the weighted initial Petri marking exceeds u128")]
    InitialOverflow,
}

impl<'a> PetriInvariant<'a> {
    /// Checks `weights · pre = weights · post` for each transition of `net`.
    ///
    /// Arithmetic is checked `u128`. The check does not allocate.
    ///
    /// # Errors
    /// Returns [`PetriInvariantError::Width`] for a weight vector of the wrong
    /// width. Otherwise returns the first refused transition in table order, then
    /// [`PetriInvariantError::InitialOverflow`]. An overflow refusal means that a
    /// sum does not fit `u128`; it does not show that a firing changes the sum.
    pub fn check(net: PetriNet<'a>, weights: &'a [u64]) -> Result<Self, PetriInvariantError> {
        if weights.len() != net.initial.len() {
            return Err(PetriInvariantError::Width);
        }
        for (action, transition) in net.transitions.iter().enumerate() {
            let overflow = PetriInvariantError::Overflow { action };
            let consumed = weigh(weights, transition.pre).ok_or(overflow)?;
            let produced = weigh(weights, transition.post).ok_or(overflow)?;
            if consumed != produced {
                return Err(PetriInvariantError::Unbalanced { action });
            }
        }
        let conserved = weigh(weights, net.initial).ok_or(PetriInvariantError::InitialOverflow)?;
        Ok(Self {
            net,
            weights,
            conserved,
        })
    }

    /// Returns the weighted sum of the initial marking. Each reachable marking has it.
    #[must_use]
    pub const fn conserved(&self) -> u128 {
        self.conserved
    }

    /// Returns the certified weights in place order.
    #[must_use]
    pub const fn weights(&self) -> &'a [u64] {
        self.weights
    }

    /// Returns the net that conserves the weights.
    #[must_use]
    pub const fn net(&self) -> PetriNet<'a> {
        self.net
    }

    /// Returns the weighted sum of `marking`.
    ///
    /// Returns `None` if the marking width differs from the weights, or if the
    /// sum exceeds `u128::MAX`. A reachable marking never gives `None`.
    #[must_use]
    pub fn weight(&self, marking: &[u64]) -> Option<u128> {
        if marking.len() != self.weights.len() {
            return None;
        }
        weigh(self.weights, marking)
    }
}

// Callers supply rows of the weights' width. A `u64` product fits `u128`; only the sum can overflow.
fn weigh(weights: &[u64], row: &[u64]) -> Option<u128> {
    weights
        .iter()
        .zip(row)
        .try_fold(0_u128, |sum, (&weight, &tokens)| {
            sum.checked_add(u128::from(weight) * u128::from(tokens))
        })
}

#[cfg(test)]
mod tests;
