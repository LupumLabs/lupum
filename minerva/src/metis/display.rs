//! Permitted observations of a single key. The protected relation is
//! public. Neither compilation nor admission inspects the actual receiver.
//! See `Minerva.Verification.PermittedObservationMonitor`.

extern crate alloc;

use alloc::vec::Vec;

use super::{Dot, DotSet, Dotted};

/// Failure to compile a finite display policy.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum DisplayPolicyError {
    /// The domain exceeds the representation's dot limit.
    #[error("display domain exceeds the dot limit")]
    TooManyDots,
    /// The ternary table exceeds the caller's row budget.
    #[error("display requires {required} cuts, budget is {budget}")]
    CutBudget {
        /// Number of cumulative frames.
        required: usize,
        /// Supplied row limit.
        budget: usize,
    },
    /// At least one protected context mentions a dot outside the domain.
    #[error("protected frame outside the display domain")]
    OutsideDomain,
    /// Compilation could not reserve its table or scratch.
    #[error("display policy allocation failed")]
    Allocation,
}

/// A refusal leaves the monitor at its previous cut.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum DisplayRefusal {
    /// The proposal's context mentions a dot outside the domain.
    #[error("proposal outside the display domain")]
    OutsideDomain,
    /// After this delivery a protected pair would give different replies.
    #[error("display would distinguish protected inputs")]
    Distinguishes,
}

// Two nested sets encode unseen < live < removed. Union is the one-key
// causal merge, intersection the meet used during compilation.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Cut {
    seen: u16,
    removed: u16,
}

impl Cut {
    fn encode(dots: &[Dot], frame: &Dotted<DotSet>) -> Option<Self> {
        let mut cut = Self::default();
        for dot in frame.context().dots() {
            let bit = 1 << dots.binary_search(&dot).ok()?;
            cut.seen |= bit;
            if !frame.store().contains(dot) {
                cut.removed |= bit;
            }
        }
        Some(cut)
    }

    const fn join(self, other: Self) -> Self {
        Self {
            seen: self.seen | other.seen,
            removed: self.removed | other.removed,
        }
    }

    const fn present(self) -> bool {
        self.seen != self.removed
    }

    fn index(self, width: usize) -> usize {
        (0..width).rev().fold(0, |index, slot| {
            let digit = ((self.seen >> slot) & 1) + ((self.removed >> slot) & 1);
            index * 3 + usize::from(digit)
        })
    }

    fn decode(mut index: usize) -> Self {
        let mut cut = Self::default();
        let mut slot = 0;
        while index != 0 {
            match index % 3 {
                1 => cut.seen |= 1 << slot,
                2 => {
                    cut.seen |= 1 << slot;
                    cut.removed |= 1 << slot;
                }
                _ => {}
            }
            index /= 3;
            slot += 1;
        }
        cut
    }
}

#[derive(Clone, Copy, Default)]
struct Row {
    harmless: bool,
    representative: Cut,
}

/// A shared table for one presence bit after each accepted delivery.
///
/// Each protected pair specifies two possible initial receivers whose
/// reply streams must coincide. Include every pair to protect. The
/// policy assumes no initial read and permits arbitrary in-domain proposals.
/// It controls only this bit, with no claim about timing or other outputs.
///
/// Compilation takes `O(3^n * (n + pairs))` table work after encoding the
/// inputs, with `n` dots. Storage is `O(3^n + pairs)` during compilation
/// and `O(3^n)` afterward. Independent monitors can share the same policy.
pub struct DisplayPolicy {
    dots: Vec<Dot>,
    rows: Vec<Row>,
    states: usize,
}

impl DisplayPolicy {
    /// Each of the two membership masks is a 16-bit word.
    pub const MAX_DOTS: usize = u16::BITS as usize;

    /// Compile for exactly the supplied domain, including context-only dots.
    /// The budget counts all `3^n` cuts, including denied intermediates.
    ///
    /// # Errors
    ///
    /// Returns [`DisplayPolicyError`] for an oversized domain, exhausted
    /// budget, out-of-domain pair or failed reservation.
    pub fn compile(
        domain: &DotSet,
        protected: &[(&Dotted<DotSet>, &Dotted<DotSet>)],
        budget: usize,
    ) -> Result<Self, DisplayPolicyError> {
        let mut dots = Vec::new();
        dots.try_reserve_exact(Self::MAX_DOTS)
            .map_err(|_| DisplayPolicyError::Allocation)?;
        let mut count = 1usize;
        for dot in domain.dots() {
            if dots.len() == Self::MAX_DOTS {
                return Err(DisplayPolicyError::TooManyDots);
            }
            dots.push(dot);
            count = count
                .checked_mul(3)
                .ok_or(DisplayPolicyError::TooManyDots)?;
        }
        if count > budget {
            return Err(DisplayPolicyError::CutBudget {
                required: count,
                budget,
            });
        }
        let encode = |s| Cut::encode(&dots, s).ok_or(DisplayPolicyError::OutsideDomain);
        let mut pairs = Vec::new();
        pairs
            .try_reserve_exact(protected.len())
            .map_err(|_| DisplayPolicyError::Allocation)?;
        for &(a, b) in protected {
            pairs.push((encode(a)?, encode(b)?));
        }
        let mut rows = Vec::new();
        rows.try_reserve_exact(count)
            .map_err(|_| DisplayPolicyError::Allocation)?;
        rows.resize(count, Row::default());
        let top = Cut::decode(count - 1);
        let mut states = 0;
        for index in (0..count).rev() {
            let cut = Cut::decode(index);
            let harmless = pairs
                .iter()
                .all(|&(a, b)| a.join(cut).present() == b.join(cut).present());
            let representative = Self::representative(&rows, index, cut, harmless, top, dots.len());
            rows[index] = Row {
                harmless,
                representative,
            };
            if harmless && cut == representative {
                states += 1;
            }
        }
        // The initial state is reachable even if observing it would leak.
        states += usize::from(!rows[0].harmless);
        Ok(Self { dots, rows, states })
    }

    // A one-dot raise is invisible at every future cut exactly when it
    // preserves this decision and is invisible above every strict child.
    // A larger ternary index has already been compiled, even for a denial.
    fn representative(
        rows: &[Row],
        index: usize,
        cut: Cut,
        harmless: bool,
        top: Cut,
        width: usize,
    ) -> Cut {
        let mut bound = top;
        let mut stride = 1;
        for slot in 0..width {
            let bit = 1 << slot;
            let unseen = cut.seen & bit == 0;
            if unseen {
                let offer = rows[index + stride];
                bound.seen &= offer.representative.seen;
                bound.removed &= offer.representative.removed;
                if offer.harmless != harmless {
                    bound.seen &= !bit;
                    bound.removed &= !bit;
                }
            }
            if cut.removed & bit == 0 {
                let remove = rows[index + stride * (1 + usize::from(unseen))];
                bound.seen &= remove.representative.seen;
                bound.removed &= remove.representative.removed;
                if remove.harmless != harmless {
                    bound.removed &= !bit;
                }
            }
            stride *= 3;
        }
        bound
    }

    /// Exact number of reachable decision states for this policy.
    /// The shared compilation table also includes unreachable cuts.
    #[must_use]
    pub const fn state_count(&self) -> usize {
        self.states
    }

    /// Begin tracking a fresh copy before its first delivery.
    #[must_use]
    pub fn monitor(&self) -> DisplayMonitor<'_> {
        DisplayMonitor {
            policy: self,
            cut: self.rows[0].representative,
        }
    }
}

/// Admission state for the full lifetime of one copy.
///
/// Every mutation must be an admitted delivery, including frames that
/// produce no immediate display. A bypass or a reset on reconnect
/// invalidates the history used to decide later proposals.
pub struct DisplayMonitor<'a> {
    policy: &'a DisplayPolicy,
    cut: Cut,
}

impl DisplayMonitor<'_> {
    /// Admit and record one delivery without inspecting its receiver.
    /// Serialize decisions with delivery. Apply each admitted proposal
    /// before exposing its presence bit. Abandon this copy if delivery
    /// cannot be completed. A denied proposal must never be delivered.
    ///
    /// # Errors
    ///
    /// Returns [`DisplayRefusal`] without advancing on a foreign context
    /// or a proposal that would distinguish protected inputs.
    pub fn admit(&mut self, proposal: &Dotted<DotSet>) -> Result<(), DisplayRefusal> {
        let message =
            Cut::encode(&self.policy.dots, proposal).ok_or(DisplayRefusal::OutsideDomain)?;
        let next = self.cut.join(message).index(self.policy.dots.len());
        let row = self.policy.rows[next];
        if !row.harmless {
            return Err(DisplayRefusal::Distinguishes);
        }
        self.cut = row.representative;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn representatives_are_greatest_in_their_class_for_every_two_dot_decision_table() {
        for pattern in 0..512 {
            let mut rows = [Row::default(); 9];
            let accepts = |i: usize| pattern & (1 << i) != 0;
            let signature = |cut: Cut| {
                core::array::from_fn::<_, 9, _>(|i| accepts(cut.join(Cut::decode(i)).index(2)))
            };
            for i in (0..9).rev() {
                let cut = Cut::decode(i);
                let expected = (0..9)
                    .map(Cut::decode)
                    .filter(|&other| signature(cut) == signature(other))
                    .fold(Cut::default(), Cut::join);
                let harmless = accepts(i);
                let representative =
                    DisplayPolicy::representative(&rows, i, cut, harmless, Cut::decode(8), 2);
                assert_eq!(representative.index(2), expected.index(2));
                assert_eq!(signature(cut), signature(representative));
                rows[i] = Row {
                    harmless,
                    representative,
                };
            }
        }
    }
}
