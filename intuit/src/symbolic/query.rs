//! Scoped coordinate answers retain their exact immutable accepted artifact.

use super::{
    SymbolicArtifact, SymbolicCutoff, SymbolicError, SymbolicRejection, arithmetic, check,
};
use crate::{Budget, LimitKind, Limits, bound};

/// A completed coordinate answer, including the exact accepted subject.
///
/// False means `NotForced` only. It does not classify intuitionistic negation;
/// query an explicitly stored negation node separately. Credits cover arbitrary
/// representable `usize` values, without constructing the potentially overflowing
/// raw sum of credit and mask weight.
///
/// ```compile_fail
/// use intuit::{Formula, Limits, SymbolicCandidate, SymbolicPhase};
/// fn change_minima(formula: Formula<'_>, weights: &[usize], demands: &[usize],
///     minima: &mut [usize], parents: &[Option<intuit::SymbolicParent>],
///     cutoffs: &[intuit::SymbolicCutoff], limits: Limits) {
///     let evidence = SymbolicCandidate {
///         phase: SymbolicPhase { lo: 0, hi: 1 }, minima, parents, cutoffs,
///     };
///     let artifact = formula.check_symbolic(weights, demands, evidence, limits).unwrap();
///     let answer = artifact.query(0, 0, 0, limits).unwrap();
///     minima[0] = 7;
///     let _ = answer.artifact().minima();
/// }
/// ```
///
/// ```compile_fail
/// use intuit::{Formula, Limits, SymbolicCandidate, SymbolicParent, SymbolicPhase};
/// fn change_parents(formula: Formula<'_>, weights: &[usize], demands: &[usize],
///     minima: &[usize], parents: &mut [Option<SymbolicParent>],
///     cutoffs: &[intuit::SymbolicCutoff], limits: Limits) {
///     let evidence = SymbolicCandidate {
///         phase: SymbolicPhase { lo: 0, hi: 1 }, minima, parents, cutoffs,
///     };
///     let artifact = formula.check_symbolic(weights, demands, evidence, limits).unwrap();
///     let answer = artifact.query(0, 0, 0, limits).unwrap();
///     parents[0] = None;
///     let _ = answer.artifact().parents();
/// }
/// ```
///
/// ```compile_fail
/// use intuit::{Formula, Limits, SymbolicCandidate, SymbolicCutoff, SymbolicPhase};
/// fn change_cutoffs(formula: Formula<'_>, weights: &[usize], demands: &[usize],
///     minima: &[usize], parents: &[Option<intuit::SymbolicParent>],
///     cutoffs: &mut [SymbolicCutoff], limits: Limits) {
///     let evidence = SymbolicCandidate {
///         phase: SymbolicPhase { lo: 0, hi: 1 }, minima, parents, cutoffs,
///     };
///     let artifact = formula.check_symbolic(weights, demands, evidence, limits).unwrap();
///     let answer = artifact.query(0, 0, 0, limits).unwrap();
///     cutoffs[0] = SymbolicCutoff::Infinity;
///     let _ = answer.artifact().cutoffs();
/// }
/// ```
#[derive(Clone, Copy, Debug)]
pub struct SymbolicAnswer<'w, 'd, 'f, 'c> {
    artifact: SymbolicArtifact<'w, 'd, 'f, 'c>,
    node: usize,
    mask: usize,
    credit: usize,
    forced: bool,
    work: usize,
}

impl<'w, 'd, 'f, 'c> SymbolicArtifact<'w, 'd, 'f, 'c> {
    /// Query any stored node at in-range coordinates within the accepted phase.
    ///
    /// An unknown node or mask is rejected before any logical lookup. Potential
    /// phase `(credit + mask_weight) mod modulus` must lie in the retained phase;
    /// a phase miss returns rejection, never a false answer or implicit fallback.
    /// One independent allowance charges every atom in the complete mask-weight
    /// scan and one final row lookup. No construction allowance is reused.
    /// Limits apply to the retained dimensions and input tables; worlds is unused.
    ///
    /// # Errors
    /// Rejects unknown coordinates or a potential phase outside this artifact.
    /// Refuses exceeded limits, exhausted work, or unrepresentable exact arithmetic.
    pub fn query(
        self,
        node: usize,
        mask: usize,
        credit: usize,
        limits: Limits,
    ) -> Result<SymbolicAnswer<'w, 'd, 'f, 'c>, SymbolicError> {
        check::limits(
            self.layout.formula,
            self.layout.weights,
            self.layout.demands,
            self.evidence,
            limits,
        )?;
        bound(self.layout.cells, limits.cells, LimitKind::Cells)?;
        if node >= self.layout.formula.nodes().len() {
            return Err(SymbolicError::Rejected(SymbolicRejection::Node { node }));
        }
        if mask >= self.layout.masks {
            return Err(SymbolicError::Rejected(SymbolicRejection::Mask { mask }));
        }
        let (weight, budget) = arithmetic::weight(
            self.layout.weights,
            mask,
            Budget {
                remaining: limits.work,
            },
        )?;
        let phase = arithmetic::residue_add(
            credit % self.layout.modulus,
            weight % self.layout.modulus,
            self.layout.modulus,
        );
        if phase < self.layout.phase.lo || phase >= self.layout.phase.hi {
            return Err(SymbolicError::Rejected(SymbolicRejection::QueryPhase {
                phase,
                lo: self.layout.phase.lo,
                hi: self.layout.phase.hi,
            }));
        }
        let remaining = budget.spend()?;
        let normalized = credit / self.layout.modulus;
        let residue = normalized % self.layout.delta;
        let cutoff = self.evidence.cutoffs[check::index(self.layout, node, mask, residue)?];
        let forced = arithmetic::less(SymbolicCutoff::Finite(normalized), cutoff);
        Ok(SymbolicAnswer {
            artifact: self,
            node,
            mask,
            credit,
            forced,
            work: limits.work - remaining.remaining,
        })
    }
}

impl<'w, 'd, 'f, 'c> SymbolicAnswer<'w, 'd, 'f, 'c> {
    /// The exact accepted program, policy, phase, and evidence for this answer.
    #[must_use]
    pub const fn artifact(self) -> SymbolicArtifact<'w, 'd, 'f, 'c> {
        self.artifact
    }

    /// Selected stored node, which need not be the final root.
    #[must_use]
    pub const fn node(self) -> usize {
        self.node
    }

    /// Selected positional atom mask.
    #[must_use]
    pub const fn mask(self) -> usize {
        self.mask
    }

    /// Selected original natural credit within the platform word envelope.
    #[must_use]
    pub const fn credit(self) -> usize {
        self.credit
    }

    /// Whether the selected coordinate forces the stored node.
    ///
    /// False establishes `NotForced` only, without a negation classification.
    #[must_use]
    pub const fn is_forced(self) -> bool {
        self.forced
    }

    /// Charged atom-scan and lookup work for this query alone.
    #[must_use]
    pub const fn work(self) -> usize {
        self.work
    }
}
