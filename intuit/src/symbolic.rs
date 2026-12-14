//! Single-phase finite arithmetic certificates over the existing formula DAG.
//!
//! An accepted artifact binds immutable policy and evidence slices. It checks
//! equations over masks and normalized residues, without searching actual
//! execution states. Applying its coordinate answer to an external execution
//! still requires the weighted-menu and coordinate correspondence.

mod arithmetic;
mod check;
mod error;
mod neutral;
mod query;
mod rows;

#[cfg(test)]
mod tests;

pub use error::{SymbolicError, SymbolicRejection, SymbolicTable};
pub use query::SymbolicAnswer;

use crate::{Budget, Formula, Limits};

/// First nonforcing normalized credit, with a separate infinity tag.
///
/// `Finite(usize::MAX)` remains finite. Infinity is never an overflow result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymbolicCutoff {
    /// This residue first fails at the supplied normalized credit.
    Finite(usize),
    /// Every normalized credit in this residue is forced.
    Infinity,
}

/// One attaining edge for a nonzero neutral residue minimum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SymbolicParent {
    /// Earlier minimum's residue, not necessarily an earlier table position.
    pub previous: usize,
    /// Position in the original, strictly increasing positive demand slice.
    pub demand: usize,
}

/// A half-open interval of potential residues modulo the menu gcd.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SymbolicPhase {
    /// Included lower endpoint.
    pub lo: usize,
    /// Excluded upper endpoint.
    pub hi: usize,
}

/// Supplied finite evidence, before any arithmetic acceptance claim.
///
/// Cutoffs use node-major, then mask-major, then residue-major order:
/// `((node * masks) + mask) * delta + residue`. Mask bit `a` denotes atom `a`.
/// Each minimum and parent table has exactly `delta` entries. Cutoffs cover
/// every stored node, including nodes unused by the final root.
#[derive(Clone, Copy, Debug)]
pub struct SymbolicCandidate<'c> {
    /// Potential phase to which the supplied rows apply.
    pub phase: SymbolicPhase,
    /// Attained least neutral spend at every normalized residue.
    pub minima: &'c [usize],
    /// Root entry is `None`; each nonzero residue has one attaining edge.
    pub parents: &'c [Option<SymbolicParent>],
    /// Tagged first-nonforcing rows over all nodes, masks, and residues.
    pub cutoffs: &'c [SymbolicCutoff],
}

/// Accepted finite equations bound to the exact immutable formula and policy.
///
/// Success of [`Formula::check_symbolic`] is the only public construction route.
/// Queries cannot replace or mutate the formula, weights, demands, or evidence.
/// This handle grants coordinate answers within its phase, not an actual-state
/// owner or a claim that external calls satisfy the weighted execution model.
///
/// ```compile_fail
/// use intuit::{Formula, Limits, SymbolicCandidate};
/// fn change_weights(formula: Formula<'_>, weights: &mut [usize], demands: &[usize],
///     evidence: SymbolicCandidate<'_>, limits: Limits) {
///     let artifact = formula.check_symbolic(weights, demands, evidence, limits).unwrap();
///     weights[0] = 7;
///     let _ = artifact.weights();
/// }
/// ```
///
/// ```compile_fail
/// use intuit::{Formula, Limits, SymbolicCandidate};
/// fn change_menu(formula: Formula<'_>, weights: &[usize], demands: &mut [usize],
///     evidence: SymbolicCandidate<'_>, limits: Limits) {
///     let artifact = formula.check_symbolic(weights, demands, evidence, limits).unwrap();
///     demands[0] = 7;
///     let _ = artifact.demands();
/// }
/// ```
///
/// ```compile_fail
/// use intuit::{Formula, Limits, Node, SymbolicCandidate};
/// fn change_program(nodes: &mut [Node], weights: &[usize], demands: &[usize],
///     evidence: SymbolicCandidate<'_>, limits: Limits) {
///     let formula = Formula::new(weights.len(), nodes, limits).unwrap();
///     let artifact = formula.check_symbolic(weights, demands, evidence, limits).unwrap();
///     nodes[0] = Node::Top;
///     let _ = artifact.formula();
/// }
/// ```
///
/// ```compile_fail
/// use intuit::{SymbolicArtifact, SymbolicPhase};
/// fn rebind_phase(mut artifact: SymbolicArtifact<'_, '_, '_, '_>) {
///     artifact.layout.phase = SymbolicPhase { lo: 0, hi: 1 };
/// }
/// ```
#[derive(Clone, Copy, Debug)]
pub struct SymbolicArtifact<'w, 'd, 'f, 'c> {
    layout: check::Layout<'w, 'd, 'f>,
    evidence: SymbolicCandidate<'c>,
    work: usize,
}

impl<'f> Formula<'f> {
    /// Check one complete nonempty-menu, single-phase arithmetic artifact.
    ///
    /// Weights are positive and match this formula's positional vocabulary.
    /// Demands are nonempty, positive, and strictly increasing. The gcd and
    /// normalized minimum are derived from those original demands. Empty atomic
    /// vocabularies work; Formula's existing nonempty-code contract is retained.
    /// No finite census, actual-state carrier, semantic oracle, or principal
    /// menu is required.
    ///
    /// Input limits precede shape checks. `cells` bounds each policy/evidence
    /// table and the complete cutoff dimensions separately; `worlds` is unused.
    /// One consuming work allowance covers the whole constructor. Each weight,
    /// demand, Euclidean iteration, power doubling, phase mask, minimum, parent,
    /// neutral-edge row, neutral edge, cutoff payload, node, mask, and residue iteration costs one
    /// unit. Each mask-weight and acquisition scan charges every atom, including
    /// absent or present atoms with no effect. Each implication neutral scan
    /// charges every residue. Formula construction has its own earlier budget.
    ///
    /// All finite arithmetic is exact or refuses. An overflowing nonwinning
    /// candidate conservatively refuses; overflow never denotes infinity.
    /// Work measures fixed-word operations, not elapsed time or bit complexity.
    ///
    /// # Errors
    /// Rejects malformed policy, dimensions, phase, neutral evidence, residues,
    /// or node equations. Refuses exceeded input/cell/work limits or arithmetic
    /// that does not fit in `usize`. Failure returns no artifact or answer.
    pub fn check_symbolic<'w, 'd, 'c>(
        self,
        weights: &'w [usize],
        demands: &'d [usize],
        evidence: SymbolicCandidate<'c>,
        limits: Limits,
    ) -> Result<SymbolicArtifact<'w, 'd, 'f, 'c>, SymbolicError> {
        let (layout, budget) = check::prepare(
            self,
            weights,
            demands,
            evidence,
            limits,
            Budget {
                remaining: limits.work,
            },
        )?;
        let budget = check::phase(layout, budget)?;
        let budget = neutral::check(layout, evidence, budget)?;
        let budget = rows::payloads(layout, evidence.cutoffs, budget)?;
        let remaining = rows::check(layout, evidence, budget)?;
        Ok(SymbolicArtifact {
            layout,
            evidence,
            work: limits.work - remaining.remaining,
        })
    }
}

impl<'w, 'd, 'f, 'c> SymbolicArtifact<'w, 'd, 'f, 'c> {
    /// The exact validated flat formula DAG.
    #[must_use]
    pub const fn formula(self) -> Formula<'f> {
        self.layout.formula
    }

    /// Positive weights in the retained formula's positional atom order.
    #[must_use]
    pub const fn weights(self) -> &'w [usize] {
        self.layout.weights
    }

    /// The exact nonempty, strictly increasing original demands.
    #[must_use]
    pub const fn demands(self) -> &'d [usize] {
        self.layout.demands
    }

    /// The accepted potential phase, not a raw-credit residue interval.
    #[must_use]
    pub const fn phase(self) -> SymbolicPhase {
        self.layout.phase
    }

    /// Positive gcd of the original demands.
    #[must_use]
    pub const fn modulus(self) -> usize {
        self.layout.modulus
    }

    /// Least original demand divided by the positive gcd.
    #[must_use]
    pub const fn delta(self) -> usize {
        self.layout.delta
    }

    /// Complete mask count `2^atoms`, independent of actual world identities.
    #[must_use]
    pub const fn masks(self) -> usize {
        self.layout.masks
    }

    /// Accepted neutral minimum values.
    #[must_use]
    pub const fn minima(self) -> &'c [usize] {
        self.evidence.minima
    }

    /// Accepted neutral attainability edges.
    #[must_use]
    pub const fn parents(self) -> &'c [Option<SymbolicParent>] {
        self.evidence.parents
    }

    /// Every accepted cutoff row, with shared DAG references preserved.
    #[must_use]
    pub const fn cutoffs(self) -> &'c [SymbolicCutoff] {
        self.evidence.cutoffs
    }

    /// Work charged by the entire successful constructor.
    #[must_use]
    pub const fn work(self) -> usize {
        self.work
    }
}
