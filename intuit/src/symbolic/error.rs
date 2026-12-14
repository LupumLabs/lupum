//! Arithmetic rejection retains policy, table, and coordinate context.

use super::SymbolicCutoff;
use crate::Refusal;

/// A complete policy or evidence slice.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymbolicTable {
    /// One weight per declared atom.
    Weights,
    /// Original positive neutral demands.
    Demands,
    /// One neutral minimum per normalized residue.
    Minima,
    /// One optional attaining edge per normalized residue.
    Parents,
    /// Every node/mask/residue cutoff.
    Cutoffs,
}

/// A concrete failure of the finite arithmetic contract or query scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymbolicRejection {
    /// A policy or evidence slice has the wrong length.
    Length {
        /// Offending table.
        table: SymbolicTable,
        /// Required complete length.
        expected: usize,
        /// Supplied length.
        actual: usize,
    },
    /// This format requires at least one positive original demand.
    EmptyMenu,
    /// Atomic acquisition has zero original cost.
    ZeroWeight {
        /// Positional atom.
        atom: usize,
    },
    /// Neutral spending has zero original cost.
    ZeroDemand {
        /// Position in the original demands.
        demand: usize,
    },
    /// Demands must be strictly increasing, without duplicates.
    DemandOrder {
        /// Offending position, greater than zero.
        demand: usize,
    },
    /// Phase endpoints do not satisfy `lo < hi <= modulus`.
    PhaseInterval {
        /// Supplied included endpoint.
        lo: usize,
        /// Supplied excluded endpoint.
        hi: usize,
        /// Derived menu gcd.
        modulus: usize,
    },
    /// A mask's level changes inside the proposed phase interval.
    PhaseLevel {
        /// Complete mask position.
        mask: usize,
        /// Level at the included endpoint.
        lower: usize,
        /// Level at the last included phase.
        upper: usize,
    },
    /// Neutral residue zero must have minimum zero.
    ZeroMinimum {
        /// Supplied root minimum.
        value: usize,
    },
    /// Neutral residue zero must have no parent.
    RootParent,
    /// A minimum does not have its table position's residue.
    MinimumResidue {
        /// Neutral residue position.
        residue: usize,
        /// Supplied minimum.
        value: usize,
    },
    /// A nonzero residue lacks an attaining parent.
    MissingParent {
        /// Neutral residue position.
        residue: usize,
    },
    /// A parent names an unknown residue or original demand.
    ParentCoordinate {
        /// Parent's table position.
        residue: usize,
        /// Supplied preceding residue.
        previous: usize,
        /// Supplied original demand position.
        demand: usize,
    },
    /// A parent's normalized edge reaches another residue.
    ParentResidue {
        /// Required target residue.
        residue: usize,
        /// Actual normalized target residue.
        actual: usize,
    },
    /// A parent edge does not attain the recorded minimum.
    ParentDistance {
        /// Target residue.
        residue: usize,
        /// Parent minimum plus normalized demand.
        expected: usize,
        /// Supplied target minimum.
        actual: usize,
    },
    /// A neutral edge violates the minimum upper bound.
    NeutralEdge {
        /// Source residue.
        residue: usize,
        /// Original demand position.
        demand: usize,
        /// Target residue.
        target: usize,
    },
    /// A finite cutoff has another normalized residue.
    CutoffResidue {
        /// Stored node position.
        node: usize,
        /// Complete mask position.
        mask: usize,
        /// Required residue.
        residue: usize,
        /// Supplied finite cutoff.
        value: usize,
    },
    /// A stored row fails its node's finite arithmetic equation.
    Equation {
        /// Stored node position.
        node: usize,
        /// Complete mask position.
        mask: usize,
        /// Normalized residue.
        residue: usize,
        /// Cutoff required by the finite equations.
        expected: SymbolicCutoff,
        /// Supplied cutoff.
        actual: SymbolicCutoff,
    },
    /// Query node lies outside the exact retained program.
    Node {
        /// Supplied node position.
        node: usize,
    },
    /// Query mask lies outside the complete positional vocabulary.
    Mask {
        /// Supplied mask.
        mask: usize,
    },
    /// Query potential residue lies outside the accepted phase.
    QueryPhase {
        /// Derived potential residue.
        phase: usize,
        /// Included endpoint.
        lo: usize,
        /// Excluded endpoint.
        hi: usize,
    },
}

/// Rejection or resource refusal returns no accepted artifact or logical answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum SymbolicError {
    /// A policy, finite equation, or query coordinate is invalid.
    #[error("symbolic forcing rejected: {0:?}")]
    Rejected(SymbolicRejection),
    /// Required resources or exact finite arithmetic are unavailable.
    #[error("symbolic forcing refused: {0:?}")]
    Refused(Refusal),
}

impl From<Refusal> for SymbolicError {
    fn from(refusal: Refusal) -> Self {
        Self::Refused(refusal)
    }
}

impl From<SymbolicRejection> for SymbolicError {
    fn from(rejection: SymbolicRejection) -> Self {
        Self::Rejected(rejection)
    }
}
