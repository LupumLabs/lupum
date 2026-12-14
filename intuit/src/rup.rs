//! Bounded contextual RUP replay over immutable CNF and proof tables.

use crate::{Cnf, Limits, Literal, Refusal};

mod admit;
mod replay;

/// Exclusive literal and hint ends for one learned-clause addition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RupStep {
    /// End of this candidate clause in the flat literal table.
    pub literal_end: usize,
    /// End of this addition's ordered hints in the flat hint table.
    pub hint_end: usize,
}

/// Flat evidence table whose partition is invalid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RupTable {
    /// Candidate literal occurrences.
    Literals,
    /// One-based clause identifiers.
    Hints,
}

/// Caller-owned replay storage whose capacity is insufficient.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RupBuffer {
    /// One partial assignment per compiled variable.
    Assignments,
    /// Distinct transiently assigned variable indices.
    Trail,
}

/// Malformed evidence or an unsuccessful ordered derivation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RupRejection {
    /// There is no terminal empty-clause addition.
    EmptyProof,
    /// An end decreases or exceeds its flat table.
    End {
        /// Addition containing the invalid end.
        step: usize,
        /// Partitioned table.
        table: RupTable,
        /// Previous exclusive end.
        start: usize,
        /// Supplied exclusive end.
        end: usize,
        /// Supplied table length.
        length: usize,
    },
    /// The final end leaves an unconsumed suffix.
    Tail {
        /// Partitioned table.
        table: RupTable,
        /// Final exclusive end.
        end: usize,
        /// Supplied table length.
        length: usize,
    },
    /// A candidate literal lies outside the compiled variable range.
    Literal {
        /// Addition containing the literal.
        step: usize,
        /// Position in the flat literal table.
        position: usize,
        /// Invalid variable index.
        variable: usize,
    },
    /// Candidate variable indices are not strictly increasing.
    LiteralOrder {
        /// Addition containing the invalid ordering.
        step: usize,
        /// Position in the flat literal table.
        position: usize,
    },
    /// A hint is zero or names an unpublished clause.
    Hint {
        /// Addition containing the hint.
        step: usize,
        /// Position in the flat hint table.
        position: usize,
        /// Invalid one-based identifier.
        id: usize,
        /// Number of available initial and earlier clauses.
        available: usize,
    },
    /// An empty candidate precedes another addition.
    EarlyEmpty {
        /// Nonterminal empty addition.
        step: usize,
    },
    /// The final candidate is nonempty.
    MissingEmpty,
    /// Assumptions must cover the exact original atom vocabulary.
    Assumptions {
        /// Original atom count.
        expected: usize,
        /// Supplied Boolean count.
        actual: usize,
    },
    /// A hinted clause is already satisfied.
    SatisfiedHint {
        /// Current addition.
        step: usize,
        /// Position in the flat hint table.
        hint: usize,
    },
    /// A hinted clause has several distinct unassigned literals.
    NonUnitHint {
        /// Current addition.
        step: usize,
        /// Position in the flat hint table.
        hint: usize,
    },
    /// A contradiction leaves unconsumed hints.
    HintSuffix {
        /// Current addition.
        step: usize,
        /// First unconsumed hint position.
        hint: usize,
    },
    /// The ordered hints end without a contradiction.
    MissingConflict {
        /// Unproved addition.
        step: usize,
    },
}

/// Rejection and resource refusal establish no contextual refutation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum RupError {
    /// A concrete evidence or replay invariant failed.
    #[error("RUP evidence rejected: {0:?}")]
    Rejected(RupRejection),
    /// The operation exceeded its resource envelope.
    #[error("RUP checking refused: {0}")]
    Refused(Refusal),
    /// A named scratch buffer is too short.
    #[error("{buffer:?} storage requires {required} cells; {available} supplied")]
    Storage {
        /// Insufficient buffer.
        buffer: RupBuffer,
        /// Required prefix length.
        required: usize,
        /// Supplied slice length.
        available: usize,
    },
}

impl From<Refusal> for RupError {
    fn from(error: Refusal) -> Self {
        Self::Refused(error)
    }
}

impl From<RupRejection> for RupError {
    fn from(error: RupRejection) -> Self {
        Self::Rejected(error)
    }
}

/// Admitted syntax bound to one exact compiled formula.
///
/// Candidates have strictly increasing variable indices. One-based hints name
/// stored CNF clauses followed by earlier additions. The final candidate is the
/// only empty clause, and all flat evidence belongs to the declared partitions.
/// Admission does not establish any learned clause or refutation.
#[derive(Clone, Copy, Debug)]
pub struct RupProof<'f, 'b, 'p> {
    encoding: Cnf<'f, 'b>,
    steps: &'p [RupStep],
    literals: &'p [Literal],
    hints: &'p [usize],
    admission_work: usize,
}

/// The retained CNF has no model extending these positive original-atom assumptions.
///
/// False assumption cells are unconstrained. This result alone establishes no
/// frontier membership, source coverage, or intuitionistic universal judgement.
#[derive(Clone, Copy, Debug)]
pub struct RupRefutation<'f, 'b, 'a> {
    encoding: Cnf<'f, 'b>,
    assumptions: &'a [bool],
    work: usize,
}

impl<'f, 'b> Cnf<'f, 'b> {
    /// Admit complete immutable RUP tables for this CNF.
    ///
    /// `cells` bounds each table, compiled variables, and the combined initial
    /// and learned clause count. `atoms` and `nodes` bound the retained formula;
    /// `worlds` is unused. Work charges each header, candidate literal, and hint.
    /// Replay has a separate explicit budget.
    ///
    /// # Errors
    /// Rejects malformed partitions, noncanonical literals, unavailable hints,
    /// or missing terminal evidence; refuses dimension, arithmetic, or work limits.
    pub fn rup_proof<'p>(
        self,
        steps: &'p [RupStep],
        literals: &'p [Literal],
        hints: &'p [usize],
        limits: Limits,
    ) -> Result<RupProof<'f, 'b, 'p>, RupError> {
        let remaining = admit::proof(self, steps, literals, hints, limits)?;
        Ok(RupProof {
            encoding: self,
            steps,
            literals,
            hints,
            admission_work: limits.work - remaining.remaining,
        })
    }
}

impl<'f, 'b, 'p> RupProof<'f, 'b, 'p> {
    /// Check every addition under the exact supplied positive-atom baseline.
    ///
    /// The active assignment and trail regions have `cnf().variables()` cells.
    /// Capacity and assumption-shape failures precede mutation. Every return
    /// preserves both scratch tails. Replay rejection or work refusal may leave
    /// partial active scratch; each retry initializes assignments again. Successful
    /// replay rolls back transient assignments and retains only the baseline.
    ///
    /// Work charges initialization cells, assumption inspections and writes,
    /// addition dispatches, candidate literals, hint lookups, every hinted literal
    /// visit, transient assignments, and rollback entries. Admission work is separate.
    /// A satisfied or nonunit hint is rejected; conflict must consume the last hint.
    ///
    /// # Errors
    /// Rejects mismatched assumptions or an unsuccessful ordered derivation;
    /// refuses insufficient dimensions, work, or scratch storage.
    pub fn check<'a>(
        self,
        assumptions: &'a [bool],
        assignments: &mut [Option<bool>],
        trail: &mut [usize],
        limits: Limits,
    ) -> Result<RupRefutation<'f, 'b, 'a>, RupError> {
        admit::replay(
            self,
            assumptions.len(),
            assignments.len(),
            trail.len(),
            limits,
        )?;
        let remaining = replay::check(self, assumptions, assignments, trail, limits.work)?;
        Ok(RupRefutation {
            encoding: self.encoding,
            assumptions,
            work: limits.work - remaining.remaining,
        })
    }

    /// The exact compiled formula whose clause IDs start this proof.
    #[must_use]
    pub const fn cnf(self) -> Cnf<'f, 'b> {
        self.encoding
    }

    /// Validated addition headers, including the terminal empty candidate.
    #[must_use]
    pub const fn steps(self) -> &'p [RupStep] {
        self.steps
    }

    /// Canonically ordered candidate literals, partitioned by the headers.
    #[must_use]
    pub const fn literals(self) -> &'p [Literal] {
        self.literals
    }

    /// One-based initial or earlier learned clause IDs in propagation order.
    #[must_use]
    pub const fn hints(self) -> &'p [usize] {
        self.hints
    }

    /// Work consumed by syntax admission, separate from replay.
    #[must_use]
    pub const fn admission_work(self) -> usize {
        self.admission_work
    }
}

impl<'f, 'b, 'a> RupRefutation<'f, 'b, 'a> {
    /// The exact compiled formula refuted under the retained assumptions.
    #[must_use]
    pub const fn cnf(self) -> Cnf<'f, 'b> {
        self.encoding
    }

    /// Full original-atom baseline; only true cells impose assumptions.
    #[must_use]
    pub const fn assumptions(self) -> &'a [bool] {
        self.assumptions
    }

    /// Work consumed by this successful replay, excluding syntax admission.
    #[must_use]
    pub const fn work(self) -> usize {
        self.work
    }
}

#[cfg(test)]
mod tests;
