//! Exact source coverage and shared work accounting for universal negation.

use core::ops::Range;

use super::{FrontierQuery, FrontierWitness, classical_value, sealed};
use crate::{
    Budget, Cnf, Error, LimitKind, Limits, Literal, Presentation, Refusal, Rejection, RupError,
    RupStep, bound,
};

/// Untrusted ranges into shared proof tables for one named pending source.
///
/// Each proof starts from the shared CNF and that source's recorded positives.
/// Supply the sources required by the checking operation, in increasing world
/// order. Ranges may overlap; shared bytes do not share learned clauses.
#[derive(Clone, Debug)]
pub struct FrontierProof {
    /// Observed world whose positive assumptions apply to this proof.
    pub source: usize,
    /// Complete candidate-literal and hint partitions.
    pub steps: Range<usize>,
    /// Candidate literal occurrences.
    pub literals: Range<usize>,
    /// One-based references to the shared base or earlier additions of this proof.
    pub hints: Range<usize>,
}

/// Caller-owned evidence tables, borrowed only for the check.
///
/// Step boundaries and hint clause IDs are local to each entry's selected slices.
/// Unreferenced table cells are permitted and do not participate in acceptance.
/// [`Cnf::check_negation`] requires all reachable pending sources;
/// [`Cnf::check_covered_negation`] requires only the admitted cover's fixed points.
#[derive(Clone, Copy, Debug)]
pub struct FrontierProofs<'p> {
    /// Exactly the required sources, in increasing world order.
    pub entries: &'p [FrontierProof],
    /// RUP candidate and hint partitions.
    pub steps: &'p [RupStep],
    /// Candidate literal occurrences.
    pub literals: &'p [Literal],
    /// One-based clause references.
    pub hints: &'p [usize],
}

/// Evidence table containing an invalid range.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofTable {
    /// Candidate and hint partitions.
    Steps,
    /// Candidate literal occurrences.
    Literals,
    /// Clause references.
    Hints,
}

/// Scratch borrowed only for one whole-query check.
#[derive(Debug)]
pub struct NegationScratch<'a, 't, 'e> {
    /// One partial assignment per compiled variable.
    pub assignments: &'a mut [Option<bool>],
    /// One rollback entry per compiled variable.
    pub trail: &'t mut [usize],
    /// One Boolean per formula node for sealed-profile evaluation.
    pub evaluation: &'e mut [bool],
}

/// Caller storage whose active prefix is too short.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NegationBuffer {
    /// Partial assignments for a pending proof.
    Assignments,
    /// Transient assignment indices.
    Trail,
    /// Classical formula values at sealed sources.
    Evaluation,
}

/// Subject mismatch or incomplete source coverage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NegationRejection {
    /// The observation, encoded formula, and root do not form a valid query.
    Subject(Rejection),
    /// A reachable pending source has no proof entry.
    MissingProof {
        /// Source requiring the next proof.
        source: usize,
    },
    /// The next entry names a different source.
    ProofSource {
        /// Position in the supplied proof table.
        position: usize,
        /// Next source requiring a proof.
        expected: usize,
        /// Source named by the entry.
        actual: usize,
    },
    /// Complete source traversal leaves unconsumed proof entries.
    ProofTail {
        /// First unused entry.
        position: usize,
    },
    /// A source entry selects a reversed or out-of-bounds range.
    ProofRange {
        /// Source-entry position.
        position: usize,
        /// Selected evidence table.
        table: ProofTable,
        /// Inclusive start.
        start: usize,
        /// Exclusive end.
        end: usize,
        /// Table length.
        available: usize,
    },
}

/// A failed call grants no universal result.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum NegationError {
    /// The subject or source table is invalid.
    #[error("universal negation rejected: {0:?}")]
    Rejected(NegationRejection),
    /// An execution limit is insufficient.
    #[error("universal negation refused: {0}")]
    Refused(Refusal),
    /// A named scratch buffer is too short.
    #[error("{buffer:?} storage requires {required} cells; {available} supplied")]
    Storage {
        /// Insufficient scratch buffer.
        buffer: NegationBuffer,
        /// Required active prefix length.
        required: usize,
        /// Supplied slice length.
        available: usize,
    },
    /// Source-local syntax admission or replay failed.
    #[error("RUP proof for world {world} failed: {error}")]
    Proof {
        /// Source whose recorded positives were used.
        world: usize,
        /// The leaf's structural, resource, or replay failure.
        #[source]
        error: RupError,
    },
}

impl From<Refusal> for NegationError {
    fn from(refusal: Refusal) -> Self {
        Self::Refused(refusal)
    }
}

impl From<Error> for NegationError {
    fn from(failure: Error) -> Self {
        match failure {
            Error::Rejected(rejection) => Self::Rejected(NegationRejection::Subject(rejection)),
            Error::Refused(refusal) => Self::Refused(refusal),
        }
    }
}

/// Every admissible completion forces negation at the retained query's root.
///
/// The claim is relative to the exact immutable observation and its declared
/// exhaustion. External enumeration provenance remains a separate obligation.
/// Neither certificates, CNF buffers, nor scratch are retained.
#[derive(Clone, Copy, Debug)]
pub struct UniversalNegation<'r, 'm, 'f> {
    subject: FrontierQuery<'r, 'm, 'f>,
    work: usize,
}

/// A complete universal certificate or an independently checked counterexample.
#[derive(Clone, Copy, Debug)]
pub enum NegationOutcome<'r, 'm, 'f> {
    /// Every pending and sealed source obligation was discharged.
    Proven(UniversalNegation<'r, 'm, 'f>),
    /// A reachable sealed terminal profile makes the formula classically true.
    Witness(FrontierWitness<'r, 'm, 'f, 'm>),
}

impl<'r, 'm, 'f> UniversalNegation<'r, 'm, 'f> {
    /// The exact observation, formula, and selected root.
    #[must_use]
    pub const fn subject(self) -> FrontierQuery<'r, 'm, 'f> {
        self.subject
    }

    /// All charged source visits, closure scans, admissions, and evaluations.
    #[must_use]
    pub const fn work(self) -> usize {
        self.work
    }
}

impl<'f> Cnf<'f, '_> {
    /// Check complete frontier obligations using one shared work allowance.
    ///
    /// The encoded formula constructs the query, so proof bases cannot substitute
    /// a different formula. Every source visit costs one unit. Reachable exhausted
    /// sources also cost one unit per observed world for the sealed-cone scan.
    /// Pending sources pay both [`Cnf::rup_proof`] admission and replay; sealed
    /// sources pay singleton evaluation, including false outcomes.
    ///
    /// Proofs are consumed only at reachable pending sources, in increasing order.
    /// Universal success requires exact coverage and no unused proof tail.
    /// A checked sealed witness may return early without inspecting later proofs.
    ///
    /// Preflight subject, dimension, and scratch-capacity failures preserve all
    /// scratch. Later errors may leave partial active prefixes. Every outcome
    /// preserves scratch tails. Retry pays fresh initialization and every scan;
    /// callers must account for failed attempts, conservatively debiting the whole
    /// granted allowance when no work receipt is returned.
    ///
    /// # Errors
    /// Rejects an incompatible subject, missing or misordered source evidence,
    /// and unused proof entries. Refuses insufficient dimensions, scratch, or
    /// work. A source-local RUP failure retains its world and typed leaf error.
    pub fn check_negation<'r, 'm>(
        self,
        observation: Presentation<'r, 'm>,
        world: usize,
        proofs: FrontierProofs<'_>,
        scratch: NegationScratch<'_, '_, '_>,
        limits: Limits,
    ) -> Result<NegationOutcome<'r, 'm, 'f>, NegationError> {
        let subject = observation.frontier_query(self.formula(), world)?;
        let NegationScratch {
            assignments,
            trail,
            evaluation,
        } = scratch;
        preflight(
            self,
            subject,
            proofs,
            assignments.len(),
            trail.len(),
            evaluation,
            limits,
        )?;
        match check_sources(
            self,
            subject,
            proofs,
            NegationScratch {
                assignments,
                trail,
                evaluation,
            },
            limits,
        )? {
            Coverage::Complete { work } => {
                Ok(NegationOutcome::Proven(UniversalNegation { subject, work }))
            }
            Coverage::Witness { source, work } => {
                let model = subject.query.model;
                let start = source * model.atoms;
                Ok(NegationOutcome::Witness(FrontierWitness {
                    subject,
                    source,
                    values: &model.values[start..start + model.atoms],
                    work,
                }))
            }
        }
    }
}

enum Coverage {
    Complete { work: usize },
    Witness { source: usize, work: usize },
}

fn check_sources(
    encoding: Cnf<'_, '_>,
    subject: FrontierQuery<'_, '_, '_>,
    proofs: FrontierProofs<'_>,
    scratch: NegationScratch<'_, '_, '_>,
    limits: Limits,
) -> Result<Coverage, NegationError> {
    let NegationScratch {
        assignments,
        trail,
        evaluation,
    } = scratch;
    let mut budget = Budget {
        remaining: limits.work,
    };
    let mut source = 0;
    let mut position = 0;
    loop {
        if source == subject.query.model.frame.worlds {
            if position != proofs.entries.len() {
                return Err(NegationError::Rejected(NegationRejection::ProofTail {
                    position,
                }));
            }
            return Ok(Coverage::Complete {
                work: limits.work - budget.remaining,
            });
        }
        let checked = check_source(
            encoding,
            subject,
            source,
            proofs,
            position,
            NegationScratch {
                assignments,
                trail,
                evaluation,
            },
            Limits {
                work: budget.remaining,
                ..limits
            },
        )?;
        budget.remaining -= checked.work();
        match checked {
            SourceOutcome::Skipped { .. } | SourceOutcome::Sealed { forced: false, .. } => {}
            SourceOutcome::Refuted { .. } => position += 1,
            SourceOutcome::Sealed { forced: true, .. } => {
                return Ok(Coverage::Witness {
                    source,
                    work: limits.work - budget.remaining,
                });
            }
        }
        source += 1;
    }
}

#[derive(Clone, Copy)]
enum SourceOutcome {
    Skipped { work: usize },
    Refuted { work: usize },
    Sealed { forced: bool, work: usize },
}

impl SourceOutcome {
    const fn work(self) -> usize {
        match self {
            Self::Skipped { work } | Self::Refuted { work } | Self::Sealed { work, .. } => work,
        }
    }
}

fn check_source(
    encoding: Cnf<'_, '_>,
    subject: FrontierQuery<'_, '_, '_>,
    source: usize,
    proofs: FrontierProofs<'_>,
    position: usize,
    scratch: NegationScratch<'_, '_, '_>,
    limits: Limits,
) -> Result<SourceOutcome, NegationError> {
    let NegationScratch {
        assignments,
        trail,
        evaluation,
    } = scratch;
    let mut budget = Budget {
        remaining: limits.work,
    }
    .spend()?;
    let model = subject.query.model;
    if !model.frame.relates(subject.query.world, source) {
        return Ok(SourceOutcome::Skipped {
            work: limits.work - budget.remaining,
        });
    }
    let start = source * model.atoms;
    let values = &model.values[start..start + model.atoms];
    if subject.observation.reachability().rows().prefixes()[source].exhausted {
        let (terminal, remaining) = sealed(subject.observation, source, budget)?;
        budget = remaining;
        if !terminal {
            return Ok(SourceOutcome::Skipped {
                work: limits.work - budget.remaining,
            });
        }
        let (forced, used) = classical_value(
            encoding.formula(),
            values,
            evaluation,
            Limits {
                work: budget.remaining,
                ..limits
            },
        )?;
        budget.remaining -= used;
        return Ok(SourceOutcome::Sealed {
            forced,
            work: limits.work - budget.remaining,
        });
    }
    if position == proofs.entries.len() {
        return Err(NegationError::Rejected(NegationRejection::MissingProof {
            source,
        }));
    }
    let evidence = &proofs.entries[position];
    if evidence.source != source {
        return Err(NegationError::Rejected(NegationRejection::ProofSource {
            position,
            expected: source,
            actual: evidence.source,
        }));
    }
    proof_range(
        position,
        ProofTable::Steps,
        &evidence.steps,
        proofs.steps.len(),
    )?;
    proof_range(
        position,
        ProofTable::Literals,
        &evidence.literals,
        proofs.literals.len(),
    )?;
    proof_range(
        position,
        ProofTable::Hints,
        &evidence.hints,
        proofs.hints.len(),
    )?;
    let selected = Evidence {
        steps: &proofs.steps[evidence.steps.start..evidence.steps.end],
        literals: &proofs.literals[evidence.literals.start..evidence.literals.end],
        hints: &proofs.hints[evidence.hints.start..evidence.hints.end],
    };
    let used = match pending(
        encoding,
        selected,
        values,
        assignments,
        trail,
        Limits {
            work: budget.remaining,
            ..limits
        },
    ) {
        Ok(used) => used,
        Err(error) => {
            return Err(NegationError::Proof {
                world: source,
                error,
            });
        }
    };
    budget.remaining -= used;
    Ok(SourceOutcome::Refuted {
        work: limits.work - budget.remaining,
    })
}

fn preflight(
    encoding: Cnf<'_, '_>,
    subject: FrontierQuery<'_, '_, '_>,
    proofs: FrontierProofs<'_>,
    assignment_count: usize,
    trail_count: usize,
    evaluation: &[bool],
    limits: Limits,
) -> Result<(), NegationError> {
    bound(encoding.variables(), limits.cells, LimitKind::Cells)?;
    bound(encoding.ends().len(), limits.cells, LimitKind::Cells)?;
    bound(encoding.literals().len(), limits.cells, LimitKind::Cells)?;
    bound(proofs.entries.len(), limits.cells, LimitKind::Cells)?;
    bound(proofs.steps.len(), limits.cells, LimitKind::Cells)?;
    bound(proofs.literals.len(), limits.cells, LimitKind::Cells)?;
    bound(proofs.hints.len(), limits.cells, LimitKind::Cells)?;
    storage(
        NegationBuffer::Assignments,
        encoding.variables(),
        assignment_count,
    )?;
    storage(NegationBuffer::Trail, encoding.variables(), trail_count)?;
    storage(
        NegationBuffer::Evaluation,
        subject.required_cells(),
        evaluation.len(),
    )?;
    subject.preflight(evaluation, limits)?;
    Ok(())
}

const fn storage(
    buffer: NegationBuffer,
    required: usize,
    available: usize,
) -> Result<(), NegationError> {
    if available < required {
        return Err(NegationError::Storage {
            buffer,
            required,
            available,
        });
    }
    Ok(())
}

const fn proof_range(
    position: usize,
    table: ProofTable,
    range: &Range<usize>,
    available: usize,
) -> Result<(), NegationError> {
    if range.start > range.end || range.end > available {
        return Err(NegationError::Rejected(NegationRejection::ProofRange {
            position,
            table,
            start: range.start,
            end: range.end,
            available,
        }));
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct Evidence<'p> {
    steps: &'p [RupStep],
    literals: &'p [Literal],
    hints: &'p [usize],
}

fn pending(
    encoding: Cnf<'_, '_>,
    evidence: Evidence<'_>,
    assumptions: &[bool],
    assignments: &mut [Option<bool>],
    trail: &mut [usize],
    limits: Limits,
) -> Result<usize, RupError> {
    let proof = encoding.rup_proof(evidence.steps, evidence.literals, evidence.hints, limits)?;
    let remaining = limits.work - proof.admission_work();
    let refutation = proof.check(
        assumptions,
        assignments,
        trail,
        Limits {
            work: remaining,
            ..limits
        },
    )?;
    Ok(limits.work - (remaining - refutation.work()))
}

mod mapped;

#[cfg(test)]
mod tests;
