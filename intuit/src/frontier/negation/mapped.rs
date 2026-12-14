//! Deferred pending obligations under an admitted immutable cover.

use super::{
    Coverage, FrontierProofs, NegationError, NegationOutcome, NegationRejection, NegationScratch,
    SourceOutcome, UniversalNegation, check_source, preflight,
};
use crate::{Budget, Cnf, FrontierCover, FrontierQuery, FrontierWitness, LimitKind, Limits, bound};

impl<'f> Cnf<'f, '_> {
    /// Check universal negation using only an admitted cover's representatives.
    ///
    /// The cover supplies the exact observation and root; the encoding supplies
    /// the formula. Proof entries name exactly the map's fixed points, in
    /// increasing world order. Each proof is checked with its representative's
    /// original positives. Refutations transfer through the cover after complete
    /// traversal; their hint traces are never replayed at covered sources.
    ///
    /// Every world visit costs one unit, including deferred pending sources.
    /// Representative admission/replay and every original sealed check share
    /// the remaining allowance, with the same charges as [`Cnf::check_negation`].
    /// The receipt excludes the cover's separate admission work. Universal
    /// success requires all representative proofs and no unused proof entries.
    /// A checked sealed witness may return before later proofs are inspected.
    ///
    /// Preflight failures preserve all scratch. Later failures may leave partial
    /// active prefixes; tails are always preserved. Retry pays fresh initialization
    /// and traversal. Failure grants no receipt, so callers may debit the entire
    /// granted allowance. The result retains neither the map nor evidence tables.
    ///
    /// # Errors
    /// Rejects an incompatible formula or incomplete, misordered or malformed
    /// representative evidence. Refuses insufficient dimensions, scratch or work.
    /// A RUP failure identifies the representative and retains the typed leaf error.
    pub fn check_covered_negation<'r, 'm>(
        self,
        cover: FrontierCover<'r, 'm, '_>,
        proofs: FrontierProofs<'_>,
        scratch: NegationScratch<'_, '_, '_>,
        limits: Limits,
    ) -> Result<NegationOutcome<'r, 'm, 'f>, NegationError> {
        let subject = cover
            .observation()
            .frontier_query(self.formula(), cover.world())?;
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
        bound(cover.mapping().len(), limits.cells, LimitKind::Cells)?;
        match check_sources(
            self,
            subject,
            cover.mapping(),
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

fn check_sources(
    encoding: Cnf<'_, '_>,
    subject: FrontierQuery<'_, '_, '_>,
    mapping: &[Option<usize>],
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
        let selected = mapping[source];
        let deferred = matches!(selected, Some(representative) if representative != source);
        if deferred {
            budget = budget.spend()?;
        } else {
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
        }
        source += 1;
    }
}

#[cfg(test)]
mod tests;
