//! Classical witnesses at the frontier of an immutable observation.

use crate::{
    Budget, Error, Formula, Frame, LimitKind, Limits, Matrix, Model, Presentation, Query, Refusal,
    Rejection, bound, shape,
};

mod cover;
pub use cover::{CoverError, CoverRejection, FrontierCover};
mod materialize;
pub use materialize::{FrontierBuffer, FrontierLayout, FrontierTables, MaterializationError};
mod negation;
pub use negation::{
    FrontierProof, FrontierProofs, NegationBuffer, NegationError, NegationOutcome,
    NegationRejection, NegationScratch, ProofTable, UniversalNegation,
};

/// An observation, compatible formula, and selected observed world.
#[derive(Clone, Copy, Debug)]
pub struct FrontierQuery<'r, 'm, 'f> {
    observation: Presentation<'r, 'm>,
    query: Query<'m, 'f>,
}

/// A checked frontier profile refuting universal intuitionistic negation.
///
/// The retained formula is classically true at this profile. A pending source
/// admits a fresh sink with these values; a sealed terminal source already
/// supplies a witness. Neither case asserts forcing at the observed root.
/// Exhaustion declarations still require separate external provenance.
#[derive(Clone, Copy, Debug)]
pub struct FrontierWitness<'r, 'm, 'f, 'v> {
    subject: FrontierQuery<'r, 'm, 'f>,
    source: usize,
    values: &'v [bool],
    work: usize,
}

impl<'r, 'm> Presentation<'r, 'm> {
    /// Bind the universal-negation question to these exact rows and values.
    ///
    /// # Errors
    /// Has the subject validation and overflow contract of [`Model::query`].
    pub fn frontier_query<'f>(
        self,
        formula: Formula<'f>,
        world: usize,
    ) -> Result<FrontierQuery<'r, 'm, 'f>, Error> {
        let query = self.model().query(formula, world)?;
        Ok(FrontierQuery {
            observation: self,
            query,
        })
    }
}

impl<'r, 'm, 'f> FrontierQuery<'r, 'm, 'f> {
    /// The observation whose admissible completions define the claim.
    #[must_use]
    pub const fn observation(self) -> Presentation<'r, 'm> {
        self.observation
    }

    /// The exact observed model, formula, and root.
    #[must_use]
    pub const fn query(self) -> Query<'m, 'f> {
        self.query
    }

    /// One scratch cell per formula node, preserving DAG sharing.
    #[must_use]
    pub const fn required_cells(self) -> usize {
        self.query.formula.nodes.len()
    }

    /// Check one proposed frontier profile and its classical truth.
    ///
    /// `values` contains every positional atom, including unused atoms. Pending
    /// sources preserve true atoms; sealed terminal cones require exact values.
    /// `None` rejects only this proposal and establishes no universal answer.
    ///
    /// Each atom costs one work unit. After compatible atom values, a source
    /// declaring exhaustion costs one unit per observed world to check
    /// terminality and cone closure.
    /// Evaluation uses the remaining budget with [`Query::evaluate`]'s charges
    /// on a one-world model. An unreachable source returns `None` without work.
    /// Scratch is written only during evaluation; its excess is always untouched.
    /// A refusal can leave partial evaluation scratch but returns no witness.
    ///
    /// # Errors
    /// Rejects an invalid source or a profile with the wrong valuation length,
    /// before checking execution limits. Refuses exceeded limits, short storage,
    /// or exhausted work. Refusal establishes no logical answer.
    pub fn check<'v>(
        self,
        source: usize,
        values: &'v [bool],
        scratch: &mut [bool],
        limits: Limits,
    ) -> Result<Option<FrontierWitness<'r, 'm, 'f, 'v>>, Error> {
        let model = self.query.model;
        if source >= model.frame.worlds {
            return Err(Rejection::World { world: source }.into());
        }
        shape(Matrix::Valuation, model.atoms, values.len())?;
        self.preflight(scratch, limits)?;
        let Some(budget) = self.profile(
            source,
            values,
            Budget {
                remaining: limits.work,
            },
        )?
        else {
            return Ok(None);
        };
        let Some(evaluation_work) = classical(
            self.query.formula,
            values,
            scratch,
            Limits {
                work: budget.remaining,
                ..limits
            },
        )?
        else {
            return Ok(None);
        };
        Ok(Some(FrontierWitness {
            subject: self,
            source,
            values,
            work: limits.work - (budget.remaining - evaluation_work),
        }))
    }

    fn profile(
        self,
        source: usize,
        values: &[bool],
        budget: Budget,
    ) -> Result<Option<Budget>, Refusal> {
        let model = self.query.model;
        if !model.frame.relates(self.query.world, source) {
            return Ok(None);
        }
        let pending = !self.observation.reachability().rows().prefixes()[source].exhausted;
        let (compatible, budget) = atoms(model, source, values, pending, budget)?;
        if !compatible {
            return Ok(None);
        }
        let budget = if pending {
            budget
        } else {
            let (sealed, budget) = sealed(self.observation, source, budget)?;
            if !sealed {
                return Ok(None);
            }
            budget
        };
        Ok(Some(budget))
    }

    fn preflight(self, scratch: &[bool], limits: Limits) -> Result<(), Refusal> {
        let model = self.query.model;
        bound(model.frame.worlds, limits.worlds, LimitKind::Worlds)?;
        bound(model.atoms, limits.atoms, LimitKind::Atoms)?;
        bound(self.required_cells(), limits.nodes, LimitKind::Nodes)?;
        bound(model.frame.access.len(), limits.cells, LimitKind::Cells)?;
        bound(model.values.len(), limits.cells, LimitKind::Cells)?;
        bound(
            self.observation.reachability().rows().entries().len(),
            limits.cells,
            LimitKind::Cells,
        )?;
        bound(self.required_cells(), limits.cells, LimitKind::Cells)?;
        if scratch.len() < self.required_cells() {
            return Err(Refusal::Storage {
                required: self.required_cells(),
                available: scratch.len(),
            });
        }
        Ok(())
    }
}

fn classical(
    formula: Formula<'_>,
    values: &[bool],
    scratch: &mut [bool],
    limits: Limits,
) -> Result<Option<usize>, Refusal> {
    let (forced, work) = classical_value(formula, values, scratch, limits)?;
    if forced { Ok(Some(work)) } else { Ok(None) }
}

fn classical_value(
    formula: Formula<'_>,
    values: &[bool],
    scratch: &mut [bool],
    limits: Limits,
) -> Result<(bool, usize), Refusal> {
    let access = [true];
    let singleton = Query {
        model: Model {
            frame: Frame {
                worlds: 1,
                access: &access,
            },
            atoms: formula.atoms,
            values,
        },
        formula,
        world: 0,
        cells: formula.nodes.len(),
    };
    classified_work(singleton, scratch, limits)
}

fn classified_work(
    query: Query<'_, '_>,
    scratch: &mut [bool],
    limits: Limits,
) -> Result<(bool, usize), Refusal> {
    let judgement = query.evaluate(scratch, limits)?;
    Ok((judgement.is_forced(), judgement.work()))
}

fn atoms(
    model: Model<'_>,
    source: usize,
    values: &[bool],
    pending: bool,
    mut budget: Budget,
) -> Result<(bool, Budget), Refusal> {
    let mut compatible = true;
    let mut atom = 0;
    while atom < model.atoms {
        budget = budget.spend()?;
        let known = model.value(source, atom);
        if (pending && known && !values[atom]) || (!pending && known != values[atom]) {
            compatible = false;
        }
        atom += 1;
    }
    Ok((compatible, budget))
}

fn sealed(
    observation: Presentation<'_, '_>,
    source: usize,
    mut budget: Budget,
) -> Result<(bool, Budget), Refusal> {
    let closure = observation.reachability();
    let frame = closure.frame();
    let mut sealed = true;
    let mut future = 0;
    while future < frame.worlds {
        budget = budget.spend()?;
        if frame.relates(source, future)
            && (!frame.relates(future, source) || !closure.rows().prefixes()[future].exhausted)
        {
            sealed = false;
        }
        future += 1;
    }
    Ok((sealed, budget))
}

impl<'r, 'm, 'f, 'v> FrontierWitness<'r, 'm, 'f, 'v> {
    /// The exact universal-negation question refuted by this witness.
    #[must_use]
    pub const fn subject(self) -> FrontierQuery<'r, 'm, 'f> {
        self.subject
    }

    /// The reachable pending or sealed terminal world admitting this profile.
    #[must_use]
    pub const fn source(self) -> usize {
        self.source
    }

    /// The complete positional atom profile, borrowed independently of scratch.
    #[must_use]
    pub const fn values(self) -> &'v [bool] {
        self.values
    }

    /// Total charged work performed by the call returning this witness.
    #[must_use]
    pub const fn work(self) -> usize {
        self.work
    }
}

#[cfg(test)]
mod tests;
