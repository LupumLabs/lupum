//! Refutations retain their observed subject and checked candidate.

use super::Completion;
use crate::{Error, Formula, Judgement, Limits, Query, Refusal, Rejection, Truth};

/// A claim about the selected world in every admissible completion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Claim {
    /// Every completion forces the formula.
    Forced,
    /// Every completion does not force the formula.
    NotForced,
    /// Every completion forces the formula's intuitionistic negation.
    NegationForced,
}

impl Claim {
    const fn holds(self, truth: Truth) -> bool {
        match self {
            Self::Forced => matches!(truth, Truth::Forced),
            Self::NotForced => !matches!(truth, Truth::Forced),
            Self::NegationForced => matches!(truth, Truth::NegationForced),
        }
    }
}

/// A formula and observed world bound to one validated finite completion.
#[derive(Clone, Copy, Debug)]
pub struct CompletionQuery<'r, 'm, 'e, 'f> {
    completion: Completion<'r, 'm, 'e>,
    query: Query<'m, 'f>,
    world: usize,
}

/// A completed candidate evaluation that contradicts one universal claim.
///
/// Soundness is relative to the retained observation and positional vocabulary.
/// No finite search bound or external callback coverage is asserted.
#[derive(Clone, Copy, Debug)]
pub struct Refutation<'r, 'm, 'e, 'f> {
    subject: CompletionQuery<'r, 'm, 'e, 'f>,
    claim: Claim,
    judgement: Judgement<'m, 'f>,
}

impl<'r, 'm, 'e> Completion<'r, 'm, 'e> {
    /// Bind a formula to an observed world and its image in this completion.
    ///
    /// # Errors
    /// Rejects an invalid observed world or incompatible formula vocabulary.
    /// Refuses required evaluation storage that does not fit in `usize`.
    pub fn query<'f>(
        self,
        formula: Formula<'f>,
        world: usize,
    ) -> Result<CompletionQuery<'r, 'm, 'e, 'f>, Error> {
        if world >= self.embedding().len() {
            return Err(Rejection::World { world }.into());
        }
        let query = self
            .candidate()
            .model()
            .query(formula, self.embedding()[world])?;
        Ok(CompletionQuery {
            completion: self,
            query,
            world,
        })
    }
}

impl<'r, 'm, 'e, 'f> CompletionQuery<'r, 'm, 'e, 'f> {
    /// The checked relation between observation and candidate.
    #[must_use]
    pub const fn completion(self) -> Completion<'r, 'm, 'e> {
        self.completion
    }

    /// Selected world in the observation.
    #[must_use]
    pub const fn world(self) -> usize {
        self.world
    }

    /// The candidate query at the image of the observed world.
    #[must_use]
    pub const fn candidate_query(self) -> Query<'m, 'f> {
        self.query
    }

    /// Overflow-checked evaluation scratch prefix length.
    #[must_use]
    pub const fn required_cells(self) -> usize {
        self.query.required_cells()
    }

    /// Try to refute a universal claim using this finite completion.
    ///
    /// `None` means only that this candidate satisfies the claim. It establishes
    /// no universal answer. Evaluation has the scratch and work semantics of
    /// [`Query::evaluate`], including excess-storage preservation on refusal.
    ///
    /// # Errors
    /// Refuses exceeded dimensions, short storage, or exhausted evaluation work.
    pub fn refute(
        self,
        claim: Claim,
        scratch: &mut [bool],
        limits: Limits,
    ) -> Result<Option<Refutation<'r, 'm, 'e, 'f>>, Refusal> {
        let judgement = self.candidate_query().evaluate(scratch, limits)?;
        if claim.holds(judgement.truth()) {
            Ok(None)
        } else {
            Ok(Some(Refutation {
                subject: self,
                claim,
                judgement,
            }))
        }
    }
}

impl<'r, 'm, 'e, 'f> Refutation<'r, 'm, 'e, 'f> {
    /// Observation, candidate, embedding, formula, and selected observed world.
    #[must_use]
    pub const fn subject(self) -> CompletionQuery<'r, 'm, 'e, 'f> {
        self.subject
    }

    /// The universal claim contradicted by this candidate.
    #[must_use]
    pub const fn claim(self) -> Claim {
        self.claim
    }

    /// The exact evaluation that contradicts the claim.
    #[must_use]
    pub const fn judgement(self) -> Judgement<'m, 'f> {
        self.judgement
    }
}
