//! Checked finite completions of one immutable observation.

use super::{Budget, Error, LimitKind, Limits, Presentation, Rejection, Rows, bound};

mod query;
pub use query::{Claim, CompletionQuery, Refutation};

/// A candidate preserving known identities, atomic values, and immediate rows.
///
/// Observed edges survive under the injective embedding. Observed closed rows
/// admit no additional edges, including edges to anonymous candidate worlds.
/// Candidate exhaustion flags do not affect admissibility. Atom positions
/// share their caller-assigned meaning across both presentations.
///
/// ```compile_fail
/// use intuit::{Completion, Limits, RowPrefix, Rows};
/// let limits = Limits { worlds: 1, atoms: 0, nodes: 0, cells: 1, work: 20 };
/// let rows = Rows::new(&[RowPrefix { end: 0, exhausted: false }], &[], limits).unwrap();
/// let mut storage = [false];
/// let presentation = rows.reachability(&mut storage, limits).unwrap()
///     .with_valuation(0, &[], limits).unwrap();
/// let mut embedding = [0];
/// let completion = Completion::new(presentation, presentation, &embedding, limits).unwrap();
/// embedding[0] = 1;
/// assert_eq!(completion.embedding(), [0]);
/// ```
#[derive(Clone, Copy, Debug)]
pub struct Completion<'r, 'm, 'e> {
    observation: Presentation<'r, 'm>,
    candidate: Presentation<'r, 'm>,
    embedding: &'e [usize],
}

impl<'r, 'm, 'e> Completion<'r, 'm, 'e> {
    /// Validate one finite candidate against the exact observed presentation.
    ///
    /// Edge agreement is extensional: disabled slots and duplicate targets do
    /// not change the relation. Every scanned slot still consumes work. All
    /// inputs remain borrowed, and validation allocates or mutates nothing.
    ///
    /// # Errors
    /// Rejects incompatible vocabularies, invalid embeddings, changed known
    /// atoms, missing recorded edges, or added closed-row edges. Refuses
    /// exceeded dimensions or exhausted work; refusal yields no completion.
    pub fn new(
        observation: Presentation<'r, 'm>,
        candidate: Presentation<'r, 'm>,
        embedding: &'e [usize],
        limits: Limits,
    ) -> Result<Self, Error> {
        check_limits(observation, limits)?;
        check_limits(candidate, limits)?;
        if observation.model().atoms() != candidate.model().atoms() {
            return Err(Rejection::Vocabulary.into());
        }
        if embedding.len() != observation.model().frame().worlds() {
            return Err(Rejection::EmbeddingLength {
                expected: observation.model().frame().worlds(),
                actual: embedding.len(),
            }
            .into());
        }
        let completion = Self {
            observation,
            candidate,
            embedding,
        };
        let budget = Budget {
            remaining: limits.work,
        };
        let budget = completion.check_embedding(budget)?;
        let _remaining = completion.check_worlds(budget)?;
        Ok(completion)
    }

    fn check_embedding(self, mut budget: Budget) -> Result<Budget, Error> {
        let mut world = 0;
        while world < self.embedding.len() {
            budget = budget.spend()?;
            if self.embedding[world] >= self.candidate.model().frame().worlds() {
                return Err(Rejection::EmbeddingTarget {
                    world,
                    target: self.embedding[world],
                }
                .into());
            }
            budget = self.check_distinct(world, budget)?;
            world += 1;
        }
        Ok(budget)
    }

    fn check_distinct(self, world: usize, mut budget: Budget) -> Result<Budget, Error> {
        let mut previous = 0;
        while previous < world {
            budget = budget.spend()?;
            if self.embedding[previous] == self.embedding[world] {
                return Err(Rejection::EmbeddingAlias {
                    first: previous,
                    second: world,
                }
                .into());
            }
            previous += 1;
        }
        Ok(budget)
    }

    fn check_worlds(self, mut budget: Budget) -> Result<Budget, Error> {
        let mut world = 0;
        while world < self.embedding.len() {
            budget = budget.spend()?;
            budget = self.check_atoms(world, budget)?;
            budget = self.check_recorded(world, budget)?;
            if self.observation.reachability().rows().prefixes()[world].exhausted {
                budget = self.check_closed(world, budget)?;
            }
            world += 1;
        }
        Ok(budget)
    }

    fn check_atoms(self, world: usize, mut budget: Budget) -> Result<Budget, Error> {
        let mut atom = 0;
        while atom < self.observation.model().atoms() {
            budget = budget.spend()?;
            if self.observation.model().value(world, atom)
                != self.candidate.model().value(self.embedding[world], atom)
            {
                return Err(Rejection::AtomAgreement { world, atom }.into());
            }
            atom += 1;
        }
        Ok(budget)
    }

    fn check_recorded(self, world: usize, mut budget: Budget) -> Result<Budget, Error> {
        let observed = self.observation.reachability().rows();
        let proposed = self.candidate.reachability().rows();
        let mut slot = observed.start(world);
        while slot < observed.prefixes()[world].end {
            budget = budget.spend()?;
            let entry = observed.entries()[slot];
            if let Some(target) = entry {
                let (found, remaining) = contains_step(
                    proposed,
                    self.embedding[world],
                    self.embedding[target],
                    budget,
                )?;
                budget = remaining;
                if !found {
                    return Err(Rejection::MissingStep {
                        source: world,
                        target,
                    }
                    .into());
                }
            }
            slot += 1;
        }
        Ok(budget)
    }

    fn check_closed(self, world: usize, mut budget: Budget) -> Result<Budget, Error> {
        let proposed = self.candidate.reachability().rows();
        let mapped = self.embedding[world];
        let mut slot = proposed.start(mapped);
        while slot < proposed.prefixes()[mapped].end {
            budget = budget.spend()?;
            let entry = proposed.entries()[slot];
            if let Some(target) = entry {
                let (found, remaining) = self.contains_mapped(world, target, budget)?;
                budget = remaining;
                if !found {
                    return Err(Rejection::ClosedStep { world, target }.into());
                }
            }
            slot += 1;
        }
        Ok(budget)
    }

    fn contains_mapped(
        self,
        world: usize,
        target: usize,
        mut budget: Budget,
    ) -> Result<(bool, Budget), Error> {
        let observed = self.observation.reachability().rows();
        let mut found = false;
        let mut slot = observed.start(world);
        while slot < observed.prefixes()[world].end {
            budget = budget.spend()?;
            let entry = observed.entries()[slot];
            if let Some(known) = entry
                && self.embedding[known] == target
            {
                found = true;
            }
            slot += 1;
        }
        Ok((found, budget))
    }

    /// The exact observation whose admissible completions are being considered.
    #[must_use]
    pub const fn observation(self) -> Presentation<'r, 'm> {
        self.observation
    }

    /// The validated candidate presentation.
    #[must_use]
    pub const fn candidate(self) -> Presentation<'r, 'm> {
        self.candidate
    }

    /// The immutable, injective mapping from observed to candidate worlds.
    #[must_use]
    pub const fn embedding(self) -> &'e [usize] {
        self.embedding
    }
}

fn check_limits(input: Presentation<'_, '_>, limits: Limits) -> Result<(), Error> {
    let checked = input.model();
    bound(checked.frame().worlds(), limits.worlds, LimitKind::Worlds)?;
    bound(checked.atoms(), limits.atoms, LimitKind::Atoms)?;
    bound(
        checked.frame().accessibility().len(),
        limits.cells,
        LimitKind::Cells,
    )?;
    bound(checked.valuation().len(), limits.cells, LimitKind::Cells)?;
    bound(
        input.reachability().rows().entries().len(),
        limits.cells,
        LimitKind::Cells,
    )?;
    Ok(())
}

fn contains_step(
    input: Rows<'_>,
    world: usize,
    target: usize,
    mut budget: Budget,
) -> Result<(bool, Budget), Error> {
    let mut found = false;
    let mut slot = input.start(world);
    while slot < input.prefixes()[world].end {
        budget = budget.spend()?;
        let entry = input.entries()[slot];
        if let Some(value) = entry
            && value == target
        {
            found = true;
        }
        slot += 1;
    }
    Ok((found, budget))
}

#[cfg(test)]
mod tests;
