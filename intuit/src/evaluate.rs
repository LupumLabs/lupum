//! Structural formula evaluation over a complete finite model.

use super::{Budget, LimitKind, Limits, Model, Node, Query, Refusal, bound};

/// Exact forcing at one world of the declared finite model.
///
/// `Neither` and `NegationForced` both imply that the formula is not forced.
/// Resource refusal and partial exploration are not values of this type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Truth {
    /// The formula is forced.
    Forced,
    /// Neither the formula nor its intuitionistic negation is forced.
    Neither,
    /// The formula's intuitionistic negation is forced.
    NegationForced,
}

/// A completed answer bound to its immutable model, formula, and world.
#[derive(Clone, Copy, Debug)]
pub struct Judgement<'m, 'f> {
    query: Query<'m, 'f>,
    truth: Truth,
    work: usize,
}

impl<'m, 'f> Judgement<'m, 'f> {
    /// The checked subject to which this answer applies.
    #[must_use]
    pub const fn query(self) -> Query<'m, 'f> {
        self.query
    }

    /// The exact formula/negation forcing classification.
    #[must_use]
    pub const fn truth(self) -> Truth {
        self.truth
    }

    /// Whether this world forces the formula.
    #[must_use]
    pub const fn is_forced(self) -> bool {
        matches!(self.truth, Truth::Forced)
    }

    /// Whether this world forces the formula's intuitionistic negation.
    #[must_use]
    pub const fn is_negation_forced(self) -> bool {
        matches!(self.truth, Truth::NegationForced)
    }

    /// Charged iterations used by evaluation and negation classification.
    #[must_use]
    pub const fn work(self) -> usize {
        self.work
    }
}

fn implication(
    model: Model<'_>,
    table: &[bool],
    world: usize,
    left: usize,
    right: usize,
    mut budget: Budget,
) -> Result<(bool, Budget), Refusal> {
    let worlds = model.frame.worlds;
    let mut forced = true;
    let mut future = 0;
    while future < worlds {
        budget = budget.spend()?;
        if model.frame.relates(world, future)
            && table[left * worlds + future]
            && !table[right * worlds + future]
        {
            forced = false;
        }
        future += 1;
    }
    Ok((forced, budget))
}

fn row(
    model: Model<'_>,
    node: Node,
    position: usize,
    table: &mut [bool],
    mut budget: Budget,
) -> Result<Budget, Refusal> {
    let worlds = model.frame.worlds;
    let mut world = 0;
    while world < worlds {
        budget = budget.spend()?;
        let forced = match node {
            Node::Atom(atom) => model.value(world, atom),
            Node::Bottom => false,
            Node::Top => true,
            Node::And(left, right) => table[left * worlds + world] && table[right * worlds + world],
            Node::Or(left, right) => table[left * worlds + world] || table[right * worlds + world],
            Node::Imp(left, right) => {
                let (forced, remaining) = implication(model, table, world, left, right, budget)?;
                budget = remaining;
                forced
            }
        };
        table[position * worlds + world] = forced;
        world += 1;
    }
    Ok(budget)
}

fn classify(
    model: Model<'_>,
    table: &[bool],
    root: usize,
    world: usize,
    mut budget: Budget,
) -> Result<(Truth, Budget), Refusal> {
    let worlds = model.frame.worlds;
    if table[root * worlds + world] {
        return Ok((Truth::Forced, budget));
    }
    let mut truth = Truth::NegationForced;
    let mut future = 0;
    while future < worlds {
        budget = budget.spend()?;
        if model.frame.relates(world, future) && table[root * worlds + future] {
            truth = Truth::Neither;
        }
        future += 1;
    }
    Ok((truth, budget))
}

impl<'m, 'f> Query<'m, 'f> {
    /// Evaluate this query using caller-owned scratch.
    ///
    /// The first [`Self::required_cells`] cells are overwritten in node-major
    /// order. Initial contents are irrelevant and excess scratch is untouched.
    /// A work refusal may leave a written prefix, but returns no judgement.
    /// Each node and each evaluated world costs one work unit; every implication
    /// scans all worlds at one unit each. A non-forced root costs one additional
    /// all-world scan to classify its negation.
    ///
    /// # Errors
    /// Refuses exceeded limits, insufficient scratch, or exhausted work.
    pub fn evaluate(
        self,
        scratch: &mut [bool],
        limits: Limits,
    ) -> Result<Judgement<'m, 'f>, Refusal> {
        let model = self.model;
        let formula = self.formula;
        let world = self.world;
        bound(model.frame.worlds, limits.worlds, LimitKind::Worlds)?;
        bound(model.atoms, limits.atoms, LimitKind::Atoms)?;
        bound(formula.nodes.len(), limits.nodes, LimitKind::Nodes)?;
        bound(model.frame.access.len(), limits.cells, LimitKind::Cells)?;
        bound(model.values.len(), limits.cells, LimitKind::Cells)?;
        let required = self.cells;
        bound(required, limits.cells, LimitKind::Cells)?;
        if scratch.len() < required {
            return Err(Refusal::Storage {
                required,
                available: scratch.len(),
            });
        }
        let budget = table(
            model,
            formula,
            scratch,
            Budget {
                remaining: limits.work,
            },
        )?;
        let (truth, remaining) = classify(model, scratch, formula.nodes.len() - 1, world, budget)?;
        Ok(Judgement {
            query: self,
            truth,
            work: limits.work - remaining.remaining,
        })
    }
}

fn table(
    model: Model<'_>,
    formula: super::Formula<'_>,
    scratch: &mut [bool],
    mut budget: Budget,
) -> Result<Budget, Refusal> {
    let mut node = 0;
    while node < formula.nodes.len() {
        budget = budget.spend()?;
        budget = row(model, formula.nodes[node], node, scratch, budget)?;
        node += 1;
    }
    Ok(budget)
}
