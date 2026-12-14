//! Complete signature coordinates from one reconstructed observed world.

use super::{DenseRows, DenseSignature, preflight};
use crate::{Budget, LimitKind, Limits, Model, Node, Refusal, bound};

impl<'r, 'm, 'f> DenseRows<'r, 'm, 'f, '_> {
    /// Encode one observed world's profile in the retained signature space.
    ///
    /// Every declared atom precedes the explicit implications in DAG order.
    /// Unused atoms and repeated implications keep their distinct coordinates.
    /// Exactly one unit is charged per atom and per node. Absent worlds return
    /// `None` without spending work. The signature asserts no local law or
    /// realizability; neither the rows nor their backing scratch are mutated.
    ///
    /// # Errors
    /// Input and reconstructed-table cell limits precede world selection.
    /// Insufficient work returns no partial signature.
    pub fn profile(
        self,
        world: usize,
        limits: Limits,
    ) -> Result<Option<DenseSignature<'r, 'm, 'f>>, Refusal> {
        preflight(self.assignment().layout().subject(), limits)?;
        bound(self.values().len(), limits.cells, LimitKind::Cells)?;
        let (signature, _) = self.profile_with_budget(
            world,
            Budget {
                remaining: limits.work,
            },
        )?;
        Ok(signature)
    }

    pub(super) fn profile_with_budget(
        self,
        world: usize,
        budget: Budget,
    ) -> Result<(Option<DenseSignature<'r, 'm, 'f>>, Budget), Refusal> {
        let layout = self.assignment().layout();
        let interpretation = layout.subject().query().model();
        if world >= interpretation.frame().worlds() {
            return Ok((None, budget));
        }
        let (index, budget) = atoms(interpretation, world, budget)?;
        let (index, budget) = implications(self, world, index, budget)?;
        Ok((layout.signature(index), budget))
    }
}

const fn set_bit(index: usize, coordinate: usize, value: bool) -> usize {
    if value {
        index | (1 << coordinate)
    } else {
        index
    }
}

fn atoms(
    interpretation: Model<'_>,
    world: usize,
    mut budget: Budget,
) -> Result<(usize, Budget), Refusal> {
    let mut index = 0;
    let mut atom = 0;
    while atom < interpretation.atoms() {
        budget = budget.spend()?;
        index = set_bit(index, atom, interpretation.value(world, atom));
        atom += 1;
    }
    Ok((index, budget))
}

fn implications(
    rows: DenseRows<'_, '_, '_, '_>,
    world: usize,
    mut index: usize,
    mut budget: Budget,
) -> Result<(usize, Budget), Refusal> {
    let question = rows.assignment().layout().subject().query();
    let dag = question.formula();
    let worlds = question.model().frame().worlds();
    let mut coordinate = dag.atoms();
    let mut node = 0;
    while node < dag.nodes().len() {
        budget = budget.spend()?;
        if let Node::Imp(_, _) = dag.nodes()[node] {
            index = set_bit(index, coordinate, rows.values()[node * worlds + world]);
            coordinate += 1;
        }
        node += 1;
    }
    Ok((index, budget))
}
