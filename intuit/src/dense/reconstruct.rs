//! Observed formula rows reconstructed from one pending-world assignment.

use super::{DenseAssignment, access::bit, preflight};
use crate::{Budget, LimitKind, Limits, Node, Refusal, bound};

/// Complete reconstructed rows retaining the exact pending-world assignment.
///
/// Arbitrary assignments need not satisfy local laws or describe a completion.
/// The borrowed table cannot change while this view remains live.
///
/// ```compile_fail
/// use intuit::{DenseAssignment, Limits};
/// fn overwrite(assignment: DenseAssignment<'_, '_, '_>, scratch: &mut [bool], limits: Limits) {
///     let rows = assignment.reconstruct(scratch, limits).unwrap();
///     scratch[0] = false;
///     let _ = rows.values();
/// }
/// ```
#[derive(Clone, Copy, Debug)]
pub struct DenseRows<'r, 'm, 'f, 's> {
    assignment: DenseAssignment<'r, 'm, 'f>,
    values: &'s [bool],
    work: usize,
}

impl<'r, 'm, 'f, 's> DenseRows<'r, 'm, 'f, 's> {
    /// The complete pending-world word and its retained subject.
    #[must_use]
    pub const fn assignment(self) -> DenseAssignment<'r, 'm, 'f> {
        self.assignment
    }

    /// The initialized node-major prefix, including unused and repeated nodes.
    #[must_use]
    pub const fn values(self) -> &'s [bool] {
        self.values
    }

    /// Charged node, world-cell and exhausted-implication future visits.
    #[must_use]
    pub const fn work(self) -> usize {
        self.work
    }

    /// Read raw world and node coordinates, returning `None` outside the table.
    #[must_use]
    pub const fn value(self, world: usize, node: usize) -> Option<bool> {
        let question = self.assignment.layout().subject().query();
        let worlds = question.model().frame().worlds();
        if world < worlds && node < question.formula().nodes().len() {
            Some(self.values[node * worlds + world])
        } else {
            None
        }
    }
}

impl<'r, 'm, 'f> DenseAssignment<'r, 'm, 'f> {
    /// Reconstruct every observed formula row into caller-owned scratch.
    ///
    /// Pending implications use their assigned bits. Exhausted implications
    /// check known counterexamples and reachable pending bits. Atoms retain
    /// the observation's values; other nodes use completed earlier operands.
    /// Exactly one unit is charged per node, world-cell and exhausted
    /// implication's future visit. Future scans always visit every world.
    /// This establishes no local law, realizability or root conclusion.
    ///
    /// # Errors
    /// Input and table-cell limits precede storage and work. Short storage
    /// leaves all scratch unchanged. Work refusal can leave a completed cell
    /// prefix but returns no view. Excess scratch is always untouched.
    pub fn reconstruct<'s>(
        self,
        scratch: &'s mut [bool],
        limits: Limits,
    ) -> Result<DenseRows<'r, 'm, 'f, 's>, Refusal> {
        let subject = self.layout().subject();
        preflight(subject, limits)?;
        bound(
            subject.query().required_cells(),
            limits.cells,
            LimitKind::Cells,
        )?;
        let (rows, _) = self.reconstruct_with_budget(
            scratch,
            Budget {
                remaining: limits.work,
            },
        )?;
        Ok(rows)
    }

    pub(super) fn reconstruct_with_budget<'s>(
        self,
        scratch: &'s mut [bool],
        budget: Budget,
    ) -> Result<(DenseRows<'r, 'm, 'f, 's>, Budget), Refusal> {
        let required = self.layout().subject().query().required_cells();
        if scratch.len() < required {
            return Err(Refusal::Storage {
                required,
                available: scratch.len(),
            });
        }
        let initial = budget.remaining;
        let rest = table(self, scratch, budget)?;
        Ok((
            DenseRows {
                assignment: self,
                values: &scratch[..required],
                work: initial - rest.remaining,
            },
            rest,
        ))
    }
}

const fn pending_value(
    assignment: DenseAssignment<'_, '_, '_>,
    pending: usize,
    ordinal: usize,
) -> bool {
    bit(
        assignment.index(),
        pending * assignment.layout().implications() + ordinal,
    )
}

fn exhausted_implication(
    assignment: DenseAssignment<'_, '_, '_>,
    ordinal: usize,
    world: usize,
    left: usize,
    right: usize,
    values: &[bool],
    mut budget: Budget,
) -> Result<(bool, Budget), Refusal> {
    let observation = assignment.layout().subject().observation();
    let closure = observation.reachability();
    let relation = closure.frame();
    let headers = closure.rows().prefixes();
    let worlds = relation.worlds();
    let mut valid = true;
    let mut pending = 0;
    let mut future = 0;
    while future < worlds {
        budget = budget.spend()?;
        let open = !headers[future].exhausted;
        let boundary = !open || pending_value(assignment, pending, ordinal);
        if relation.relates(world, future)
            && ((values[left * worlds + future] && !values[right * worlds + future]) || !boundary)
        {
            valid = false;
        }
        if open {
            pending += 1;
        }
        future += 1;
    }
    Ok((valid, budget))
}

fn row(
    assignment: DenseAssignment<'_, '_, '_>,
    node: Node,
    position: usize,
    ordinal: usize,
    values: &mut [bool],
    mut budget: Budget,
) -> Result<Budget, Refusal> {
    let subject = assignment.layout().subject();
    let interpretation = subject.query().model();
    let headers = subject.observation().reachability().rows().prefixes();
    let worlds = interpretation.frame().worlds();
    let mut pending = 0;
    let mut world = 0;
    while world < worlds {
        budget = budget.spend()?;
        let open = !headers[world].exhausted;
        let value = match node {
            Node::Atom(atom) => interpretation.value(world, atom),
            Node::Bottom => false,
            Node::Top => true,
            Node::And(left, right) => {
                values[left * worlds + world] && values[right * worlds + world]
            }
            Node::Or(left, right) => {
                values[left * worlds + world] || values[right * worlds + world]
            }
            Node::Imp(left, right) => {
                if open {
                    pending_value(assignment, pending, ordinal)
                } else {
                    let (value, rest) = exhausted_implication(
                        assignment, ordinal, world, left, right, values, budget,
                    )?;
                    budget = rest;
                    value
                }
            }
        };
        values[position * worlds + world] = value;
        if open {
            pending += 1;
        }
        world += 1;
    }
    Ok(budget)
}

fn table(
    assignment: DenseAssignment<'_, '_, '_>,
    values: &mut [bool],
    mut budget: Budget,
) -> Result<Budget, Refusal> {
    let nodes = assignment.layout().subject().query().formula().nodes();
    let mut ordinal = 0;
    let mut position = 0;
    while position < nodes.len() {
        budget = budget.spend()?;
        let node = nodes[position];
        budget = row(assignment, node, position, ordinal, values, budget)?;
        if let Node::Imp(_, _) = node {
            ordinal += 1;
        }
        position += 1;
    }
    Ok(budget)
}
