use crate::{Error, Formula, Frame, Limits, Model, Node, Resource};

/// A formula bound to a world, with checked evaluation costs.
#[derive(Clone, Copy, Debug)]
pub struct Query<'a> {
    model: Model<'a>,
    formula: Formula<'a>,
    world: usize,
    cells: usize,
    work: usize,
}

impl<'a> Model<'a> {
    /// Binds all nodes, including unused ones, and preflights evaluation.
    ///
    /// Reserves one unit per node and world pair plus every edge of the
    /// corresponding label for each modal node. This also bounds preflight,
    /// which inspects at most one packed row per pair.
    pub fn query(
        self,
        expression: Formula<'a>,
        world: usize,
        limits: Limits,
    ) -> Result<Query<'a>, Error> {
        self.check(limits)?;
        let system = self.frame();
        if world >= system.worlds() {
            return Err(Error::World(world));
        }
        let nodes = expression.nodes();
        Resource::Nodes.check(nodes.len(), limits.nodes)?;
        let cells = nodes
            .len()
            .checked_mul(system.worlds())
            .ok_or(Error::Overflow(Resource::Cells))?;
        Resource::Cells.check(cells, limits.cells)?;
        Resource::Work.check(cells, limits.work)?;
        let work = charge_nodes(system, self.atoms(), nodes, cells, limits.work)?;
        Ok(Query {
            model: self,
            formula: expression,
            world,
            cells,
            work,
        })
    }
}

fn charge_nodes(
    frame: Frame<'_>,
    atoms: usize,
    nodes: &[Node],
    mut work: usize,
    limit: usize,
) -> Result<usize, Error> {
    let mut index = 0;
    while index < nodes.len() {
        let node = nodes[index];
        match node {
            Node::Atom(atom) => {
                if atom >= atoms {
                    return Err(Error::Atom(atom));
                }
            }
            Node::Diamond { label, .. } | Node::Box { label, .. } => {
                if label >= frame.labels() {
                    return Err(Error::Label(label));
                }
                work = Resource::Work.add(work, frame.label_edges(label))?;
                Resource::Work.check(work, limit)?;
            }
            _ => {}
        }
        index += 1;
    }
    Ok(work)
}

impl Query<'_> {
    /// Number of Boolean scratch cells, one per node and world.
    #[must_use]
    pub const fn required_cells(self) -> usize {
        self.cells
    }

    /// Work charged even if some successor scans short-circuit.
    #[must_use]
    pub const fn required_work(self) -> usize {
        self.work
    }

    /// Evaluates the root at the selected world.
    /// Refusal leaves all scratch intact. Success preserves the unused suffix.
    pub fn evaluate(self, scratch: &mut [bool], limits: Limits) -> Result<bool, Error> {
        Ok(self.evaluate_all(scratch, limits)?[self.world])
    }

    /// Returns the root truth set indexed by world in the caller's storage.
    /// Charges [`Self::required_work`]. All checks precede the first write.
    pub fn evaluate_all(self, scratch: &mut [bool], limits: Limits) -> Result<&[bool], Error> {
        self.model.check(limits)?;
        Resource::Nodes.check(self.formula.nodes().len(), limits.nodes)?;
        Resource::Cells.check(self.cells, limits.cells)?;
        Resource::Work.check(self.work, limits.work)?;
        if scratch.len() < self.cells {
            return Err(Error::Scratch {
                required: self.cells,
                actual: scratch.len(),
            });
        }
        let table = &mut scratch[..self.cells];
        let root = evaluate_nodes(
            self.model.frame(),
            self.model.atoms(),
            self.model.values(),
            self.formula.nodes(),
            table,
        );
        Ok(&table[root..])
    }
}

// Every operand precedes its node, so every read is in a completed row.
fn evaluate_nodes(
    system: Frame<'_>,
    atoms: usize,
    values: &[bool],
    nodes: &[Node],
    table: &mut [bool],
) -> usize {
    let worlds = system.worlds();
    let mut index = 0;
    while index < nodes.len() {
        evaluate_row(system, atoms, values, nodes[index], table, index * worlds);
        index += 1;
    }
    (nodes.len() - 1) * worlds
}

fn evaluate_row(
    system: Frame<'_>,
    atoms: usize,
    values: &[bool],
    node: Node,
    table: &mut [bool],
    base: usize,
) {
    let mut world = 0;
    while world < system.worlds() {
        let value = evaluate_cell(system, atoms, values, node, table, world);
        table[base + world] = value;
        world += 1;
    }
}

fn evaluate_cell(
    system: Frame<'_>,
    atoms: usize,
    values: &[bool],
    node: Node,
    table: &[bool],
    world: usize,
) -> bool {
    let worlds = system.worlds();
    match node {
        Node::True => true,
        Node::Atom(atom) => values[world * atoms + atom],
        Node::Not(body) => !table[body * worlds + world],
        Node::And(left, right) => table[left * worlds + world] && table[right * worlds + world],
        Node::Diamond { label, body } => system.hit(label, world, table, body * worlds, true),
        Node::Box { label, body } => !system.hit(label, world, table, body * worlds, false),
    }
}

// Charon cannot select inherent methods as extraction roots.
#[cfg(feature = "issy")]
#[allow(dead_code)]
fn query_extraction_root<'a>(
    model: Model<'a>,
    formula: Formula<'a>,
    world: usize,
    limits: Limits,
) -> Result<Query<'a>, Error> {
    model.query(formula, world, limits)
}

#[cfg(feature = "issy")]
#[allow(dead_code)]
fn evaluate_extraction_root(
    bound: Query<'_>,
    scratch: &mut [bool],
    limits: Limits,
) -> Result<bool, Error> {
    bound.evaluate(scratch, limits)
}
