use crate::{Error, Limits, Resource};

#[cfg(feature = "issy")]
use issy::bisimulation::Steps;

#[derive(Clone, Copy, Debug)]
enum Relations<'a> {
    Sparse {
        ends: &'a [usize],
        targets: &'a [usize],
    },
    #[cfg(feature = "issy")]
    Packed(&'a [Steps]),
}

/// A finite family of arbitrary relations on the same worlds.
///
/// Each row describes all recorded successors. There is no implicit self-loop,
/// transitive closure or requirement that a world can take a step.
#[derive(Clone, Copy, Debug)]
pub struct Frame<'a> {
    worlds: usize,
    labels: usize,
    edges: usize,
    relations: Relations<'a>,
}

fn dimensions(worlds: usize, labels: usize, limits: Limits) -> Result<usize, Error> {
    Resource::Worlds.check(worlds, limits.worlds)?;
    Resource::Labels.check(labels, limits.labels)?;
    let rows = worlds
        .checked_mul(labels)
        .ok_or(Error::Overflow(Resource::Cells))?;
    Resource::Cells.check(rows, limits.cells)?;
    Ok(rows)
}

impl<'a> Frame<'a> {
    /// Validates a label-major sparse table. Row `label * worlds + source`
    /// starts at the previous end (initially zero) and stops before its own
    /// end. Equal consecutive ends give a dead end for that label.
    ///
    /// Empty frames, empty alphabets, duplicate and unsorted edges are valid.
    /// Charges one work unit per row and target.
    pub fn new(
        worlds: usize,
        labels: usize,
        ends: &'a [usize],
        targets: &'a [usize],
        limits: Limits,
    ) -> Result<Self, Error> {
        let rows = dimensions(worlds, labels, limits)?;
        Resource::Edges.check(targets.len(), limits.edges)?;
        Resource::Work.check(Resource::Work.add(rows, targets.len())?, limits.work)?;
        if ends.len() != rows {
            return Err(Error::Rows {
                expected: rows,
                actual: ends.len(),
            });
        }
        let mut start = 0;
        for (row, &end) in ends.iter().enumerate() {
            if end < start || end > targets.len() {
                return Err(Error::RowEnd { row, end });
            }
            start = end;
        }
        if start != targets.len() {
            return Err(Error::TrailingTargets { start });
        }
        for (edge, &target) in targets.iter().enumerate() {
            if target >= worlds {
                return Err(Error::Target { edge, target });
            }
        }
        Ok(Self {
            worlds,
            labels,
            edges: targets.len(),
            relations: Relations::Sparse { ends, targets },
        })
    }

    /// Borrows Issy's packed tables without copying or widening them.
    /// Charges one work unit per row. Each set bit counts as an edge.
    #[cfg(feature = "issy")]
    pub fn from_steps(steps: &'a [Steps], limits: Limits) -> Result<Self, Error> {
        let worlds = steps.first().ok_or(Error::EmptyAlphabet)?.states();
        let rows = dimensions(worlds, steps.len(), limits)?;
        Resource::Work.check(rows, limits.work)?;
        let mut edges = 0;
        for (label, relation) in steps.iter().enumerate() {
            if worlds != relation.states() {
                return Err(Error::InconsistentStates { label });
            }
            edges = Resource::Edges.add(edges, count_edges(relation))?;
            Resource::Edges.check(edges, limits.edges)?;
        }
        Ok(Self {
            worlds,
            labels: steps.len(),
            edges,
            relations: Relations::Packed(steps),
        })
    }

    /// Number of worlds.
    #[must_use]
    pub const fn worlds(self) -> usize {
        self.worlds
    }

    /// Number of action labels.
    #[must_use]
    pub const fn labels(self) -> usize {
        self.labels
    }

    /// Number of recorded transitions, including duplicates.
    #[must_use]
    pub const fn edges(self) -> usize {
        self.edges
    }

    /// Binds the empty atomic vocabulary.
    #[must_use]
    pub const fn unvalued(self) -> Model<'a> {
        Model {
            frame: self,
            atoms: 0,
            values: &[],
        }
    }

    pub(crate) fn check(self, limits: Limits) -> Result<(), Error> {
        dimensions(self.worlds, self.labels, limits)?;
        Resource::Edges.check(self.edges, limits.edges)
    }

    // Internal callers have already checked the label and source.
    pub(crate) fn label_edges(self, label: usize) -> usize {
        match self.relations {
            Relations::Sparse { ends, .. } => {
                let first = label * self.worlds;
                boundary(ends, first + self.worlds) - boundary(ends, first)
            }
            #[cfg(feature = "issy")]
            Relations::Packed(steps) => count_edges(&steps[label]),
        }
    }

    // Diamond searches for a witness, box for a counterexample.
    pub(crate) fn hit(
        self,
        label: usize,
        source: usize,
        table: &[bool],
        base: usize,
        wanted: bool,
    ) -> bool {
        match self.relations {
            Relations::Sparse { ends, targets } => {
                let row = label * self.worlds + source;
                let mut edge = boundary(ends, row);
                while edge < ends[row] {
                    if table[base + targets[edge]] == wanted {
                        return true;
                    }
                    edge += 1;
                }
                false
            }
            #[cfg(feature = "issy")]
            Relations::Packed(steps) => {
                packed_hit(steps[label].targets(source), table, base, wanted)
            }
        }
    }
}

#[cfg(feature = "issy")]
fn packed_hit(mut mask: u64, table: &[bool], base: usize, wanted: bool) -> bool {
    while mask != 0 {
        if table[base + mask.trailing_zeros() as usize] == wanted {
            return true;
        }
        mask &= mask - 1;
    }
    false
}

fn boundary(ends: &[usize], row: usize) -> usize {
    if row == 0 { 0 } else { ends[row - 1] }
}

#[cfg(feature = "issy")]
fn count_edges(relation: &Steps) -> usize {
    // At most 64 rows of 64 bits.
    let mut total = 0;
    let mut world = 0;
    while world < relation.states() {
        total += relation.targets(world).count_ones() as usize;
        world += 1;
    }
    total
}

/// A frame with arbitrary, world-major atomic truth values.
#[derive(Clone, Copy, Debug)]
pub struct Model<'a> {
    frame: Frame<'a>,
    atoms: usize,
    values: &'a [bool],
}

impl<'a> Model<'a> {
    /// Checks the shape in constant time. The value at `world * atoms + atom`
    /// is independent of values at other worlds.
    pub fn new(
        frame: Frame<'a>,
        atoms: usize,
        values: &'a [bool],
        limits: Limits,
    ) -> Result<Self, Error> {
        let model = Self {
            frame,
            atoms,
            values,
        };
        model.check(limits)?;
        let expected = frame
            .worlds
            .checked_mul(atoms)
            .ok_or(Error::Overflow(Resource::Cells))?;
        if values.len() != expected {
            return Err(Error::Valuation {
                expected,
                actual: values.len(),
            });
        }
        Ok(model)
    }

    /// Underlying labelled relations.
    #[must_use]
    pub const fn frame(self) -> Frame<'a> {
        self.frame
    }

    /// Number of atomic propositions.
    #[must_use]
    pub const fn atoms(self) -> usize {
        self.atoms
    }

    pub(crate) fn check(self, limits: Limits) -> Result<(), Error> {
        self.frame.check(limits)?;
        Resource::Atoms.check(self.atoms, limits.atoms)?;
        Resource::Cells.check(self.values.len(), limits.cells)
    }

    pub(crate) fn values(self) -> &'a [bool] {
        self.values
    }
}
