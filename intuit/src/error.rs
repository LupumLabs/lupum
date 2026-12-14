//! Structural rejection and resource refusal are separate outcomes.

/// Inclusive bounds for one construction or evaluation call.
///
/// `cells` bounds each model matrix, row-slot table, evaluation prefix, CNF
/// output, CNF variable range, and dense certificate table separately.
/// Borrowed inputs may occupy more caller memory.
/// Operations define their work charges, including loop iterations with no
/// semantic effect.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Maximum worlds in a frame or evaluated model.
    pub worlds: usize,
    /// Maximum declared atomic vocabulary size.
    pub atoms: usize,
    /// Maximum formula nodes, including unused nodes.
    pub nodes: usize,
    /// Maximum cells in each bounded storage prefix or CNF variable range.
    pub cells: usize,
    /// Maximum charged operations in this call.
    pub work: usize,
}

/// The resource counted by an operation's limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LimitKind {
    /// World identities.
    Worlds,
    /// Atomic vocabulary slots.
    Atoms,
    /// Formula nodes.
    Nodes,
    /// Storage cells or CNF variable positions.
    Cells,
    /// Charged operations.
    Work,
}

/// Matrix whose shape does not match its declared dimensions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Matrix {
    /// World-by-world accessibility in row-major order.
    Accessibility,
    /// World-by-atom valuation in row-major order.
    Valuation,
}

/// A malformed presentation or incompatible query.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rejection {
    /// A matrix has the wrong number of cells.
    Shape {
        /// Offending matrix.
        matrix: Matrix,
        /// Required cell count.
        expected: usize,
        /// Supplied cell count.
        actual: usize,
    },
    /// A world cannot access itself.
    Reflexivity {
        /// Offending world.
        world: usize,
    },
    /// Two accessible steps lack their composite.
    Transitivity {
        /// First world.
        source: usize,
        /// Intermediate world.
        via: usize,
        /// Final world.
        target: usize,
    },
    /// An atom becomes false at an accessible world.
    Persistence {
        /// Offending atom.
        atom: usize,
        /// World forcing the atom.
        source: usize,
        /// Accessible world where the atom is absent.
        target: usize,
    },
    /// A formula needs a final root node.
    EmptyFormula,
    /// An operand does not precede its user.
    Operand {
        /// User node.
        node: usize,
        /// Invalid operand position.
        operand: usize,
    },
    /// An atom lies outside the formula's declared vocabulary.
    Atom {
        /// Offending node.
        node: usize,
        /// Invalid atom position.
        atom: usize,
    },
    /// Subjects declare different positional vocabularies.
    Vocabulary,
    /// The selected world lies outside the model.
    World {
        /// Invalid world position.
        world: usize,
    },
    /// A row end decreases or exceeds the supplied slot table.
    RowEnd {
        /// Offending world.
        world: usize,
        /// End of the previous row, or zero for the first row.
        start: usize,
        /// Supplied exclusive end.
        end: usize,
        /// Supplied slot count.
        slots: usize,
    },
    /// The final row leaves slots outside the partition.
    RowTail {
        /// End of the final row, or zero for no rows.
        end: usize,
        /// Supplied slot count.
        slots: usize,
    },
    /// A recorded step targets a world outside the row carrier.
    SlotTarget {
        /// Offending position in the flat slot table.
        slot: usize,
        /// Invalid target world.
        target: usize,
    },
    /// The embedding must name one candidate world for each observed world.
    EmbeddingLength {
        /// Number of observed worlds.
        expected: usize,
        /// Supplied mapping length.
        actual: usize,
    },
    /// An observed world maps outside the candidate carrier.
    EmbeddingTarget {
        /// Observed world.
        world: usize,
        /// Invalid candidate world.
        target: usize,
    },
    /// Distinct observed identities map to the same candidate world.
    EmbeddingAlias {
        /// Earlier observed world.
        first: usize,
        /// Later observed world.
        second: usize,
    },
    /// A candidate changes an observed atom's truth value.
    AtomAgreement {
        /// Observed world.
        world: usize,
        /// Atom position in the shared vocabulary.
        atom: usize,
    },
    /// A recorded immediate edge is missing from the candidate.
    MissingStep {
        /// Observed source world.
        source: usize,
        /// Observed target world.
        target: usize,
    },
    /// A candidate adds an immediate edge at an observed closed row.
    ClosedStep {
        /// Observed source world.
        world: usize,
        /// Additional candidate target world.
        target: usize,
    },
}

/// An operation could not finish within its resource envelope.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum Refusal {
    /// A declared inclusive limit was exceeded.
    #[error("resource limit exceeded: {0}")]
    Budget(LimitKind),
    /// A required dimension or work count does not fit in `usize`.
    #[error("required cell count overflows usize")]
    Overflow,
    /// Caller-provided storage is too short.
    #[error("storage requires {required} cells; {available} supplied")]
    Storage {
        /// Required prefix length.
        required: usize,
        /// Supplied slice length.
        available: usize,
    },
}

/// Logical answers are returned only after successful validation and evaluation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum Error {
    /// A concrete structural invariant failed.
    #[error("invalid intuitionistic presentation or query: {0}")]
    Rejected(Rejection),
    /// Insufficient resources establish no logical result.
    #[error("intuitionistic operation refused: {0}")]
    Refused(Refusal),
}

impl From<Refusal> for Error {
    fn from(refusal: Refusal) -> Self {
        Self::Refused(refusal)
    }
}

impl From<Rejection> for Error {
    fn from(rejection: Rejection) -> Self {
        Self::Rejected(rejection)
    }
}

pub const fn bound(actual: usize, maximum: usize, resource: LimitKind) -> Result<(), Refusal> {
    if actual > maximum {
        return Err(Refusal::Budget(resource));
    }
    Ok(())
}

pub fn product(left: usize, right: usize, maximum: usize) -> Result<usize, Refusal> {
    let Some(cells) = left.checked_mul(right) else {
        return Err(Refusal::Overflow);
    };
    bound(cells, maximum, LimitKind::Cells)?;
    Ok(cells)
}

pub const fn shape(matrix: Matrix, expected: usize, actual: usize) -> Result<(), Rejection> {
    if actual != expected {
        return Err(Rejection::Shape {
            matrix,
            expected,
            actual,
        });
    }
    Ok(())
}

pub struct Budget {
    pub remaining: usize,
}

impl Budget {
    pub const fn spend(mut self) -> Result<Self, Refusal> {
        if self.remaining == 0 {
            return Err(Refusal::Budget(LimitKind::Work));
        }
        self.remaining -= 1;
        Ok(self)
    }
}

// Appended after the extracted declarations so their source lines stay fixed.

impl core::fmt::Display for LimitKind {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Worlds => "worlds",
            Self::Atoms => "atoms",
            Self::Nodes => "formula nodes",
            Self::Cells => "storage cells",
            Self::Work => "work",
        })
    }
}

impl core::fmt::Display for Matrix {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Accessibility => "accessibility",
            Self::Valuation => "valuation",
        })
    }
}

impl core::fmt::Display for Rejection {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            Self::Shape {
                matrix,
                expected,
                actual,
            } => write!(f, "{matrix} matrix has {actual} cells, expected {expected}"),
            Self::Reflexivity { world } => write!(f, "world {world} cannot access itself"),
            Self::Transitivity {
                source,
                via,
                target,
            } => write!(
                f,
                "world {source} accesses {via} and {via} accesses {target}, but {source} does not access {target}"
            ),
            Self::Persistence {
                atom,
                source,
                target,
            } => write!(
                f,
                "atom {atom} holds at world {source} but not at accessible world {target}"
            ),
            Self::EmptyFormula => f.write_str("formula has no root node"),
            Self::Operand { node, operand } => {
                write!(
                    f,
                    "node {node} uses operand {operand}, which does not precede it"
                )
            }
            Self::Atom { node, atom } => {
                write!(f, "node {node} names atom {atom} outside the vocabulary")
            }
            Self::Vocabulary => f.write_str("subjects declare different vocabularies"),
            Self::World { world } => write!(f, "world {world} is outside the model"),
            Self::RowEnd {
                world,
                start,
                end,
                slots,
            } => write!(
                f,
                "row {world} ends at {end}, before its start {start} or beyond {slots} slots"
            ),
            Self::RowTail { end, slots } => {
                write!(
                    f,
                    "rows end at {end}, leaving slots up to {slots} unassigned"
                )
            }
            Self::SlotTarget { slot, target } => {
                write!(f, "slot {slot} targets world {target}, outside the rows")
            }
            Self::EmbeddingLength { expected, actual } => {
                write!(f, "embedding names {actual} worlds, expected {expected}")
            }
            Self::EmbeddingTarget { world, target } => write!(
                f,
                "observed world {world} maps to candidate world {target}, outside the candidate"
            ),
            Self::EmbeddingAlias { first, second } => write!(
                f,
                "observed worlds {first} and {second} map to the same candidate world"
            ),
            Self::AtomAgreement { world, atom } => {
                write!(f, "candidate changes atom {atom} at observed world {world}")
            }
            Self::MissingStep { source, target } => write!(
                f,
                "candidate lacks the recorded step from world {source} to {target}"
            ),
            Self::ClosedStep { world, target } => write!(
                f,
                "candidate adds a step from closed world {world} to {target}"
            ),
        }
    }
}
