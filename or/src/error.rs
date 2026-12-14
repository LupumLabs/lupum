use core::fmt;

/// Inclusive, per-call bounds. Work counts are deterministic, independent of truth.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Worlds in a frame.
    pub worlds: usize,
    /// Size of the action alphabet.
    pub labels: usize,
    /// Size of the atomic vocabulary.
    pub atoms: usize,
    /// Recorded transitions, counting duplicates.
    pub edges: usize,
    /// Supplied formula nodes, including unused nodes.
    pub nodes: usize,
    /// Entries per row directory, valuation or evaluation buffer, separately.
    pub cells: usize,
    /// Charged work as specified by each operation.
    pub work: usize,
}

/// The quantity that would exceed a bound.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Resource {
    /// World identities.
    Worlds,
    /// Action labels.
    Labels,
    /// Atomic propositions.
    Atoms,
    /// Transitions.
    Edges,
    /// Formula nodes.
    Nodes,
    /// Table entries.
    Cells,
    /// Charged operations.
    Work,
}

impl Resource {
    pub(crate) fn check(self, required: usize, limit: usize) -> Result<(), Error> {
        if required > limit {
            Err(Error::Limit {
                resource: self,
                required,
                limit,
            })
        } else {
            Ok(())
        }
    }

    pub(crate) fn add(self, a: usize, b: usize) -> Result<usize, Error> {
        a.checked_add(b).ok_or(Error::Overflow(self))
    }
}

/// Malformed input, an incompatible query, or a resource refusal.
/// No error establishes truth or falsity.
/// Optional integrations may add variants through Cargo feature unification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// An inclusive bound was exceeded.
    Limit {
        /// Bounded quantity.
        resource: Resource,
        /// Amount requested.
        required: usize,
        /// Caller allowance.
        limit: usize,
    },
    /// The quantity cannot be represented by a machine word.
    Overflow(Resource),
    /// The row directory must have one end per label and world.
    Rows {
        /// Expected length.
        expected: usize,
        /// Supplied length.
        actual: usize,
    },
    /// A row end runs backwards or past the target slice.
    RowEnd {
        /// Label-major row index.
        row: usize,
        /// Supplied exclusive end.
        end: usize,
    },
    /// Some targets have no row.
    TrailingTargets {
        /// First unassigned target index.
        start: usize,
    },
    /// A transition leaves the frame.
    Target {
        /// Position in the target slice.
        edge: usize,
        /// Supplied destination.
        target: usize,
    },
    /// An Issy table has no label from which to infer the world count.
    #[cfg(feature = "issy")]
    EmptyAlphabet,
    /// An Issy relation has a different state count from the first.
    #[cfg(feature = "issy")]
    InconsistentStates {
        /// First inconsistent label.
        label: usize,
    },
    /// Atomic truth values must cover every world and atom exactly once.
    Valuation {
        /// Expected length.
        expected: usize,
        /// Supplied length.
        actual: usize,
    },
    /// A formula needs a root.
    EmptyFormula,
    /// An operand does not precede its user.
    Operand {
        /// Node containing the reference.
        node: usize,
        /// Invalid reference.
        operand: usize,
    },
    /// The selected world is outside the frame.
    World(usize),
    /// The model has no such atom.
    Atom(usize),
    /// The frame has no such label.
    Label(usize),
    /// Evaluation needs a larger scratch prefix.
    Scratch {
        /// Required length.
        required: usize,
        /// Supplied length.
        actual: usize,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Limit {
                resource,
                required,
                limit,
            } => write!(f, "{resource:?} requires {required}, limit is {limit}"),
            Self::Overflow(resource) => write!(f, "{resource:?} exceeds usize"),
            Self::Rows { expected, actual } => {
                write!(f, "expected {expected} row ends, got {actual}")
            }
            Self::RowEnd { row, end } => write!(f, "invalid end {end} for row {row}"),
            Self::TrailingTargets { start } => write!(f, "unassigned targets starting at {start}"),
            Self::Target { edge, target } => write!(f, "edge {edge} names unknown world {target}"),
            #[cfg(feature = "issy")]
            Self::EmptyAlphabet => f.write_str("expected at least one Issy relation"),
            #[cfg(feature = "issy")]
            Self::InconsistentStates { label } => write!(f, "state count differs at label {label}"),
            Self::Valuation { expected, actual } => {
                write!(f, "expected {expected} truth values, got {actual}")
            }
            Self::EmptyFormula => f.write_str("formula has no root"),
            Self::Operand { node, operand } => {
                write!(f, "operand {operand} must precede node {node}")
            }
            Self::World(world) => write!(f, "unknown world {world}"),
            Self::Atom(atom) => write!(f, "unknown atom {atom}"),
            Self::Label(label) => write!(f, "unknown label {label}"),
            Self::Scratch { required, actual } => {
                write!(f, "need {required} scratch cells, got {actual}")
            }
        }
    }
}

impl core::error::Error for Error {}
