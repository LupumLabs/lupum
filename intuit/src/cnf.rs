//! Bounded classical CNF compilation of validated formula DAGs.

use crate::{Formula, LimitKind, Limits, Node, Refusal, bound};

/// A signed, zero-based variable index. CNF tables bound every index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Literal {
    /// The variable is true.
    Positive(usize),
    /// The variable is false.
    Negative(usize),
}

/// Exact dimensions and complete encoding work, including its sizing scan.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CnfLayout {
    variables: usize,
    clauses: usize,
    literals: usize,
    work: usize,
}

/// The caller-owned output whose capacity is insufficient.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CnfBuffer {
    /// Exclusive ends partitioning the flat literals into clauses.
    Ends,
    /// Signed variable occurrences.
    Literals,
}

/// Encoding failed before modifying either output buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum EncodingError {
    /// Arithmetic, dimension, or work capacity is insufficient.
    #[error("CNF encoding refused: {0}")]
    Refused(Refusal),
    /// A named output is too short.
    #[error("{buffer:?} storage requires {required} cells; {available} supplied")]
    Storage {
        /// Insufficient output.
        buffer: CnfBuffer,
        /// Required prefix length.
        required: usize,
        /// Supplied slice length.
        available: usize,
    },
}

impl From<Refusal> for EncodingError {
    fn from(refusal: Refusal) -> Self {
        Self::Refused(refusal)
    }
}

/// Classical gate clauses and the asserted final root for one exact formula.
///
/// Atoms occupy `0..formula.atoms()`; instruction `i` uses variable
/// `formula.atoms() + i`. Shared operands retain the same variable. The final
/// clause asserts the root. Every clause has one to three literals; ends strictly
/// increase to the literal count, and every variable is below `variables()`.
/// These tables grant no intuitionistic judgement or
/// universal result; frontier assumptions and proof checking remain separate.
#[derive(Clone, Copy, Debug)]
pub struct Cnf<'f, 'b> {
    formula: Formula<'f>,
    ends: &'b [usize],
    literals: &'b [Literal],
    variables: usize,
    work: usize,
}

#[derive(Clone, Copy)]
enum Clause {
    Unit(Literal),
    Binary(Literal, Literal),
    Ternary(Literal, Literal, Literal),
}

#[derive(Clone, Copy)]
struct Cursor {
    clause: usize,
    literal: usize,
}

struct Size {
    clauses: usize,
    literals: usize,
}

impl Literal {
    /// Zero-based variable index, independent of polarity.
    #[must_use]
    pub const fn variable(self) -> usize {
        match self {
            Self::Positive(variable) | Self::Negative(variable) => variable,
        }
    }
}

impl CnfLayout {
    /// Original atoms plus one auxiliary variable per instruction.
    #[must_use]
    pub const fn variables(self) -> usize {
        self.variables
    }

    /// Required exclusive clause ends, including the root assertion.
    #[must_use]
    pub const fn clauses(self) -> usize {
        self.clauses
    }

    /// Required literal occurrences, including the root assertion.
    #[must_use]
    pub const fn literals(self) -> usize {
        self.literals
    }

    /// Two visits per node plus one charge per written end and literal.
    #[must_use]
    pub const fn work(self) -> usize {
        self.work
    }
}

impl<'f> Formula<'f> {
    /// Scan exact CNF dimensions without modifying caller storage.
    ///
    /// The scan charges one unit per formula node. [`CnfLayout::work`] reports
    /// the full cost of [`Self::encode_cnf`], which repeats its own sizing scan.
    /// Layout success alone does not admit that full encoding work.
    /// `cells` bounds variables, ends, and literals separately. `worlds` is unused.
    ///
    /// # Errors
    /// Refuses dimension limits, insufficient scan work, or unrepresentable
    /// variables, output lengths, or complete encoding work.
    pub fn cnf_layout(self, limits: Limits) -> Result<CnfLayout, Refusal> {
        bound(self.atoms, limits.atoms, LimitKind::Atoms)?;
        bound(self.nodes.len(), limits.nodes, LimitKind::Nodes)?;
        bound(self.nodes.len(), limits.work, LimitKind::Work)?;
        let layout = dimensions(self.atoms, self.nodes)?;
        bound(layout.variables, limits.cells, LimitKind::Cells)?;
        bound(layout.clauses, limits.cells, LimitKind::Cells)?;
        bound(layout.literals, limits.cells, LimitKind::Cells)?;
        Ok(layout)
    }

    /// Encode classical gate definitions and assert the final root.
    ///
    /// The validated formula is nonempty and its operands precede their users.
    ///
    /// Admission covers all arithmetic, dimensions, outputs, and work before
    /// mutation. Every error preserves both buffers. Success borrows only the
    /// written prefixes and preserves excess storage. Duplicate operands and
    /// literal occurrences are retained.
    ///
    /// # Errors
    /// Has [`Self::cnf_layout`]'s refusal contract, then requires the complete
    /// encoding work and both exact output capacities.
    pub fn encode_cnf<'b>(
        self,
        ends: &'b mut [usize],
        literals: &'b mut [Literal],
        limits: Limits,
    ) -> Result<Cnf<'f, 'b>, EncodingError> {
        let layout = self.cnf_layout(limits)?;
        admit(layout, ends.len(), literals.len(), limits.work)?;
        write(self, ends, literals);
        Ok(Cnf {
            formula: self,
            ends: &ends[..layout.clauses],
            literals: &literals[..layout.literals],
            variables: layout.variables,
            work: layout.work,
        })
    }
}

const fn add(left: usize, right: usize) -> Result<usize, Refusal> {
    let Some(total) = left.checked_add(right) else {
        return Err(Refusal::Overflow);
    };
    Ok(total)
}

const fn size(node: Node) -> Size {
    match node {
        Node::Atom(_) => Size {
            clauses: 2,
            literals: 4,
        },
        Node::Bottom | Node::Top => Size {
            clauses: 1,
            literals: 1,
        },
        Node::And(_, _) | Node::Or(_, _) | Node::Imp(_, _) => Size {
            clauses: 3,
            literals: 7,
        },
    }
}

fn counts(nodes: &[Node]) -> Result<Size, Refusal> {
    let mut clauses = 1;
    let mut literals = 1;
    let mut position = 0;
    while position < nodes.len() {
        let added = size(nodes[position]);
        clauses = add(clauses, added.clauses)?;
        literals = add(literals, added.literals)?;
        position += 1;
    }
    Ok(Size { clauses, literals })
}

fn dimensions(atoms: usize, nodes: &[Node]) -> Result<CnfLayout, Refusal> {
    let variables = add(atoms, nodes.len())?;
    let counted = counts(nodes)?;
    let visits = add(nodes.len(), nodes.len())?;
    let work = add(add(visits, counted.clauses)?, counted.literals)?;
    Ok(CnfLayout {
        variables,
        clauses: counted.clauses,
        literals: counted.literals,
        work,
    })
}

const fn storage(
    required: usize,
    available: usize,
    buffer: CnfBuffer,
) -> Result<(), EncodingError> {
    if available < required {
        return Err(EncodingError::Storage {
            buffer,
            required,
            available,
        });
    }
    Ok(())
}

fn admit(
    layout: CnfLayout,
    ends: usize,
    literals: usize,
    work: usize,
) -> Result<(), EncodingError> {
    bound(layout.work, work, LimitKind::Work)?;
    storage(layout.clauses, ends, CnfBuffer::Ends)?;
    storage(layout.literals, literals, CnfBuffer::Literals)
}

const fn write_clause(
    clause: Clause,
    cursor: Cursor,
    ends: &mut [usize],
    literals: &mut [Literal],
) -> Cursor {
    let end = match clause {
        Clause::Unit(a) => {
            literals[cursor.literal] = a;
            cursor.literal + 1
        }
        Clause::Binary(a, b) => {
            literals[cursor.literal] = a;
            literals[cursor.literal + 1] = b;
            cursor.literal + 2
        }
        Clause::Ternary(a, b, c) => {
            literals[cursor.literal] = a;
            literals[cursor.literal + 1] = b;
            literals[cursor.literal + 2] = c;
            cursor.literal + 3
        }
    };
    ends[cursor.clause] = end;
    Cursor {
        clause: cursor.clause + 1,
        literal: end,
    }
}

const fn write_node(
    node: Node,
    position: usize,
    atoms: usize,
    cursor: Cursor,
    ends: &mut [usize],
    literals: &mut [Literal],
) -> Cursor {
    use Clause::{Binary, Ternary, Unit};
    use Literal::{Negative as N, Positive as P};

    let output = atoms + position;
    match node {
        Node::Atom(atom) => {
            let next = write_clause(Binary(N(output), P(atom)), cursor, ends, literals);
            write_clause(Binary(P(output), N(atom)), next, ends, literals)
        }
        Node::Bottom => write_clause(Unit(N(output)), cursor, ends, literals),
        Node::Top => write_clause(Unit(P(output)), cursor, ends, literals),
        Node::And(left, right) => {
            let a = atoms + left;
            let b = atoms + right;
            let next = write_clause(Binary(N(output), P(a)), cursor, ends, literals);
            let next = write_clause(Binary(N(output), P(b)), next, ends, literals);
            write_clause(Ternary(P(output), N(a), N(b)), next, ends, literals)
        }
        Node::Or(left, right) => {
            let a = atoms + left;
            let b = atoms + right;
            let next = write_clause(Binary(P(output), N(a)), cursor, ends, literals);
            let next = write_clause(Binary(P(output), N(b)), next, ends, literals);
            write_clause(Ternary(N(output), P(a), P(b)), next, ends, literals)
        }
        Node::Imp(left, right) => {
            let a = atoms + left;
            let b = atoms + right;
            let next = write_clause(Binary(P(output), P(a)), cursor, ends, literals);
            let next = write_clause(Binary(P(output), N(b)), next, ends, literals);
            write_clause(Ternary(N(output), N(a), P(b)), next, ends, literals)
        }
    }
}

const fn write(formula: Formula<'_>, ends: &mut [usize], literals: &mut [Literal]) {
    let mut cursor = Cursor {
        clause: 0,
        literal: 0,
    };
    let mut position = 0;
    while position < formula.nodes.len() {
        cursor = write_node(
            formula.nodes[position],
            position,
            formula.atoms,
            cursor,
            ends,
            literals,
        );
        position += 1;
    }
    let root = formula.atoms + (formula.nodes.len() - 1);
    let _ = write_clause(
        Clause::Unit(Literal::Positive(root)),
        cursor,
        ends,
        literals,
    );
}

impl<'f, 'b> Cnf<'f, 'b> {
    /// The exact validated formula whose classical root is asserted.
    #[must_use]
    pub const fn formula(self) -> Formula<'f> {
        self.formula
    }

    /// Exclusive ends partitioning every returned literal occurrence.
    #[must_use]
    pub const fn ends(self) -> &'b [usize] {
        self.ends
    }

    /// Signed variable occurrences in clause order.
    #[must_use]
    pub const fn literals(self) -> &'b [Literal] {
        self.literals
    }

    /// Number of original and auxiliary variables.
    #[must_use]
    pub const fn variables(self) -> usize {
        self.variables
    }

    /// Complete encoding work, including admission's sizing scan.
    #[must_use]
    pub const fn work(self) -> usize {
        self.work
    }
}

#[cfg(test)]
mod tests;
