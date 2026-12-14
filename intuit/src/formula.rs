//! Acyclic expression storage with no recursive ownership or evaluation.

use super::{Budget, Error, LimitKind, Limits, Rejection, bound};

/// One candidate formula node. Operands are positions in the supplied slice.
///
/// [`Formula::new`] establishes that each operand precedes its user and each
/// atom belongs to the declared vocabulary. The final node is the root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Node {
    /// Atomic proposition at the given vocabulary position.
    Atom(usize),
    /// Falsehood.
    Bottom,
    /// Truth, interpreted as bottom implying bottom.
    Top,
    /// Conjunction of two earlier nodes.
    And(usize, usize),
    /// Disjunction of two earlier nodes.
    Or(usize, usize),
    /// Intuitionistic implication between two earlier nodes.
    Imp(usize, usize),
}

/// Validated formula storage. Negation is implication into [`Node::Bottom`].
#[derive(Clone, Copy, Debug)]
pub struct Formula<'a> {
    pub(super) atoms: usize,
    pub(super) nodes: &'a [Node],
}

impl<'a> Formula<'a> {
    /// Validate every node, including nodes unused by the final root.
    ///
    /// # Errors
    /// Rejects empty storage, forward/cyclic references, and unknown atoms.
    /// Refuses exceeded vocabulary, node, or work limits.
    pub fn new(atoms: usize, nodes: &'a [Node], limits: Limits) -> Result<Self, Error> {
        bound(atoms, limits.atoms, LimitKind::Atoms)?;
        bound(nodes.len(), limits.nodes, LimitKind::Nodes)?;
        if nodes.is_empty() {
            return Err(Error::Rejected(Rejection::EmptyFormula));
        }
        Self::check(
            atoms,
            nodes,
            Budget {
                remaining: limits.work,
            },
        )?;
        Ok(Self { atoms, nodes })
    }

    fn check(atoms: usize, nodes: &[Node], mut budget: Budget) -> Result<(), Error> {
        let mut node = 0;
        while node < nodes.len() {
            budget = budget.spend()?;
            Self::check_node(atoms, nodes[node], node)?;
            node += 1;
        }
        Ok(())
    }

    fn check_node(atoms: usize, entry: Node, node: usize) -> Result<(), Error> {
        match entry {
            Node::Atom(atom) => {
                if atom >= atoms {
                    return Err(Error::Rejected(Rejection::Atom { node, atom }));
                }
            }
            Node::Bottom | Node::Top => {}
            Node::And(left, right) | Node::Or(left, right) | Node::Imp(left, right) => {
                Self::operand(node, left)?;
                Self::operand(node, right)?;
            }
        }
        Ok(())
    }

    const fn operand(node: usize, operand: usize) -> Result<(), Error> {
        if operand >= node {
            return Err(Error::Rejected(Rejection::Operand { node, operand }));
        }
        Ok(())
    }

    /// The validated nodes, ending with the root.
    #[must_use]
    pub const fn nodes(self) -> &'a [Node] {
        self.nodes
    }

    /// Declared vocabulary size, shared by all model interpretations.
    #[must_use]
    pub const fn atoms(self) -> usize {
        self.atoms
    }
}
