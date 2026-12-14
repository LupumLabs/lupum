use crate::{Error, Limits, Resource};

/// A formula node. Operands are indices into the same slice.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Node {
    /// Truth.
    True,
    /// Atomic proposition by vocabulary index.
    Atom(usize),
    /// Classical negation.
    Not(usize),
    /// Conjunction.
    And(usize, usize),
    /// Some successor under this label satisfies the body.
    Diamond {
        /// Action index.
        label: usize,
        /// Earlier node.
        body: usize,
    },
    /// Dual of diamond. No successor under this label refutes the body.
    Box {
        /// Action index.
        label: usize,
        /// Earlier node.
        body: usize,
    },
}

/// Checked, nonempty expression DAG. The last node is the root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Formula<'a> {
    nodes: &'a [Node],
}

impl<'a> Formula<'a> {
    /// Checks every reference and charges one work unit per supplied node.
    /// Label and atom indices must fit the respective limits. Binding a query
    /// checks that the actual model supplies them.
    pub fn new(nodes: &'a [Node], limits: Limits) -> Result<Self, Error> {
        Resource::Nodes.check(nodes.len(), limits.nodes)?;
        Resource::Work.check(nodes.len(), limits.work)?;
        if nodes.is_empty() {
            return Err(Error::EmptyFormula);
        }
        for (node, &op) in nodes.iter().enumerate() {
            let earlier = |operand| {
                if operand < node {
                    Ok(())
                } else {
                    Err(Error::Operand { node, operand })
                }
            };
            match op {
                Node::True => {}
                Node::Atom(atom) => {
                    Resource::Atoms.check(Resource::Atoms.add(atom, 1)?, limits.atoms)?
                }
                Node::Not(body) => earlier(body)?,
                Node::And(left, right) => {
                    earlier(left)?;
                    earlier(right)?;
                }
                Node::Diamond { label, body } | Node::Box { label, body } => {
                    Resource::Labels.check(Resource::Labels.add(label, 1)?, limits.labels)?;
                    earlier(body)?;
                }
            }
        }
        Ok(Self { nodes })
    }

    /// All supplied nodes in evaluation order.
    #[must_use]
    pub const fn nodes(self) -> &'a [Node] {
        self.nodes
    }
}
