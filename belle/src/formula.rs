use alloc::{boxed::Box, string::String};
use core::fmt;

/// Maximum ASCII identifier length.
pub const MAX_ATOM_BYTES: usize = 64;
/// Maximum tree depth, counting an atom as one.
pub const MAX_DEPTH: usize = 32;
/// Maximum expanded tree size, counting every atom and implication.
pub const MAX_NODES: usize = 255;

/// A refused formula resource budget.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FormulaLimit {
    /// The expanded tree would exceed [`MAX_NODES`].
    Nodes,
    /// The tree would exceed [`MAX_DEPTH`].
    Depth,
}

impl fmt::Display for FormulaLimit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Nodes => "formula node limit exceeded",
            Self::Depth => "formula depth limit exceeded",
        })
    }
}

impl core::error::Error for FormulaLimit {}

#[derive(Debug)]
enum Node {
    Atom(String),
    Implication(Box<Formula>, Box<Formula>),
}

pub(crate) enum ApplicationError {
    NotImplication,
    PremiseMismatch,
}

/// Immutable, bounded proposition syntax, distinct from proof evidence.
///
/// Equality is structural and case-sensitive. Display emits fully parenthesized
/// syntax that [`Formula::parse`] accepts, including at the resource limits.
#[derive(Debug)]
pub struct Formula {
    node: Node,
    nodes: usize,
    depth: usize,
}

impl Formula {
    fn copy_tree(&self) -> Self {
        let node = match &self.node {
            Node::Atom(name) => Node::Atom(name.clone()),
            Node::Implication(premise, consequent) => Node::Implication(
                Box::new(premise.copy_tree()),
                Box::new(consequent.copy_tree()),
            ),
        };
        Self {
            node,
            nodes: self.nodes,
            depth: self.depth,
        }
    }

    fn same_tree(&self, other: &Self) -> bool {
        let same = match (&self.node, &other.node) {
            (Node::Atom(left), Node::Atom(right)) => left == right,
            (Node::Implication(lp, lq), Node::Implication(rp, rq)) => {
                lp.same_tree(rp) && lq.same_tree(rq)
            }
            _ => false,
        };
        same && self.nodes == other.nodes && self.depth == other.depth
    }

    pub(crate) fn atom(name: &str) -> Self {
        Self {
            node: Node::Atom(String::from(name)),
            nodes: 1,
            depth: 1,
        }
    }

    /// Constructs implication after checking the expanded tree budgets.
    pub fn implies(&self, consequent: &Self) -> Result<Self, FormulaLimit> {
        let nodes = 1 + self.nodes + consequent.nodes;
        let child_depth = if self.depth >= consequent.depth {
            self.depth
        } else {
            consequent.depth
        };
        let depth = 1 + child_depth;
        if nodes > MAX_NODES {
            return Err(FormulaLimit::Nodes);
        }
        if depth > MAX_DEPTH {
            return Err(FormulaLimit::Depth);
        }
        Ok(Self {
            node: Node::Implication(Box::new(self.clone()), Box::new(consequent.clone())),
            nodes,
            depth,
        })
    }

    /// Borrows the premise and consequent when this formula is an implication.
    pub fn implication(&self) -> Option<(&Self, &Self)> {
        match &self.node {
            Node::Atom(_) => None,
            Node::Implication(premise, consequent) => Some((premise, consequent)),
        }
    }

    pub(crate) fn apply(&self, argument: &Self) -> Result<Self, ApplicationError> {
        match &self.node {
            Node::Atom(_) => Err(ApplicationError::NotImplication),
            Node::Implication(premise, consequent) => {
                if premise.same_tree(argument) {
                    Ok(consequent.copy_tree())
                } else {
                    Err(ApplicationError::PremiseMismatch)
                }
            }
        }
    }
}

impl Clone for Formula {
    fn clone(&self) -> Self {
        self.copy_tree()
    }
}

impl PartialEq for Formula {
    fn eq(&self, other: &Self) -> bool {
        self.same_tree(other)
    }
}

impl Eq for Formula {}

impl fmt::Display for Formula {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.node {
            Node::Atom(name) => f.write_str(name),
            Node::Implication(a, b) => write!(f, "({a} ==> {b})"),
        }
    }
}

#[cfg(feature = "intuit")]
impl Formula {
    pub(crate) const fn node_count(&self) -> usize {
        self.nodes
    }

    pub(crate) fn lower<'a>(
        &self,
        names: &'a [&'a str],
        storage: &mut [::intuit::Node],
        compiler: &mut crate::interpretation::Compiler,
        role: crate::interpretation::Role,
    ) -> Result<usize, crate::interpretation::Error> {
        if let Err(error) = compiler.spend() {
            return Err(error.into());
        }
        let node = match &self.node {
            Node::Atom(name) => {
                let position = match compiler.atom(names, name) {
                    crate::interpretation::AtomLookup::Found(position) => position,
                    crate::interpretation::AtomLookup::Unknown => {
                        return Err(crate::interpretation::unknown_atom(name, role));
                    }
                    crate::interpretation::AtomLookup::Refused => {
                        return Err(crate::interpretation::Refusal::Budget(
                            crate::interpretation::LimitKind::Work,
                        )
                        .into());
                    }
                };
                ::intuit::Node::Atom(position)
            }
            Node::Implication(premise, consequent) => {
                let left_result = premise.lower(names, storage, compiler, role);
                let left = match left_result {
                    Ok(position) => position,
                    Err(_) => return left_result,
                };
                let right_result = consequent.lower(names, storage, compiler, role);
                let right = match right_result {
                    Ok(position) => position,
                    Err(_) => return right_result,
                };
                ::intuit::Node::Imp(left, right)
            }
        };
        Ok(compiler.emit(storage, node))
    }
}
