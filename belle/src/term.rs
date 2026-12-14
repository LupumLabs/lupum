//! Retained proof terms over explicit slots.
//!
//! A [`Term`] is a checked natural-deduction derivation in an ordered scope.
//! Each assumption names a slot, not a formula. Slot zero is the newest binder,
//! and equal formulas at different slots stay distinct. [`Term::erase`] replays a
//! term through the kernel rules into a [`Theorem`]. The theorem does not keep the
//! slots, so erasure is one-way.
//!
//! ```
//! use belle::{Formula, term::Term};
//!
//! let p = Formula::parse("P")?;
//! let scope = [p.clone(), p];
//! let identity = Term::variable(&scope, 0)?.introduce()?;
//! let constant = Term::variable(&scope, 1)?.introduce()?;
//! assert_eq!(identity.conclusion(), constant.conclusion());
//! assert_ne!(identity, constant);
//! assert_eq!(identity.erase(), constant.erase());
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use alloc::{boxed::Box, vec::Vec};
use core::fmt;

use crate::formula::{ApplicationError, Formula, FormulaLimit};
use crate::kernel::{MAX_HYPOTHESES, RuleError, Theorem};

/// Maximum slots in a scope.
pub const MAX_SCOPE: usize = 32;
/// Maximum expanded term size, counting every node.
pub const MAX_NODES: usize = 255;
/// Maximum term depth, counting a variable as one.
pub const MAX_DEPTH: usize = 32;

// Erasure is total only if every scope fits one kernel context.
const _: () = assert!(MAX_SCOPE <= MAX_HYPOTHESES);

/// Refusal of a term construction; borrowed inputs stay unchanged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The scope has more than [`MAX_SCOPE`] slots.
    ScopeLimit,
    /// The slot is outside the scope.
    Unbound,
    /// The operands have different scopes.
    ScopeMismatch,
    /// The scope has no slot to bind.
    ExpectedBinder,
    /// The function's conclusion is not an implication.
    NotFunction,
    /// The argument proves a different formula than the premise or slot.
    TypeMismatch,
    /// The term would exceed [`MAX_NODES`].
    Nodes,
    /// The term would exceed [`MAX_DEPTH`].
    Depth,
    /// The conclusion would exceed a formula budget.
    TypeLimit(FormulaLimit),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::ScopeLimit => "term scope limit exceeded",
            Self::Unbound => "slot is outside the scope",
            Self::ScopeMismatch => "term scopes differ",
            Self::ExpectedBinder => "scope has no slot to bind",
            Self::NotFunction => "conclusion is not an implication",
            Self::TypeMismatch => "argument proves a different formula",
            Self::Nodes => "term node limit exceeded",
            Self::Depth => "term depth limit exceeded",
            Self::TypeLimit(_) => "conclusion exceeds a formula budget",
        })
    }
}

impl core::error::Error for Error {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::TypeLimit(limit) => Some(limit),
            _ => None,
        }
    }
}

#[derive(Debug)]
enum Node {
    Variable(usize),
    Introduce(Formula, Box<Tree>),
    Eliminate(Box<Tree>, Box<Tree>),
}

#[derive(Debug)]
struct Tree {
    node: Node,
    conclusion: Formula,
    nodes: usize,
    depth: usize,
}

impl Tree {
    fn variable(slot: usize, conclusion: Formula) -> Self {
        Self {
            node: Node::Variable(slot),
            conclusion,
            nodes: 1,
            depth: 1,
        }
    }

    fn copy(&self) -> Self {
        let node = match &self.node {
            Node::Variable(slot) => Node::Variable(*slot),
            Node::Introduce(domain, body) => Node::Introduce(domain.clone(), Box::new(body.copy())),
            Node::Eliminate(function, argument) => {
                Node::Eliminate(Box::new(function.copy()), Box::new(argument.copy()))
            }
        };
        Self {
            node,
            conclusion: self.conclusion.clone(),
            nodes: self.nodes,
            depth: self.depth,
        }
    }

    fn introduce(domain: &Formula, body: Self) -> Result<Self, Error> {
        let nodes = body.nodes + 1;
        let depth = body.depth + 1;
        check_size(nodes, depth)?;
        let conclusion = match domain.implies(&body.conclusion) {
            Ok(conclusion) => conclusion,
            Err(limit) => return Err(Error::TypeLimit(limit)),
        };
        Ok(Self {
            node: Node::Introduce(domain.clone(), Box::new(body)),
            conclusion,
            nodes,
            depth,
        })
    }

    fn eliminate(function: Self, argument: Self) -> Result<Self, Error> {
        let conclusion = match function.conclusion.apply(&argument.conclusion) {
            Ok(conclusion) => conclusion,
            Err(ApplicationError::NotImplication) => return Err(Error::NotFunction),
            Err(ApplicationError::PremiseMismatch) => return Err(Error::TypeMismatch),
        };
        let nodes = function.nodes + argument.nodes + 1;
        let depth = 1 + if function.depth >= argument.depth {
            function.depth
        } else {
            argument.depth
        };
        check_size(nodes, depth)?;
        Ok(Self {
            node: Node::Eliminate(Box::new(function), Box::new(argument)),
            conclusion,
            nodes,
            depth,
        })
    }

    fn shift(&self, cutoff: usize, amount: usize) -> Result<Self, Error> {
        match &self.node {
            Node::Variable(slot) => {
                let slot = if *slot < cutoff {
                    *slot
                } else {
                    *slot + amount
                };
                Ok(Self::variable(slot, self.conclusion.clone()))
            }
            Node::Introduce(domain, body) => {
                Self::introduce(domain, body.shift(cutoff + 1, amount)?)
            }
            Node::Eliminate(function, argument) => Self::eliminate(
                function.shift(cutoff, amount)?,
                argument.shift(cutoff, amount)?,
            ),
        }
    }

    fn replace(&self, binder: usize, argument: &Self) -> Result<Self, Error> {
        match &self.node {
            Node::Variable(slot) => {
                if *slot == binder {
                    argument.shift(0, binder)
                } else {
                    let slot = if *slot < binder { *slot } else { *slot - 1 };
                    Ok(Self::variable(slot, self.conclusion.clone()))
                }
            }
            Node::Introduce(domain, body) => {
                Self::introduce(domain, body.replace(binder + 1, argument)?)
            }
            Node::Eliminate(function, value) => Self::eliminate(
                function.replace(binder, argument)?,
                value.replace(binder, argument)?,
            ),
        }
    }

    /// Compares slot structure; in one scope it fixes every cached field.
    fn same(&self, other: &Self) -> bool {
        match (&self.node, &other.node) {
            (Node::Variable(left), Node::Variable(right)) => left == right,
            (Node::Introduce(left, left_body), Node::Introduce(right, right_body)) => {
                left == right && left_body.same(right_body)
            }
            (Node::Eliminate(left, left_argument), Node::Eliminate(right, right_argument)) => {
                left.same(right) && left_argument.same(right_argument)
            }
            _ => false,
        }
    }

    fn erase(&self) -> Result<Theorem, RuleError> {
        match &self.node {
            Node::Variable(_) => Ok(Theorem::assume(self.conclusion.clone())),
            Node::Introduce(domain, body) => body.erase()?.introduce(domain),
            Node::Eliminate(function, argument) => function.erase()?.eliminate(&argument.erase()?),
        }
    }
}

fn check_size(nodes: usize, depth: usize) -> Result<(), Error> {
    if nodes > MAX_NODES {
        return Err(Error::Nodes);
    }
    if depth > MAX_DEPTH {
        return Err(Error::Depth);
    }
    Ok(())
}

fn copy_scope(scope: &[Formula]) -> Vec<Formula> {
    let mut result = Vec::new();
    let mut index = 0;
    while index < scope.len() {
        result.push(scope[index].clone());
        index += 1;
    }
    result
}

fn same_scope(left: &[Formula], right: &[Formula]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut index = 0;
    while index < left.len() {
        if left[index] != right[index] {
            return false;
        }
        index += 1;
    }
    true
}

/// A checked derivation over an ordered scope of at most [`MAX_SCOPE`] slots.
///
/// Slot zero is the newest binder. Every node is typed in its own context, and
/// the tree stays within [`MAX_NODES`] and [`MAX_DEPTH`]. Only the constructors
/// below build a term. Equality compares scopes and slot structure, so it is
/// alpha-equivalence. A term owns no capture environment.
#[derive(Debug)]
pub struct Term {
    scope: Vec<Formula>,
    tree: Tree,
}

impl Term {
    /// Derives the formula at `slot` of `scope`, retaining that occurrence.
    pub fn variable(scope: &[Formula], slot: usize) -> Result<Self, Error> {
        if scope.len() > MAX_SCOPE {
            return Err(Error::ScopeLimit);
        }
        if slot >= scope.len() {
            return Err(Error::Unbound);
        }
        Ok(Self {
            scope: copy_scope(scope),
            tree: Tree::variable(slot, scope[slot].clone()),
        })
    }

    /// Binds slot zero and concludes `slot ==> conclusion`.
    ///
    /// Only uses of slot zero refer to the new binder; the other slots shift
    /// down by one.
    pub fn introduce(&self) -> Result<Self, Error> {
        let scope: &[Formula] = &self.scope;
        if scope.is_empty() {
            return Err(Error::ExpectedBinder);
        }
        let tree = Tree::introduce(&self.scope[0], self.tree.copy())?;
        Ok(Self {
            scope: copy_scope(&self.scope[1..]),
            tree,
        })
    }

    /// Applies this implication to `argument` in the same scope.
    pub fn eliminate(&self, argument: &Self) -> Result<Self, Error> {
        if !same_scope(&self.scope, &argument.scope) {
            return Err(Error::ScopeMismatch);
        }
        let tree = Tree::eliminate(self.tree.copy(), argument.tree.copy())?;
        Ok(Self {
            scope: copy_scope(&self.scope),
            tree,
        })
    }

    /// Replaces each use of slot zero with `argument`.
    ///
    /// `argument` must prove the formula of slot zero in the remaining scope.
    /// The result has the same conclusion in that scope. Binders in this term
    /// do not capture the free slots of `argument`.
    pub fn instantiate(&self, argument: &Self) -> Result<Self, Error> {
        let scope: &[Formula] = &self.scope;
        if scope.is_empty() {
            return Err(Error::ExpectedBinder);
        }
        if !same_scope(&self.scope[1..], &argument.scope) {
            return Err(Error::ScopeMismatch);
        }
        if self.scope[0] != argument.tree.conclusion {
            return Err(Error::TypeMismatch);
        }
        let tree = self.tree.replace(0, &argument.tree)?;
        Ok(Self {
            scope: copy_scope(&argument.scope),
            tree,
        })
    }

    /// The formula this term proves.
    pub fn conclusion(&self) -> &Formula {
        &self.tree.conclusion
    }
    /// The formulas of the free slots, slot zero first.
    pub fn scope(&self) -> &[Formula] {
        &self.scope
    }

    /// Replays the derivation with [`Theorem::assume`], [`Theorem::introduce`],
    /// and [`Theorem::eliminate`].
    ///
    /// Each slot use becomes an assumption of its formula. Equal formulas merge,
    /// and introduction discharges all of them. The theorem has the same
    /// conclusion, and its hypotheses are formulas of slots that the term uses.
    /// It does not record which slot each hypothesis came from.
    pub fn erase(&self) -> Theorem {
        match self.tree.erase() {
            Ok(theorem) => theorem,
            // Construction checked each rule that the replay applies. In every
            // subtree, the used outer binders plus the root scope fit MAX_SCOPE,
            // so no merge exceeds MAX_HYPOTHESES.
            Err(_) => unreachable!("a checked term replays without refusal"),
        }
    }
}

impl Clone for Term {
    fn clone(&self) -> Self {
        Self {
            scope: copy_scope(&self.scope),
            tree: self.tree.copy(),
        }
    }
}

impl PartialEq for Term {
    fn eq(&self, other: &Self) -> bool {
        same_scope(&self.scope, &other.scope) && self.tree.same(&other.tree)
    }
}

impl Eq for Term {}

/// White-box views for the representation tests.
#[cfg(test)]
pub mod observation {
    use super::{Node, Term, Tree};
    use alloc::{boxed::Box, vec::Vec};

    /// The cached fields of one tree node.
    #[derive(Debug, PartialEq, Eq)]
    pub struct CachedNode {
        /// The cached conclusion.
        pub conclusion: crate::formula::Formula,
        /// The cached node count.
        pub nodes: usize,
        /// The cached depth.
        pub depth: usize,
    }

    /// Stored caches in preorder, without recomputing any field.
    pub fn caches(term: &Term) -> Vec<CachedNode> {
        fn visit(tree: &Tree, output: &mut Vec<CachedNode>) {
            output.push(CachedNode {
                conclusion: tree.conclusion.clone(),
                nodes: tree.nodes,
                depth: tree.depth,
            });
            match &tree.node {
                Node::Variable(_) => {}
                Node::Introduce(_, body) => visit(body, output),
                Node::Eliminate(function, argument) => {
                    visit(function, output);
                    visit(argument, output);
                }
            }
        }
        let mut output = Vec::new();
        visit(&term.tree, &mut output);
        output
    }

    /// Test-only untyped syntax for an independently implemented evaluator/checker.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum Expression {
        /// A slot use.
        Variable(usize),
        /// A binder's formula and its body.
        Introduce(crate::formula::Formula, Box<Self>),
        /// A function and its argument.
        Eliminate(Box<Self>, Box<Self>),
    }

    fn expression(tree: &Tree) -> Expression {
        match &tree.node {
            Node::Variable(slot) => Expression::Variable(*slot),
            Node::Introduce(domain, body) => {
                Expression::Introduce(domain.clone(), Box::new(expression(body)))
            }
            Node::Eliminate(function, argument) => Expression::Eliminate(
                Box::new(expression(function)),
                Box::new(expression(argument)),
            ),
        }
    }

    /// The slot structure of `term`, without caches.
    pub fn inspect(term: &Term) -> Expression {
        expression(&term.tree)
    }
}
