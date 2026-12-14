//! Bounded finite codes and chosen ordinal normal forms for supplied values.
//!
//! Codes own their syntax; normalization only borrows a caller's value. Every
//! subcode cardinality fits `usize`, even beneath an empty product. Decoding
//! requires a normal form of the same width and constructs a bounded value.
//! Box allocation retains the surrounding allocator nonreturn boundary.

use core::fmt;

const MAX_NODES: usize = 193;
const MAX_DEPTH: usize = 32;

/// A complete-code implementation limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Resource {
    /// All syntax nodes, including both children of an empty product.
    Nodes,
    /// Structural depth, counting the root as one.
    Depth,
}

/// A refused code construction, supplied value, or representation change.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The supplied value constructor differs from the code constructor.
    Shape,
    /// An index is not strictly below its declared width.
    Index,
    /// A normal form has a different width from the target code.
    WidthMismatch,
    /// Checked cardinality or syntax-size arithmetic overflowed.
    Overflow,
    /// The hard cap or caller's complete-code budget was exceeded.
    Limit(Resource),
}

/// A per-construction budget, bounded by 193 nodes and root-inclusive depth 32.
///
/// Budgets are not stored in codes. Zero limits are valid and refuse all codes,
/// including `Fin(0)`, whose syntax still has one node and depth one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Budget {
    nodes: usize,
    depth: usize,
}

impl Budget {
    /// The largest admitted per-construction budget.
    pub const MAX: Self = Self {
        nodes: MAX_NODES,
        depth: MAX_DEPTH,
    };

    /// Lower either hard cap for subsequent constructions.
    ///
    /// # Errors
    /// Refuses requests above the node cap before requests above the depth cap.
    pub const fn new(max_nodes: usize, max_depth: usize) -> Result<Self, Error> {
        if max_nodes > MAX_NODES {
            return Err(Error::Limit(Resource::Nodes));
        }
        if max_depth > MAX_DEPTH {
            return Err(Error::Limit(Resource::Depth));
        }
        Ok(Self {
            nodes: max_nodes,
            depth: max_depth,
        })
    }

    fn check(self, nodes: usize, depth: usize) -> Result<(), Error> {
        if nodes > self.nodes {
            return Err(Error::Limit(Resource::Nodes));
        }
        if depth > self.depth {
            return Err(Error::Limit(Resource::Depth));
        }
        Ok(())
    }
}

/// Ordinary supplied data, independent of code admission and native authority.
///
/// Normalization borrows this tree and follows only the checked code. Arbitrary
/// caller-created trees and their recursive destruction remain caller-owned.
#[derive(Debug, PartialEq, Eq)]
pub enum Value {
    /// A proposed ordinal index.
    Index(usize),
    /// The left injection into a sum.
    Left(Box<Value>),
    /// The right injection into a sum.
    Right(Box<Value>),
    /// An ordered product value.
    Pair(Box<Value>, Box<Value>),
}

#[derive(Clone, Copy, Debug)]
struct Metrics {
    width: usize,
    nodes: usize,
    depth: usize,
}

fn checked(value: Option<usize>) -> Result<usize, Error> {
    match value {
        Some(value) => Ok(value),
        None => Err(Error::Overflow),
    }
}

impl Metrics {
    fn joined(left: Self, right: Self, budget: Budget, product: bool) -> Result<Self, Error> {
        let width = checked(if product {
            left.width.checked_mul(right.width)
        } else {
            left.width.checked_add(right.width)
        })?;
        let children = checked(left.nodes.checked_add(right.nodes))?;
        let nodes = checked(children.checked_add(1))?;
        let deepest = if left.depth > right.depth {
            left.depth
        } else {
            right.depth
        };
        let depth = checked(deepest.checked_add(1))?;
        // All arithmetic precedes budget checks, including under zero products.
        budget.check(nodes, depth)?;
        Ok(Self {
            width,
            nodes,
            depth,
        })
    }
}

#[derive(Debug)]
enum Node {
    Fin(usize),
    Sum {
        metrics: Metrics,
        left: Box<Node>,
        right: Box<Node>,
    },
    Product {
        metrics: Metrics,
        left: Box<Node>,
        right: Box<Node>,
    },
}

impl Node {
    fn metrics(&self) -> Metrics {
        match self {
            Self::Fin(width) => Metrics {
                width: *width,
                nodes: 1,
                depth: 1,
            },
            Self::Sum { metrics, .. } | Self::Product { metrics, .. } => *metrics,
        }
    }

    fn rank(&self, value: &Value) -> Result<usize, Error> {
        match (self, value) {
            (Self::Fin(width), Value::Index(index)) => {
                if *index < *width {
                    Ok(*index)
                } else {
                    Err(Error::Index)
                }
            }
            (Self::Sum { left, .. }, Value::Left(value)) => left.rank(value),
            (Self::Sum { left, right, .. }, Value::Right(value)) => {
                checked(left.metrics().width.checked_add(right.rank(value)?))
            }
            (Self::Product { left, right, .. }, Value::Pair(first, second)) => {
                let first = left.rank(first)?;
                let second = right.rank(second)?;
                let row = checked(first.checked_mul(right.metrics().width))?;
                checked(row.checked_add(second))
            }
            _ => Err(Error::Shape),
        }
    }

    fn unrank(&self, rank: usize) -> Result<Value, Error> {
        if rank >= self.metrics().width {
            return Err(Error::Index);
        }
        match self {
            Self::Fin(_) => Ok(Value::Index(rank)),
            Self::Sum { left, right, .. } => {
                if rank < left.metrics().width {
                    Ok(Value::Left(Box::new(left.unrank(rank)?)))
                } else {
                    Ok(Value::Right(Box::new(
                        right.unrank(rank - left.metrics().width)?,
                    )))
                }
            }
            Self::Product { left, right, .. } => {
                let radix = right.metrics().width;
                if radix == 0 {
                    return Err(Error::Index);
                }
                let first = left.unrank(rank / radix)?;
                let second = right.unrank(rank % radix)?;
                Ok(Value::Pair(Box::new(first), Box::new(second)))
            }
        }
    }
}

/// An owned finite code with exact cached cardinality and complete syntax bounds.
#[derive(Debug)]
pub struct Code {
    node: Node,
}

impl Code {
    /// Admit an ordinal width, including zero.
    ///
    /// # Errors
    /// Refuses a budget admitting no leaf, checking nodes before depth.
    pub fn fin(width: usize, budget: Budget) -> Result<Self, Error> {
        budget.check(1, 1)?;
        Ok(Self {
            node: Node::Fin(width),
        })
    }

    /// Consume two codes to construct their ordered sum.
    ///
    /// # Errors
    /// Returns both operands unchanged on arithmetic, node or depth refusal.
    /// All preflight checks precede allocation.
    pub fn sum(left: Self, right: Self, budget: Budget) -> Result<Self, JoinRefusal> {
        Self::join(left, right, budget, false)
    }

    /// Consume two codes to construct their ordered product.
    ///
    /// # Errors
    /// Returns both operands unchanged on arithmetic, node or depth refusal.
    /// Both children count toward the budget even when either width is zero.
    pub fn product(left: Self, right: Self, budget: Budget) -> Result<Self, JoinRefusal> {
        Self::join(left, right, budget, true)
    }

    fn join(left: Self, right: Self, budget: Budget, product: bool) -> Result<Self, JoinRefusal> {
        let metrics =
            match Metrics::joined(left.node.metrics(), right.node.metrics(), budget, product) {
                Ok(metrics) => metrics,
                Err(error) => return Err(JoinRefusal { error, left, right }),
            };
        let left = Box::new(left.node);
        let right = Box::new(right.node);
        let node = if product {
            Node::Product {
                metrics,
                left,
                right,
            }
        } else {
            Node::Sum {
                metrics,
                left,
                right,
            }
        };
        Ok(Self { node })
    }

    /// The code's checked cardinality.
    pub fn width(&self) -> usize {
        self.node.metrics().width
    }

    /// Complete syntax nodes, including every branch and empty child.
    pub fn nodes(&self) -> usize {
        self.node.metrics().nodes
    }

    /// Structural depth, counting the root as one.
    pub fn depth(&self) -> usize {
        self.node.metrics().depth
    }

    /// Check an ordinal index at this code's width.
    ///
    /// # Errors
    /// Refuses `rank >= width`; a zero-width code has no accepted index.
    pub fn index(&self, rank: usize) -> Result<Normal, Error> {
        if rank >= self.width() {
            return Err(Error::Index);
        }
        Ok(Normal {
            width: self.width(),
            rank,
        })
    }

    /// Normalize a borrowed value using this code's chosen sum/product order.
    ///
    /// The walk is bounded by the code and allocates no value tree.
    ///
    /// # Errors
    /// Refuses wrong shapes and indices, visiting product children left first.
    /// Checked arithmetic never wraps.
    pub fn normalize(&self, value: &Value) -> Result<Normal, Error> {
        self.index(self.node.rank(value)?)
    }

    /// Decode a normal form of the same width into a value of this code.
    ///
    /// The output's nodes and depth are bounded by this code's metrics.
    ///
    /// # Errors
    /// Checks width before rank, and rank before product division/remainder.
    pub fn decode(&self, normal: &Normal) -> Result<Value, Error> {
        if normal.width != self.width() {
            return Err(Error::WidthMismatch);
        }
        if normal.rank >= normal.width {
            return Err(Error::Index);
        }
        self.node.unrank(normal.rank)
    }
}

/// A checked finite index, independent of any particular equal-width code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Normal {
    width: usize,
    rank: usize,
}

impl Normal {
    /// The finite ordinal width.
    pub const fn width(&self) -> usize {
        self.width
    }

    /// The index, strictly below its width.
    pub const fn rank(&self) -> usize {
        self.rank
    }
}

/// A refused consuming join retaining both original operands.
#[derive(Debug)]
pub struct JoinRefusal {
    error: Error,
    left: Code,
    right: Code,
}

impl JoinRefusal {
    /// The checked refusal reason.
    pub fn error(&self) -> Error {
        self.error
    }

    /// Recover the reason, original left operand and original right operand.
    pub fn into_parts(self) -> (Error, Code, Code) {
        (self.error, self.left, self.right)
    }
}

impl fmt::Display for Error {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        output.write_str(match self {
            Self::Shape => "finite value shape differs from its code",
            Self::Index => "finite index is outside its declared width",
            Self::WidthMismatch => "finite normal width differs from the target code",
            Self::Overflow => "finite cardinality or syntax size arithmetic overflowed",
            Self::Limit(Resource::Nodes) => "finite node budget exceeded",
            Self::Limit(Resource::Depth) => "finite depth budget exceeded",
        })
    }
}

impl core::error::Error for Error {}

impl fmt::Display for JoinRefusal {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.error.fmt(output)
    }
}

impl core::error::Error for JoinRefusal {}

#[cfg(test)]
mod tests {
    use super::{Budget, Code, Error, Normal};

    #[test]
    fn raw_normal_validation_precedes_empty_product_division() {
        let empty = Code::product(
            Code::fin(usize::MAX, Budget::MAX).unwrap(),
            Code::fin(0, Budget::MAX).unwrap(),
            Budget::MAX,
        )
        .unwrap();
        assert_eq!(
            empty.decode(&Normal { width: 0, rank: 0 }),
            Err(Error::Index)
        );
        let six = Code::product(
            Code::fin(2, Budget::MAX).unwrap(),
            Code::fin(3, Budget::MAX).unwrap(),
            Budget::MAX,
        )
        .unwrap();
        assert_eq!(six.decode(&Normal { width: 6, rank: 6 }), Err(Error::Index));
        assert_eq!(
            six.decode(&Normal { width: 7, rank: 7 }),
            Err(Error::WidthMismatch)
        );
    }
}
