//! Distinguishing formulas from Issy spoiler graphs.
//!
//! [`Separator::check`] checks the whole graph and binds its root to the
//! requested pair. [`Separator::write`] reads out a Hennessy-Milner formula
//! true on the left and false on the right. Failure proves no equivalence.
//!
//! For a left move, the target satisfies every cited formula and each
//! right reply fails one. A diamond over their conjunction separates the
//! pair. For a right move, negate each conjunct and then the diamond.

mod search;
pub use search::{Comparison, SearchError, compare};

use core::fmt;

use crate::{Error, Formula, Limits, Node, Resource};

pub use issy::bisimulation::{
    Challenge, Fault, SPOILER_MAX_STATES, Shape, Spoiler, SpoilerBudget, SpoilerQuery,
    SpoilerRefusal, SpoilerResource, Steps, Verdict,
};

/// A checker failure, a formula limit or a short output buffer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SeparatorError {
    /// Issy declined the query or the input size.
    Refused(SpoilerRefusal),
    /// The systems or graph have an invalid shape.
    Malformed(Shape),
    /// A local obligation failed.
    Invalid {
        /// Index of the first failing challenge.
        record: usize,
        /// Failed obligation.
        fault: Fault,
    },
    /// A formula bound or validation failed.
    Formula(Error),
    /// The node buffer is too short.
    Nodes {
        /// Required number of nodes.
        required: usize,
        /// Supplied number of nodes.
        provided: usize,
    },
    /// The record index buffer is too short.
    Scratch {
        /// Required number of indices.
        required: usize,
        /// Supplied number of indices.
        provided: usize,
    },
}

impl fmt::Display for SeparatorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Refused(reason) => write!(f, "spoiler refused: {reason:?}"),
            Self::Malformed(shape) => write!(f, "malformed spoiler input: {shape:?}"),
            Self::Invalid { record, fault } => write!(f, "invalid challenge {record}: {fault:?}"),
            Self::Formula(error) => error.fmt(f),
            Self::Nodes { required, provided } => {
                write!(f, "expected at least {required} nodes, got {provided}")
            }
            Self::Scratch { required, provided } => {
                write!(f, "expected at least {required} indices, got {provided}")
            }
        }
    }
}

impl core::error::Error for SeparatorError {}

impl From<Error> for SeparatorError {
    fn from(error: Error) -> Self {
        Self::Formula(error)
    }
}

// Accepted records have distinct pair keys, hence at most 64 * 64 indices.
#[derive(Debug)]
struct Reachable([u64; SPOILER_MAX_STATES]);

impl Reachable {
    fn mark(&mut self, i: usize) {
        self.0[i / 64] |= 1 << (i % 64);
    }

    fn contains(&self, i: usize) -> bool {
        self.0[i / 64] & (1 << (i % 64)) != 0
    }
}

/// An accepted graph and the exact buffer sizes for reading out its root.
/// The plan borrows the graph. Its fixed-size bitmap tracks reachable records.
#[derive(Debug)]
pub struct Separator<'a> {
    spoiler: Spoiler<'a>,
    reachable: Reachable,
    nodes: usize,
    depth: usize,
    limits: Limits,
}

// All citations point backwards. Every parent has been visited by
// the time we decide whether to include its child.
#[expect(
    clippy::question_mark,
    reason = "Aeneas needs the explicit overflow branch"
)]
fn plan(spoiler: Spoiler<'_>) -> Option<(Reachable, usize)> {
    let mut reachable = Reachable([0; SPOILER_MAX_STATES]);
    reachable.mark(spoiler.root);
    let mut nodes = 1usize; // All empty conjunctions share True.
    let mut end = spoiler.root + 1;
    while end > 0 {
        end -= 1;
        if reachable.contains(end) {
            let record = &spoiler.challenges[end];
            let k = record.replies_len;
            let mut offset = 0;
            while offset < k {
                reachable.mark(spoiler.replies[record.replies_start + offset]);
                offset += 1;
            }
            // One diamond, k-1 binary conjunctions for k > 0, and
            // negations of each child and the diamond on a right move.
            let negations = if record.from_left { 0 } else { k + 1 };
            let positive = if k == 0 { 1 } else { k };
            let Some(total) = nodes.checked_add(positive + negations) else {
                return None;
            };
            nodes = total;
        }
    }
    Some((reachable, nodes))
}

impl<'a> Separator<'a> {
    /// Runs [`Spoiler::check_with_budget`] and sizes the reachable DAG.
    ///
    /// `budget` bounds checking and traversal. Each accepted record cites
    /// at most 64 replies, even when records share reply storage. `limits`
    /// bounds the common alphabet and charges one node and one work unit per
    /// emitted node. Frame and evaluation costs are separate.
    pub fn check(
        left: &[Steps],
        right: &[Steps],
        query: SpoilerQuery,
        spoiler: Spoiler<'a>,
        budget: SpoilerBudget,
        limits: Limits,
    ) -> Result<Self, SeparatorError> {
        let depth = match spoiler.check_with_budget(left, right, query, budget) {
            Ok(Verdict::Apart { depth }) => depth,
            Ok(Verdict::Malformed(shape)) => return Err(SeparatorError::Malformed(shape)),
            Ok(Verdict::Invalid { record, fault }) => {
                return Err(SeparatorError::Invalid { record, fault });
            }
            Err(reason) => return Err(SeparatorError::Refused(reason)),
        };
        Resource::Labels.check(left.len(), limits.labels)?;

        let (reachable, nodes) = plan(spoiler).ok_or(Error::Overflow(Resource::Nodes))?;
        Resource::Nodes.check(nodes, limits.nodes)?;
        Resource::Work.check(nodes, limits.work)?;
        Ok(Self {
            spoiler,
            reachable,
            nodes,
            depth,
            limits,
        })
    }

    /// Modal depth of the formula, the verified height of the root witness.
    #[must_use]
    pub const fn depth(&self) -> usize {
        self.depth
    }

    /// Exact length of the emitted node slice.
    #[must_use]
    pub const fn node_count(&self) -> usize {
        self.nodes
    }

    /// One index per record up to and including the root.
    #[must_use]
    pub const fn scratch_len(&self) -> usize {
        self.spoiler.root + 1
    }

    /// Writes the separator in topological order and checks the result.
    ///
    /// Neither buffer is touched if either is short. Extra capacity is ignored.
    /// Only reachable records contribute nodes. Each is emitted once, with
    /// work linear in the records and cited edges.
    pub fn write<'b>(
        &self,
        nodes: &'b mut [Node],
        roots: &mut [usize],
    ) -> Result<Formula<'b>, SeparatorError> {
        if nodes.len() < self.nodes {
            return Err(SeparatorError::Nodes {
                required: self.nodes,
                provided: nodes.len(),
            });
        }
        if roots.len() < self.scratch_len() {
            return Err(SeparatorError::Scratch {
                required: self.scratch_len(),
                provided: roots.len(),
            });
        }

        let nodes = &mut nodes[..self.nodes];
        nodes[0] = Node::True;
        let next = write_nodes(self.spoiler, &self.reachable, nodes, roots);
        debug_assert_eq!(next, self.nodes);
        Ok(Formula::new(nodes, self.limits)?)
    }
}

// The checker establishes the reply windows. The reverse pass establishes
// closure of the marked records and sizes the node prefix exactly.
fn write_nodes(
    spoiler: Spoiler<'_>,
    reachable: &Reachable,
    nodes: &mut [Node],
    roots: &mut [usize],
) -> usize {
    let mut next = 1;
    let mut i = 0;
    while i <= spoiler.root {
        if reachable.contains(i) {
            let record = &spoiler.challenges[i];
            next = write_record(record, spoiler.replies, roots, nodes, next);
            roots[i] = next - 1;
        }
        i += 1;
    }
    next
}

// Orient each conjunct toward the mover, then restore the left orientation.
// Index zero is shared truth for the empty conjunction.
fn write_record(
    record: &Challenge,
    replies: &[usize],
    roots: &[usize],
    nodes: &mut [Node],
    mut next: usize,
) -> usize {
    let mut body = 0;
    let mut offset = 0;
    while offset < record.replies_len {
        let child = replies[record.replies_start + offset];
        let mut term = roots[child];
        if !record.from_left {
            nodes[next] = Node::Not(term);
            term = next;
            next += 1;
        }
        if offset == 0 {
            body = term;
        } else {
            nodes[next] = Node::And(body, term);
            body = next;
            next += 1;
        }
        offset += 1;
    }
    nodes[next] = Node::Diamond {
        label: record.label,
        body,
    };
    next += 1;
    if !record.from_left {
        nodes[next] = Node::Not(next - 1);
        next += 1;
    }
    next
}
