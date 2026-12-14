//! Bounded access to raw signature and assignment coordinates.

use super::{DenseLayout, count_implications, count_pending, preflight};
use crate::{Budget, Limits, Node, Refusal};

/// A raw signature word within its retained layout's complete finite space.
///
/// Independent implication bits need not describe a realizable world.
#[derive(Clone, Copy, Debug)]
pub struct DenseSignature<'r, 'm, 'f> {
    layout: DenseLayout<'r, 'm, 'f>,
    index: usize,
}

/// A raw pending-world assignment within its retained layout's finite space.
///
/// Admission establishes no completion or certificate validity.
#[derive(Clone, Copy, Debug)]
pub struct DenseAssignment<'r, 'm, 'f> {
    layout: DenseLayout<'r, 'm, 'f>,
    index: usize,
}

impl<'r, 'm, 'f> DenseLayout<'r, 'm, 'f> {
    /// Select a raw signature, returning `None` outside `0..signatures()`.
    #[must_use]
    pub const fn signature(self, index: usize) -> Option<DenseSignature<'r, 'm, 'f>> {
        if index < self.signatures {
            Some(DenseSignature {
                layout: self,
                index,
            })
        } else {
            None
        }
    }

    /// Select a raw assignment, returning `None` outside `0..cases()`.
    #[must_use]
    pub const fn assignment(self, index: usize) -> Option<DenseAssignment<'r, 'm, 'f>> {
        if index < self.cases {
            Some(DenseAssignment {
                layout: self,
                index,
            })
        } else {
            None
        }
    }
}

impl<'r, 'm, 'f> DenseSignature<'r, 'm, 'f> {
    /// The exact layout admitting this signature.
    #[must_use]
    pub const fn layout(self) -> DenseLayout<'r, 'm, 'f> {
        self.layout
    }

    /// The admitted word, with atomic coordinates in the least significant bits.
    #[must_use]
    pub const fn index(self) -> usize {
        self.index
    }

    /// Read a positional atom, including unused vocabulary slots, in constant time.
    ///
    /// Returns `None` outside the formula's declared vocabulary.
    #[must_use]
    pub const fn atom(self, atom: usize) -> Option<bool> {
        if atom < self.layout.subject.query().formula().atoms() {
            Some(bit(self.index, atom))
        } else {
            None
        }
    }

    /// Read an explicit implication at its raw DAG position.
    ///
    /// Implication coordinates follow all atoms in increasing node order.
    /// Returns `None` for absent or non-implication nodes, without scanning.
    /// After per-call input limits, a valid coordinate costs one work unit per
    /// preceding node, including nodes that are not implications. Coordinate
    /// selection and bit arithmetic have no separate charge.
    ///
    /// # Errors
    /// Refuses exceeded input limits or insufficient work. Nothing is mutated.
    pub fn implication(self, node: usize, limits: Limits) -> Result<Option<bool>, Refusal> {
        preflight(self.layout.subject, limits)?;
        let dag = self.layout.subject.query().formula();
        if !implication_node(dag.nodes(), node) {
            return Ok(None);
        }
        let (ordinal, _) = count_implications(
            &dag.nodes()[..node],
            Budget {
                remaining: limits.work,
            },
        )?;
        Ok(Some(bit(self.index, dag.atoms() + ordinal)))
    }
}

impl<'r, 'm, 'f> DenseAssignment<'r, 'm, 'f> {
    /// The exact layout admitting this assignment.
    #[must_use]
    pub const fn layout(self) -> DenseLayout<'r, 'm, 'f> {
        self.layout
    }

    /// The admitted word, ordered by pending world and then implication.
    #[must_use]
    pub const fn index(self) -> usize {
        self.index
    }

    /// Read an implication at raw observed-world and DAG positions.
    ///
    /// Every non-exhausted row has coordinates, including unreachable rows.
    /// Returns `None` for absent or exhausted worlds and absent or non-implication
    /// nodes, without scanning. After per-call input limits, valid coordinates
    /// share one allowance: first every preceding row header, then every
    /// preceding node costs one unit. Exact successful work is `world + node`.
    /// Coordinate selection and bit arithmetic have no separate charge.
    ///
    /// # Errors
    /// Refuses exceeded input limits or insufficient work. Nothing is mutated.
    pub fn implication(
        self,
        world: usize,
        node: usize,
        limits: Limits,
    ) -> Result<Option<bool>, Refusal> {
        preflight(self.layout.subject, limits)?;
        let recorded = self.layout.subject.observation().reachability().rows();
        let dag = self.layout.subject.query().formula();
        if world >= recorded.worlds() || recorded.prefixes()[world].exhausted {
            return Ok(None);
        }
        if !implication_node(dag.nodes(), node) {
            return Ok(None);
        }
        let (pending, budget) = count_pending(
            &recorded.prefixes()[..world],
            Budget {
                remaining: limits.work,
            },
        )?;
        let (ordinal, _) = count_implications(&dag.nodes()[..node], budget)?;
        Ok(Some(bit(
            self.index,
            pending * self.layout.implications + ordinal,
        )))
    }
}

const fn implication_node(nodes: &[Node], node: usize) -> bool {
    node < nodes.len() && matches!(nodes[node], Node::Imp(_, _))
}

pub(super) const fn bit(word: usize, coordinate: usize) -> bool {
    (word >> coordinate) & 1 != 0
}
