//! Formula reconstruction from independent signature coordinates.

use super::{DenseSignature, access::bit, preflight};
use crate::{Budget, Node, Refusal};

/// A complete decoded DAG prefix retaining its exact raw signature.
///
/// Implication values come from independent bits, not forcing or local laws.
/// The borrowed prefix cannot change while this view remains live.
///
/// ```compile_fail
/// use intuit::{DenseSignature, Limits};
/// fn overwrite(signature: DenseSignature<'_, '_, '_>, scratch: &mut [bool], limits: Limits) {
///     let decoded = signature.decode(scratch, limits).unwrap();
///     scratch[0] = false;
///     let _ = decoded.values();
/// }
/// ```
#[derive(Clone, Copy, Debug)]
pub struct DenseValues<'r, 'm, 'f, 's> {
    signature: DenseSignature<'r, 'm, 'f>,
    values: &'s [bool],
}

impl<'r, 'm, 'f, 's> DenseValues<'r, 'm, 'f, 's> {
    /// The admitted word, including atomic coordinates unused by the DAG.
    #[must_use]
    pub const fn signature(self) -> DenseSignature<'r, 'm, 'f> {
        self.signature
    }

    /// One value per raw DAG node, including unused and repeated nodes.
    #[must_use]
    pub const fn values(self) -> &'s [bool] {
        self.values
    }

    /// Charged node visits in this successful reconstruction.
    #[must_use]
    pub const fn work(self) -> usize {
        self.values.len()
    }
}

impl<'r, 'm, 'f> DenseSignature<'r, 'm, 'f> {
    /// Reconstruct every DAG node into caller-owned scratch.
    ///
    /// Constants, atoms, conjunctions, and disjunctions use the existing DAG
    /// order. Every explicit implication consumes its own signature bit.
    /// Exactly one unit is charged per node, including unused nodes.
    /// Initial contents are irrelevant; excess scratch is untouched.
    ///
    /// # Errors
    /// Input-limit and storage refusals preserve all scratch. Work exhaustion
    /// leaves only the completed node prefix overwritten and returns no view.
    pub fn decode<'s>(
        self,
        scratch: &'s mut [bool],
        limits: crate::Limits,
    ) -> Result<DenseValues<'r, 'm, 'f, 's>, Refusal> {
        preflight(self.layout().subject(), limits)?;
        let (decoded, _) = self.decode_with_budget(
            scratch,
            Budget {
                remaining: limits.work,
            },
        )?;
        Ok(decoded)
    }

    pub(super) fn decode_with_budget<'s>(
        self,
        scratch: &'s mut [bool],
        budget: Budget,
    ) -> Result<(DenseValues<'r, 'm, 'f, 's>, Budget), Refusal> {
        let dag = self.layout().subject().query().formula();
        let required = dag.nodes().len();
        if scratch.len() < required {
            return Err(Refusal::Storage {
                required,
                available: scratch.len(),
            });
        }
        let budget = table(dag, self.index(), scratch, budget)?;
        Ok((
            DenseValues {
                signature: self,
                values: &scratch[..required],
            },
            budget,
        ))
    }
}

const fn value(word: usize, node: Node, coordinate: usize, values: &[bool]) -> bool {
    match node {
        Node::Atom(atom) => bit(word, atom),
        Node::Bottom => false,
        Node::Top => true,
        Node::And(left, right) => values[left] && values[right],
        Node::Or(left, right) => values[left] || values[right],
        Node::Imp(_, _) => bit(word, coordinate),
    }
}

fn table(
    dag: crate::Formula<'_>,
    word: usize,
    scratch: &mut [bool],
    mut budget: Budget,
) -> Result<Budget, Refusal> {
    let mut coordinate = dag.atoms();
    let mut position = 0;
    while position < dag.nodes().len() {
        budget = budget.spend()?;
        let node = dag.nodes()[position];
        scratch[position] = value(word, node, coordinate, scratch);
        if let Node::Imp(_, _) = node {
            coordinate += 1;
        }
        position += 1;
    }
    Ok(budget)
}
