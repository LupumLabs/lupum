//! Local implication laws over a complete immutable signature view.

use super::{DenseValues, preflight};
use crate::{Budget, Limits, Node, Refusal};

/// Decoded values satisfying every local implication law.
///
/// Local validity establishes neither realizability nor a logical conclusion.
/// The complete signature and immutable node prefix remain retained.
///
/// ```compile_fail
/// use intuit::{DenseSignature, Limits};
/// fn overwrite(signature: DenseSignature<'_, '_, '_>, scratch: &mut [bool], limits: Limits) {
///     let decoded = signature.decode(scratch, limits).unwrap();
///     let local = decoded.validate_local(limits).unwrap().unwrap();
///     scratch[0] = false;
///     let _ = local.decoded();
/// }
/// ```
#[derive(Clone, Copy, Debug)]
pub struct DenseLocalValues<'r, 'm, 'f, 's> {
    decoded: DenseValues<'r, 'm, 'f, 's>,
}

impl<'r, 'm, 'f, 's> DenseLocalValues<'r, 'm, 'f, 's> {
    /// The complete decoded view whose local laws were checked.
    #[must_use]
    pub const fn decoded(self) -> DenseValues<'r, 'm, 'f, 's> {
        self.decoded
    }

    /// Charged node visits in this successful local check, excluding decoding.
    #[must_use]
    pub const fn work(self) -> usize {
        self.decoded.values().len()
    }
}

impl<'r, 'm, 'f, 's> DenseValues<'r, 'm, 'f, 's> {
    /// Check local implication laws without allocation or mutation.
    ///
    /// Each visited node costs one work unit before inspection. The first true
    /// implication with a true antecedent and false consequent returns `None`.
    /// Success visits every node, including unused and repeated occurrences.
    /// Decoding work is separate; local validity does not establish realizability.
    ///
    /// # Errors
    /// Input limits precede the scan. Work exhaustion returns no local receipt
    /// or negative answer. All outcomes preserve the decoded values.
    pub fn validate_local(
        self,
        limits: Limits,
    ) -> Result<Option<DenseLocalValues<'r, 'm, 'f, 's>>, Refusal> {
        preflight(self.signature().layout().subject(), limits)?;
        let (valid, _) = scan(
            self,
            Budget {
                remaining: limits.work,
            },
        )?;
        Ok(if valid {
            Some(DenseLocalValues { decoded: self })
        } else {
            None
        })
    }
}

const fn obeys(values: &[bool], position: usize, node: Node) -> bool {
    match node {
        Node::Imp(left, right) => !values[position] || !values[left] || values[right],
        _ => true,
    }
}

pub(super) fn scan(
    decoded: DenseValues<'_, '_, '_, '_>,
    mut budget: Budget,
) -> Result<(bool, Budget), Refusal> {
    let nodes = decoded
        .signature()
        .layout()
        .subject()
        .query()
        .formula()
        .nodes();
    let values = decoded.values();
    let mut position = 0;
    while position < nodes.len() {
        budget = budget.spend()?;
        if !obeys(values, position, nodes[position]) {
            return Ok((false, budget));
        }
        position += 1;
    }
    Ok((true, budget))
}
