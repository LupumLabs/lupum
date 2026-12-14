use super::{
    ConsistencyProof, MAX_CONSISTENCY_PROOF_NODES, TreeHead, TreeSize, VerificationError,
    verify_consistency,
};
use std::{error::Error, fmt};

/// A consistency proof verified against two exact tree heads.
///
/// Construction checks the strict range `0 < earlier.size() < later.size()`
/// and both roots through [`verify_consistency`]. The heads are copied and the
/// exact proof is borrowed immutably for the lifetime of this value. Private
/// fields prevent constructing an unchecked extension.
///
/// This records proof verification only. It does not authenticate either head
/// or establish any checkpoint policy.
#[derive(Clone, Copy, Debug)]
pub struct VerifiedExtension<'p> {
    earlier: TreeHead,
    later: TreeHead,
    proof: &'p ConsistencyProof,
}

impl<'p> VerifiedExtension<'p> {
    /// Verifies a strict extension, preserving [`VerificationError`] refusals.
    pub fn try_new(
        earlier: TreeHead,
        later: TreeHead,
        proof: &'p ConsistencyProof,
    ) -> Result<Self, VerificationError> {
        verify_consistency(earlier, later, proof)?;
        Ok(Self {
            earlier,
            later,
            proof,
        })
    }

    /// Returns the exact earlier head used for verification.
    pub const fn earlier(self) -> TreeHead {
        self.earlier
    }

    /// Returns the exact later head used for verification.
    pub const fn later(self) -> TreeHead {
        self.later
    }

    /// Borrows the exact proof used for verification.
    pub const fn proof(self) -> &'p ConsistencyProof {
        self.proof
    }
}

/// A tree head with at least one leaf.
///
/// Only [`HeadExtension::try_new`] constructs one. The private field keeps
/// [`HeadExtension::FromEmpty`] disjoint from [`HeadExtension::Unchanged`] of
/// the empty head.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct NonEmptyHead(TreeHead);

impl NonEmptyHead {
    /// Returns the head.
    pub const fn head(self) -> TreeHead {
        self.0
    }
}

/// A total classification of an earlier tree head against a later one.
///
/// The variants are disjoint and each value is true: a head is unchanged from
/// itself, a nonempty head extends the empty tree, and [`VerifiedExtension`]
/// carries a checked proof. Each fact has one evidence shape: only strict
/// growth from a nonempty head carries a proof.
///
/// This records proof verification only. It does not authenticate either head
/// or establish any checkpoint policy.
#[derive(Clone, Copy, Debug)]
pub enum HeadExtension<'p> {
    /// Equal heads.
    Unchanged(TreeHead),
    /// The earlier tree is empty; the payload is the later, nonempty head.
    FromEmpty(NonEmptyHead),
    /// Strict growth carried by a verified proof.
    Grown(VerifiedExtension<'p>),
}

impl<'p> HeadExtension<'p> {
    /// Classifies two heads, admitting only canonical evidence.
    ///
    /// Decisions apply in order: equal heads are [`Self::Unchanged`]; an empty
    /// earlier tree is [`Self::FromEmpty`]; equal sizes are an
    /// [`ExtensionError::Fork`]; a smaller later size is an
    /// [`ExtensionError::Shrink`]; otherwise the proof must verify strict
    /// growth. Fork and shrink are refused whatever proof is supplied. The
    /// first two cases refuse a proof, and the last requires one.
    pub fn try_new(
        earlier: TreeHead,
        later: TreeHead,
        proof: Option<&'p ConsistencyProof>,
    ) -> Result<Self, ExtensionError> {
        let unproved = if earlier == later {
            Self::Unchanged(later)
        } else if earlier.size().is_empty() {
            Self::FromEmpty(NonEmptyHead(later))
        } else if earlier.size() == later.size() {
            return Err(ExtensionError::Fork { earlier, later });
        } else if later.size() < earlier.size() {
            return Err(ExtensionError::Shrink {
                earlier: earlier.size(),
                later: later.size(),
            });
        } else {
            // Here 0 < earlier.size() < later.size(), so the size order holds.
            let proof = proof.ok_or(ExtensionError::MissingProof)?;
            return VerifiedExtension::try_new(earlier, later, proof)
                .map(Self::Grown)
                .map_err(ExtensionError::InvalidProof);
        };
        match proof {
            None => Ok(unproved),
            Some(_) => Err(ExtensionError::UnexpectedProof),
        }
    }

    /// Returns the earlier head, the empty head for [`Self::FromEmpty`].
    pub fn earlier(self) -> TreeHead {
        match self {
            Self::Unchanged(head) => head,
            Self::FromEmpty(_) => TreeHead::empty(),
            Self::Grown(extension) => extension.earlier(),
        }
    }

    /// Returns the later head.
    pub const fn later(self) -> TreeHead {
        match self {
            Self::Unchanged(head) => head,
            Self::FromEmpty(head) => head.head(),
            Self::Grown(extension) => extension.later(),
        }
    }

    /// Borrows the verified proof, present exactly for [`Self::Grown`].
    pub const fn proof(self) -> Option<&'p ConsistencyProof> {
        match self {
            Self::Grown(extension) => Some(extension.proof()),
            Self::Unchanged(_) | Self::FromEmpty(_) => None,
        }
    }
}

/// A refused head extension.
///
/// Fork and shrink are decided from the heads before any proof is examined,
/// so [`Self::InvalidProof`] never carries
/// [`VerificationError::InvalidSizeOrder`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExtensionError {
    /// The heads have one size and different roots.
    Fork {
        /// The claimed earlier head.
        earlier: TreeHead,
        /// The claimed later head.
        later: TreeHead,
    },
    /// The later head has fewer leaves.
    Shrink {
        /// The claimed earlier size.
        earlier: TreeSize,
        /// The claimed later size.
        later: TreeSize,
    },
    /// Equal heads or an empty earlier tree came with a proof.
    UnexpectedProof,
    /// Strict growth from a nonempty head came without a proof.
    MissingProof,
    /// The proof does not verify strict growth.
    InvalidProof(VerificationError),
}

impl fmt::Display for ExtensionError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Fork { earlier, .. } => write!(
                out,
                "tree heads of size {} have different roots",
                earlier.size()
            ),
            Self::Shrink { earlier, later } => {
                write!(
                    out,
                    "tree size {later} is smaller than earlier size {earlier}"
                )
            }
            Self::UnexpectedProof => {
                out.write_str("equal heads or an empty earlier tree take no consistency proof")
            }
            Self::MissingProof => out.write_str("strict tree growth requires a consistency proof"),
            Self::InvalidProof(_) => out.write_str("consistency proof does not verify the growth"),
        }
    }
}

impl Error for ExtensionError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::InvalidProof(error) => Some(error),
            Self::Fork { .. }
            | Self::Shrink { .. }
            | Self::UnexpectedProof
            | Self::MissingProof => None,
        }
    }
}

/// A refused concatenation of two verified consistency paths.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SpliceError {
    /// The first later head and second earlier head differ in size or root.
    HeadMismatch {
        /// The first extension's later head.
        first_later: TreeHead,
        /// The second extension's earlier head.
        second_earlier: TreeHead,
    },
    /// The shared head's size is not a power of two.
    UnalignedIntermediate {
        /// The shared leaf count.
        size: TreeSize,
    },
}

impl fmt::Display for SpliceError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::HeadMismatch { .. } => {
                out.write_str("consistency extensions do not share a head")
            }
            Self::UnalignedIntermediate { size } => write!(
                out,
                "consistency splice requires a power-of-two intermediate size, got {size}"
            ),
        }
    }
}

impl Error for SpliceError {}

/// Concatenates two verified paths across a matching power-of-two tree head.
///
/// The first extension's later head must equal the second extension's earlier
/// head in both size and root. Their shared size must be a power of two. These
/// conditions make the concatenation a consistency proof from `first.earlier()`
/// to `second.later()`. The returned proof owns the first path followed by the
/// second path, without adding, removing, or reordering nodes, and retains the
/// [`super::MAX_CONSISTENCY_PROOF_NODES`] bound.
///
/// A non-power-of-two shared size is refused even when both extensions verify:
/// their concatenation does not have the required end-to-end path shape. Obtain
/// a direct proof separately for such a join. Head mismatch is checked first.
/// This operation establishes no head authenticity or checkpoint policy.
///
/// ```
/// use std::num::NonZeroU64;
/// use titania::tree::{
///     VerifiedExtension, consistency_proof, leaf_hash, tree_head, try_splice,
///     verify_consistency,
/// };
///
/// let leaves: Vec<_> = (0u8..7).map(|entry| leaf_hash(&[entry])).collect();
/// let earlier = tree_head(&leaves[..3]);
/// let intermediate = tree_head(&leaves[..4]);
/// let later = tree_head(&leaves);
/// let first = consistency_proof(&leaves[..4], NonZeroU64::new(3).unwrap()).unwrap();
/// let second = consistency_proof(&leaves, NonZeroU64::new(4).unwrap()).unwrap();
/// let first = VerifiedExtension::try_new(earlier, intermediate, &first).unwrap();
/// let second = VerifiedExtension::try_new(intermediate, later, &second).unwrap();
/// let spliced = try_splice(first, second).unwrap();
/// verify_consistency(earlier, later, &spliced).unwrap();
/// ```
pub fn try_splice(
    first: VerifiedExtension<'_>,
    second: VerifiedExtension<'_>,
) -> Result<ConsistencyProof, SpliceError> {
    if first.later != second.earlier {
        return Err(SpliceError::HeadMismatch {
            first_later: first.later,
            second_earlier: second.earlier,
        });
    }
    let size = first.later.size();
    if !size.get().is_power_of_two() {
        return Err(SpliceError::UnalignedIntermediate { size });
    }

    // At an aligned join, accepted path lengths add to the direct path length.
    // The private verified inputs therefore preserve the owned proof's bound.
    let nodes: Box<[_]> = first
        .proof
        .nodes()
        .iter()
        .chain(second.proof.nodes())
        .copied()
        .collect();
    debug_assert!(!nodes.is_empty() && nodes.len() <= MAX_CONSISTENCY_PROOF_NODES);
    Ok(ConsistencyProof(nodes))
}

#[cfg(test)]
mod tests;
