use crate::tree::{
    ConsistencyProof, ExtensionError, HeadExtension, LeafHash, MAX_CONSISTENCY_PROOF_NODES,
    Sha256Digest, SpliceError, TreeHead, TreeSize, VerificationError, VerifiedExtension,
    consistency_proof, leaf_hash, node_hash, tree_head, try_splice, verify_consistency,
};
use std::{error::Error, num::NonZeroU64};

fn leaves(count: usize) -> Vec<LeafHash> {
    (0..count)
        .map(|index| leaf_hash(&(index as u64).to_be_bytes()))
        .collect()
}

fn path(leaves: &[LeafHash], prefix: usize) -> ConsistencyProof {
    consistency_proof(leaves, NonZeroU64::new(prefix as u64).unwrap()).unwrap()
}

fn forged(head: TreeHead) -> TreeHead {
    TreeHead::try_from_parts(head.size(), leaf_hash(b"forked history").digest()).unwrap()
}

/// Minerva's checkpoint rule before `HeadExtension`, ported verbatim.
fn checkpoint_extends_reference(
    earlier: TreeHead,
    later: TreeHead,
    nodes: &[Sha256Digest],
) -> bool {
    if earlier.size().is_empty() {
        return nodes.is_empty();
    }
    if earlier.size() == later.size() {
        return earlier == later && nodes.is_empty();
    }
    let Ok(proof) = ConsistencyProof::try_from(nodes.to_vec()) else {
        return false;
    };
    verify_consistency(earlier, later, &proof).is_ok()
}

#[test]
fn verified_extension_preserves_exact_heads_and_proof_borrow() {
    let leaves = leaves(7);
    let earlier = tree_head(&leaves[..3]);
    let later = tree_head(&leaves);
    let proof = path(&leaves, 3);
    let extension = VerifiedExtension::try_new(earlier, later, &proof).unwrap();

    assert_eq!(extension.earlier(), earlier);
    assert_eq!(extension.later(), later);
    assert!(std::ptr::eq(extension.proof(), &proof));
}

#[test]
fn verified_extension_preserves_each_verifier_refusal() {
    let leaves = leaves(7);
    let earlier = tree_head(&leaves[..3]);
    let later = tree_head(&leaves);
    let proof = path(&leaves, 3);
    let shortened =
        ConsistencyProof::try_from(proof.nodes()[..proof.nodes().len() - 1].to_vec()).unwrap();
    let other_root = leaf_hash(b"other root").digest();
    let other_earlier = TreeHead::try_from_parts(earlier.size(), other_root).unwrap();
    let other_later = TreeHead::try_from_parts(later.size(), other_root).unwrap();

    let cases = [
        (
            TreeHead::empty(),
            later,
            &proof,
            VerificationError::InvalidSizeOrder {
                earlier: TreeSize::new(0),
                later: later.size(),
            },
        ),
        (
            later,
            later,
            &proof,
            VerificationError::InvalidSizeOrder {
                earlier: later.size(),
                later: later.size(),
            },
        ),
        (
            later,
            earlier,
            &proof,
            VerificationError::InvalidSizeOrder {
                earlier: later.size(),
                later: earlier.size(),
            },
        ),
        (
            earlier,
            later,
            &shortened,
            VerificationError::MalformedProof,
        ),
        (
            other_earlier,
            later,
            &proof,
            VerificationError::EarlierRootMismatch,
        ),
        (
            earlier,
            other_later,
            &proof,
            VerificationError::LaterRootMismatch,
        ),
    ];

    for (earlier, later, proof, expected) in cases {
        assert_eq!(verify_consistency(earlier, later, proof), Err(expected));
        assert_eq!(
            VerifiedExtension::try_new(earlier, later, proof).unwrap_err(),
            expected
        );
    }
}

#[test]
fn head_extension_admits_each_fact_with_canonical_evidence() {
    let leaves = leaves(7);
    let empty = TreeHead::empty();
    let earlier = tree_head(&leaves[..3]);
    let later = tree_head(&leaves);
    let proof = path(&leaves, 3);

    let empty_empty = HeadExtension::try_new(empty, empty, None).unwrap();
    assert!(matches!(empty_empty, HeadExtension::Unchanged(head) if head == empty));
    let from_empty = HeadExtension::try_new(empty, later, None).unwrap();
    assert!(matches!(from_empty, HeadExtension::FromEmpty(head) if head.head() == later));
    let equal = HeadExtension::try_new(later, later, None).unwrap();
    assert!(matches!(equal, HeadExtension::Unchanged(head) if head == later));
    for (extension, expected_earlier, expected_later) in [
        (empty_empty, empty, empty),
        (from_empty, empty, later),
        (equal, later, later),
    ] {
        assert_eq!(extension.earlier(), expected_earlier);
        assert_eq!(extension.later(), expected_later);
        assert_eq!(extension.proof(), None);
    }

    let grown = HeadExtension::try_new(earlier, later, Some(&proof)).unwrap();
    let HeadExtension::Grown(verified) = grown else {
        panic!("strict growth must be Grown: {grown:?}");
    };
    assert_eq!((verified.earlier(), verified.later()), (earlier, later));
    assert_eq!((grown.earlier(), grown.later()), (earlier, later));
    assert!(std::ptr::eq(grown.proof().unwrap(), &proof));
}

#[test]
fn head_extension_refuses_surplus_and_missing_evidence() {
    let leaves = leaves(7);
    let empty = TreeHead::empty();
    let earlier = tree_head(&leaves[..3]);
    let later = tree_head(&leaves);
    let proof = path(&leaves, 3);

    for (earlier, later) in [(empty, empty), (empty, later), (later, later)] {
        assert_eq!(
            HeadExtension::try_new(earlier, later, Some(&proof)).unwrap_err(),
            ExtensionError::UnexpectedProof
        );
    }
    assert_eq!(
        HeadExtension::try_new(earlier, later, None).unwrap_err(),
        ExtensionError::MissingProof
    );
}

#[test]
fn fork_and_shrink_are_refused_whatever_the_proof() {
    let leaves = leaves(7);
    let earlier = tree_head(&leaves[..3]);
    let later = tree_head(&leaves);
    let fork = forged(later);
    let proof = path(&leaves, 3);

    for evidence in [None, Some(&proof)] {
        assert_eq!(
            HeadExtension::try_new(later, fork, evidence).unwrap_err(),
            ExtensionError::Fork {
                earlier: later,
                later: fork,
            }
        );
        for smaller in [earlier, TreeHead::empty()] {
            assert_eq!(
                HeadExtension::try_new(later, smaller, evidence).unwrap_err(),
                ExtensionError::Shrink {
                    earlier: later.size(),
                    later: smaller.size(),
                }
            );
        }
    }

    // The verifier alone reports both as a size-order refusal.
    for (claimed_earlier, claimed_later) in [(later, fork), (later, earlier)] {
        assert!(matches!(
            VerifiedExtension::try_new(claimed_earlier, claimed_later, &proof),
            Err(VerificationError::InvalidSizeOrder { .. })
        ));
        let refusal = HeadExtension::try_new(claimed_earlier, claimed_later, Some(&proof));
        assert!(matches!(
            refusal,
            Err(ExtensionError::Fork { .. } | ExtensionError::Shrink { .. })
        ));
        assert!(refusal.unwrap_err().source().is_none());
    }
}

#[test]
fn head_extension_wraps_only_proof_refusals() {
    let leaves = leaves(7);
    let earlier = tree_head(&leaves[..3]);
    let later = tree_head(&leaves);
    let proof = path(&leaves, 3);
    let shortened =
        ConsistencyProof::try_from(proof.nodes()[..proof.nodes().len() - 1].to_vec()).unwrap();
    let mut nodes = proof.nodes().to_vec();
    let mut bytes = nodes[0].into_bytes();
    bytes[0] ^= 1;
    nodes[0] = Sha256Digest::from_bytes(bytes);
    let tampered = ConsistencyProof::try_from(nodes).unwrap();

    for (earlier, later, proof) in [
        (earlier, later, &shortened),
        (earlier, later, &tampered),
        (forged(earlier), later, &proof),
        (earlier, forged(later), &proof),
    ] {
        let expected = verify_consistency(earlier, later, proof).unwrap_err();
        assert!(!matches!(
            expected,
            VerificationError::InvalidSizeOrder { .. }
        ));
        let refusal = HeadExtension::try_new(earlier, later, Some(proof)).unwrap_err();
        assert_eq!(refusal, ExtensionError::InvalidProof(expected));
        assert_eq!(
            refusal
                .source()
                .and_then(|source| source.downcast_ref::<VerificationError>()),
            Some(&expected)
        );
    }
    for refusal in [
        ExtensionError::UnexpectedProof,
        ExtensionError::MissingProof,
    ] {
        assert!(refusal.source().is_none());
    }
}

#[test]
fn size_refusals_never_surface_as_verifier_errors() {
    let leaves = leaves(9);
    let mut heads: Vec<_> = (0..=leaves.len())
        .map(|size| tree_head(&leaves[..size]))
        .collect();
    heads.extend(heads[1..].iter().copied().map(forged).collect::<Vec<_>>());
    let proofs: Vec<_> = (1..leaves.len())
        .map(|prefix| path(&leaves, prefix))
        .collect();

    for &earlier in &heads {
        for &later in &heads {
            for proof in proofs.iter().map(Some).chain([None]) {
                let result = HeadExtension::try_new(earlier, later, proof);
                assert!(
                    !matches!(
                        result,
                        Err(ExtensionError::InvalidProof(
                            VerificationError::InvalidSizeOrder { .. }
                        ))
                    ),
                    "{}/{} surfaced a size-order refusal",
                    earlier.size(),
                    later.size()
                );
            }
        }
    }
}

#[test]
fn aligned_splice_concatenates_exact_paths() {
    for (earlier_size, intermediate_size, later_size) in
        [(1, 2, 3), (3, 4, 7), (3, 8, 13), (8, 16, 32), (15, 16, 33)]
    {
        let leaves = leaves(later_size);
        let earlier = tree_head(&leaves[..earlier_size]);
        let intermediate = tree_head(&leaves[..intermediate_size]);
        let later = tree_head(&leaves);
        let first = path(&leaves[..intermediate_size], earlier_size);
        let second = path(&leaves, intermediate_size);
        let spliced = try_splice(
            VerifiedExtension::try_new(earlier, intermediate, &first).unwrap(),
            VerifiedExtension::try_new(intermediate, later, &second).unwrap(),
        )
        .unwrap();

        let concatenated: Vec<_> = first
            .nodes()
            .iter()
            .chain(second.nodes())
            .copied()
            .collect();
        assert_eq!(spliced.nodes(), concatenated);
        assert_eq!(spliced, path(&leaves, earlier_size));
        assert_eq!(verify_consistency(earlier, later, &spliced), Ok(()));
        assert!(spliced.nodes().len() <= MAX_CONSISTENCY_PROOF_NODES);
    }
}

#[test]
fn unaligned_splice_returns_typed_refusal() {
    for (earlier_size, intermediate_size, later_size) in [(1, 3, 4), (3, 6, 13), (4, 7, 9)] {
        let leaves = leaves(later_size);
        let earlier = tree_head(&leaves[..earlier_size]);
        let intermediate = tree_head(&leaves[..intermediate_size]);
        let later = tree_head(&leaves);
        let first = path(&leaves[..intermediate_size], earlier_size);
        let second = path(&leaves, intermediate_size);
        let first = VerifiedExtension::try_new(earlier, intermediate, &first).unwrap();
        let second = VerifiedExtension::try_new(intermediate, later, &second).unwrap();

        assert_eq!(
            try_splice(first, second),
            Err(SpliceError::UnalignedIntermediate {
                size: intermediate.size(),
            })
        );
        let concatenated = ConsistencyProof::try_from(
            first
                .proof()
                .nodes()
                .iter()
                .chain(second.proof().nodes())
                .copied()
                .collect::<Vec<_>>(),
        )
        .unwrap();
        assert_eq!(
            verify_consistency(earlier, later, &concatenated),
            Err(VerificationError::MalformedProof)
        );
    }
}

#[test]
fn same_size_different_root_heads_refuse_individually_valid_extensions() {
    let leaves = leaves(7);
    let first_earlier = tree_head(&leaves[..3]);
    let first_later = tree_head(&leaves[..4]);
    let first_proof = path(&leaves[..4], 3);

    let mut other_leaves = leaves.clone();
    other_leaves[0] = leaf_hash(b"a different history");
    let second_earlier = tree_head(&other_leaves[..4]);
    let second_later = tree_head(&other_leaves);
    let second_proof = path(&other_leaves, 4);
    let first = VerifiedExtension::try_new(first_earlier, first_later, &first_proof).unwrap();
    let second = VerifiedExtension::try_new(second_earlier, second_later, &second_proof).unwrap();

    assert_eq!(first.later().size(), second.earlier().size());
    assert_ne!(first.later().root(), second.earlier().root());
    assert_eq!(
        try_splice(first, second),
        Err(SpliceError::HeadMismatch {
            first_later,
            second_earlier,
        })
    );
}

#[test]
fn different_size_heads_refuse_before_alignment_check() {
    let leaves = leaves(7);
    let first_later = tree_head(&leaves[..3]);
    let second_earlier = tree_head(&leaves[..4]);
    let first_proof = path(&leaves[..3], 1);
    let second_proof = path(&leaves, 4);
    let first =
        VerifiedExtension::try_new(tree_head(&leaves[..1]), first_later, &first_proof).unwrap();
    let second =
        VerifiedExtension::try_new(second_earlier, tree_head(&leaves), &second_proof).unwrap();

    assert_eq!(
        try_splice(first, second),
        Err(SpliceError::HeadMismatch {
            first_later,
            second_earlier,
        })
    );
}

#[test]
fn splice_near_u64_limit_preserves_global_path_bound() {
    // This represents 2^62 + 1 -> 2^63 -> u64::MAX without storing the leaves.
    let seed = leaf_hash(b"last leaf of the earlier tree").digest();
    let sibling = leaf_hash(b"subtree root").digest();
    let left = leaf_hash(b"left half root").digest();
    let suffix = leaf_hash(b"later suffix root").digest();
    let right = (0..62).fold(seed, |root, _| node_hash(&root, &sibling));
    let earlier =
        TreeHead::try_from_parts(TreeSize::new((1 << 62) + 1), node_hash(&left, &seed)).unwrap();
    let intermediate =
        TreeHead::try_from_parts(TreeSize::new(1 << 63), node_hash(&left, &right)).unwrap();
    let later = TreeHead::try_from_parts(
        TreeSize::new(u64::MAX),
        node_hash(&intermediate.root(), &suffix),
    )
    .unwrap();
    let mut first_nodes = vec![seed];
    first_nodes.extend([sibling; 62]);
    first_nodes.push(left);
    let first = ConsistencyProof::try_from(first_nodes).unwrap();
    let second = ConsistencyProof::try_from(vec![suffix]).unwrap();
    let spliced = try_splice(
        VerifiedExtension::try_new(earlier, intermediate, &first).unwrap(),
        VerifiedExtension::try_new(intermediate, later, &second).unwrap(),
    )
    .unwrap();

    assert_eq!(spliced.nodes().len(), MAX_CONSISTENCY_PROOF_NODES);
    assert_eq!(verify_consistency(earlier, later, &spliced), Ok(()));
}

proptest::proptest! {
    #[test]
    fn generated_aligned_splices_match_direct_proofs_and_reverify(
        entries in proptest::collection::vec(
            proptest::collection::vec(proptest::prelude::any::<u8>(), 0..32),
            3..385,
        ),
        exponent in proptest::prelude::any::<u32>(),
        prefix in proptest::prelude::any::<usize>(),
    ) {
        let leaves: Vec<_> = entries.iter().map(|entry| leaf_hash(entry)).collect();
        let intermediate_size = 1usize << (1 + exponent % (leaves.len() - 1).ilog2());
        let earlier_size = 1 + prefix % (intermediate_size - 1);
        let earlier = tree_head(&leaves[..earlier_size]);
        let intermediate = tree_head(&leaves[..intermediate_size]);
        let later = tree_head(&leaves);
        let first = path(&leaves[..intermediate_size], earlier_size);
        let second = path(&leaves, intermediate_size);
        let spliced = try_splice(
            VerifiedExtension::try_new(earlier, intermediate, &first).unwrap(),
            VerifiedExtension::try_new(intermediate, later, &second).unwrap(),
        ).unwrap();

        proptest::prop_assert_eq!(verify_consistency(earlier, later, &spliced), Ok(()));
        proptest::prop_assert_eq!(&spliced, &path(&leaves, earlier_size));
        proptest::prop_assert!(spliced.nodes().len() <= MAX_CONSISTENCY_PROOF_NODES);
        proptest::prop_assert!(spliced.nodes().iter().eq(first.nodes().iter().chain(second.nodes())));
    }

    #[test]
    fn canonical_evidence_is_accepted_and_classified(
        entries in proptest::collection::vec(
            proptest::collection::vec(proptest::prelude::any::<u8>(), 0..16),
            0..129,
        ),
        later_size in proptest::prelude::any::<usize>(),
        earlier_size in proptest::prelude::any::<usize>(),
    ) {
        let leaves: Vec<_> = entries.iter().map(|entry| leaf_hash(entry)).collect();
        let n = later_size % (leaves.len() + 1);
        let m = earlier_size % (n + 1);
        let earlier = tree_head(&leaves[..m]);
        let later = tree_head(&leaves[..n]);
        let proof = (0 < m && m < n).then(|| path(&leaves[..n], m));
        let extension = HeadExtension::try_new(earlier, later, proof.as_ref()).unwrap();

        proptest::prop_assert_eq!(extension.earlier(), earlier);
        proptest::prop_assert_eq!(extension.later(), later);
        proptest::prop_assert_eq!(extension.proof(), proof.as_ref());
        match extension {
            HeadExtension::Unchanged(head) => {
                proptest::prop_assert!(m == n && head == later);
            }
            HeadExtension::FromEmpty(head) => {
                proptest::prop_assert!(m == 0 && 0 < n && head.head() == later);
            }
            HeadExtension::Grown(verified) => {
                proptest::prop_assert!(0 < m && m < n);
                proptest::prop_assert!(std::ptr::eq(verified.proof(), proof.as_ref().unwrap()));
            }
        }
    }

    #[test]
    fn acceptance_agrees_with_the_checkpoint_reference(
        entries in proptest::collection::vec(
            proptest::collection::vec(proptest::prelude::any::<u8>(), 0..16),
            0..65,
        ),
        earlier_size in proptest::prelude::any::<usize>(),
        later_size in proptest::prelude::any::<usize>(),
        forge_earlier in proptest::prelude::any::<bool>(),
        forge_later in proptest::prelude::any::<bool>(),
        evidence in 0u8..7,
        selector in proptest::prelude::any::<usize>(),
        noise in proptest::collection::vec(proptest::prelude::any::<[u8; 32]>(), 1..8),
    ) {
        let leaves: Vec<_> = entries.iter().map(|entry| leaf_hash(entry)).collect();
        let m = earlier_size % (leaves.len() + 1);
        let n = later_size % (leaves.len() + 1);
        let forge = |head: TreeHead, forge: bool| {
            if forge && !head.size().is_empty() { forged(head) } else { head }
        };
        let earlier = forge(tree_head(&leaves[..m]), forge_earlier);
        let later = forge(tree_head(&leaves[..n]), forge_later);
        let (low, high) = (m.min(n), m.max(n));
        let honest = if 0 < low && low < high {
            path(&leaves[..high], low).nodes().to_vec()
        } else {
            Vec::new()
        };
        let noise: Vec<_> = noise.into_iter().map(Sha256Digest::from_bytes).collect();
        let nodes = match evidence {
            0 => Vec::new(),
            1 => honest,
            2 if !honest.is_empty() => {
                let mut tampered = honest;
                let position = selector % tampered.len();
                let mut bytes = tampered[position].into_bytes();
                bytes[selector % bytes.len()] ^= 1;
                tampered[position] = Sha256Digest::from_bytes(bytes);
                tampered
            }
            3 if !honest.is_empty() => honest[..honest.len() - 1].to_vec(),
            4 => [honest, vec![noise[0]]].concat(),
            5 if high >= 2 => path(&leaves[..high], 1 + selector % (high - 1)).nodes().to_vec(),
            _ => noise,
        };
        let proof = (!nodes.is_empty()).then(|| ConsistencyProof::try_from(nodes.clone()).unwrap());
        let result = HeadExtension::try_new(earlier, later, proof.as_ref());

        proptest::prop_assert_eq!(
            result.is_ok(),
            checkpoint_extends_reference(earlier, later, &nodes)
        );
        proptest::prop_assert!(
            !matches!(
                result,
                Err(ExtensionError::InvalidProof(VerificationError::InvalidSizeOrder { .. }))
            ),
            "a size refusal surfaced as a verifier refusal"
        );
    }
}
