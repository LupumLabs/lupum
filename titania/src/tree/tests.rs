use super::*;
use std::fmt::Write as _;

fn nonzero(value: usize) -> NonZeroU64 {
    NonZeroU64::new(value as u64).expect("positive test size")
}

fn leaves(count: usize) -> Vec<LeafHash> {
    (0..count)
        .map(|index| leaf_hash(&(index as u64).to_be_bytes()))
        .collect()
}

fn rfc_example_leaves() -> Vec<LeafHash> {
    (0u8..7).map(|entry| leaf_hash(&[entry])).collect()
}

fn proof(nodes: Vec<Sha256Digest>) -> ConsistencyProof {
    ConsistencyProof::try_from(nodes).expect("bounded test proof")
}

fn inclusion(nodes: Vec<Sha256Digest>) -> InclusionProof {
    InclusionProof::try_from(nodes).expect("bounded test inclusion proof")
}

fn verify_consistency_iterator_reference(
    earlier: TreeHead,
    later: TreeHead,
    proof: &ConsistencyProof,
) -> bool {
    let prefix = earlier.size().get();
    let total = later.size().get();
    if prefix == 0 || prefix >= total {
        return false;
    }

    let mut path = proof.nodes().iter();
    let seed = if prefix.is_power_of_two() {
        earlier.root()
    } else {
        match path.next() {
            Some(first) => *first,
            None => return false,
        }
    };
    let mut from_earlier = seed;
    let mut from_later = seed;
    let mut prefix_index = prefix - 1;
    let mut total_index = total - 1;
    let shared = prefix_index.trailing_ones();
    prefix_index >>= shared;
    total_index >>= shared;

    for sibling in path {
        if total_index == 0 {
            return false;
        }
        if prefix_index & 1 == 1 || prefix_index == total_index {
            from_earlier = node_hash(sibling, &from_earlier);
            from_later = node_hash(sibling, &from_later);
            if prefix_index & 1 == 0 {
                let align = prefix_index.trailing_zeros();
                prefix_index >>= align;
                total_index >>= align;
            }
        } else {
            from_later = node_hash(&from_later, sibling);
        }
        prefix_index >>= 1;
        total_index >>= 1;
    }

    total_index == 0 && from_earlier == earlier.root() && from_later == later.root()
}

fn hex(digest: Sha256Digest) -> String {
    let mut encoded = String::with_capacity(SHA256_DIGEST_BYTES * 2);
    for byte in digest.as_bytes() {
        write!(&mut encoded, "{byte:02x}").expect("write to string");
    }
    encoded
}

fn proof_hex(proof: &ConsistencyProof) -> Vec<String> {
    proof.nodes().iter().copied().map(hex).collect()
}

#[test]
fn rfc_seven_leaf_inclusion_paths_match() {
    let all = rfc_example_leaves();
    let a = all[0].digest();
    let b = all[1].digest();
    let c = all[2].digest();
    let d = all[3].digest();
    let e = all[4].digest();
    let f = all[5].digest();
    let g = node_hash(&a, &b);
    let h = node_hash(&c, &d);
    let i = node_hash(&e, &f);
    let j = all[6].digest();
    let k = node_hash(&g, &h);
    let l = node_hash(&i, &j);
    let cases = [
        (0, vec![b, h, l]),
        (3, vec![c, g, l]),
        (4, vec![f, j, k]),
        (6, vec![i, k]),
    ];

    for (index, expected) in cases {
        let index = LeafIndex::new(index);
        let generated = inclusion_proof(&all, index).expect("valid RFC proof");
        assert_eq!(generated.nodes(), expected);
        assert_eq!(
            verify_inclusion(
                all[index.get() as usize],
                index,
                tree_head(&all),
                &generated
            ),
            Ok(())
        );
    }
}

#[test]
fn every_leaf_of_every_small_tree_proves_inclusion() {
    for total in 1..=64usize {
        let all = leaves(total);
        let head = tree_head(&all);
        for position in 0..total {
            let index = LeafIndex::new(position as u64);
            let generated = inclusion_proof(&all, index).expect("valid proof");
            assert_eq!(
                verify_inclusion(all[position], index, head, &generated),
                Ok(()),
                "leaf {position} of {total} refused its own proof"
            );
            assert!(generated.nodes().len() <= MAX_INCLUSION_PROOF_NODES);
        }
    }
}

#[test]
fn inclusion_rejects_wrong_leaf_index_root_and_path_shape() {
    let all = leaves(13);
    let head = tree_head(&all);
    for position in 0..all.len() {
        let index = LeafIndex::new(position as u64);
        let generated = inclusion_proof(&all, index).expect("valid proof");
        assert_eq!(
            verify_inclusion(leaf_hash(b"forged"), index, head, &generated),
            Err(InclusionVerificationError::RootMismatch)
        );
        for node in 0..generated.nodes().len() {
            let mut tampered = generated.nodes().to_vec();
            tampered[node].0[0] ^= 1;
            assert_eq!(
                verify_inclusion(all[position], index, head, &inclusion(tampered)),
                Err(InclusionVerificationError::RootMismatch)
            );
        }

        let mut shorter = generated.nodes().to_vec();
        shorter.pop();
        assert!(verify_inclusion(all[position], index, head, &inclusion(shorter)).is_err());

        let mut longer = generated.nodes().to_vec();
        longer.push(TreeHead::empty().root());
        assert_eq!(
            verify_inclusion(all[position], index, head, &inclusion(longer)),
            Err(InclusionVerificationError::MalformedProof)
        );
    }

    let index = LeafIndex::new(3);
    let generated = inclusion_proof(&all, index).expect("valid proof");
    assert!(verify_inclusion(all[3], LeafIndex::new(4), head, &generated).is_err());
    let forged_head = TreeHead::try_from_parts(head.size(), leaf_hash(b"forged").digest())
        .expect("nonempty head");
    assert_eq!(
        verify_inclusion(all[3], index, forged_head, &generated),
        Err(InclusionVerificationError::RootMismatch)
    );
}

#[test]
fn inclusion_import_and_range_checks_cover_empty_and_maximal_trees() {
    let only = [leaf_hash(b"only")];
    let empty = inclusion(Vec::new());
    assert_eq!(inclusion_proof(&only, LeafIndex::new(0)), Ok(empty.clone()));
    assert_eq!(
        verify_inclusion(only[0], LeafIndex::new(0), tree_head(&only), &empty),
        Ok(())
    );
    assert_eq!(
        inclusion_proof(&[], LeafIndex::new(0)),
        Err(InclusionProofError::IndexOutOfRange {
            index: LeafIndex::new(0),
            size: TreeSize::new(0),
        })
    );
    assert_eq!(
        inclusion_proof(&only, LeafIndex::new(1)),
        Err(InclusionProofError::IndexOutOfRange {
            index: LeafIndex::new(1),
            size: TreeSize::new(1),
        })
    );
    assert_eq!(
        verify_inclusion(only[0], LeafIndex::new(0), TreeHead::empty(), &empty),
        Err(InclusionVerificationError::IndexOutOfRange {
            index: LeafIndex::new(0),
            size: TreeSize::new(0),
        })
    );
    assert_eq!(
        InclusionProof::try_from(vec![
            TreeHead::empty().root();
            MAX_INCLUSION_PROOF_NODES + 1
        ]),
        Err(InclusionProofError::TooManyNodes {
            nodes: MAX_INCLUSION_PROOF_NODES + 1,
        })
    );

    let root = leaf_hash(b"only").digest();
    let maximal_head = TreeHead::try_from_parts(TreeSize::new(u64::MAX), root).expect("nonempty");
    assert_eq!(
        verify_inclusion(only[0], LeafIndex::new(u64::MAX), maximal_head, &empty),
        Err(InclusionVerificationError::IndexOutOfRange {
            index: LeafIndex::new(u64::MAX),
            size: TreeSize::new(u64::MAX),
        })
    );
}

#[test]
fn inclusion_verifies_maximal_tree_paths_without_overflow() {
    let leaf = leaf_hash(b"leaf");
    let sibling = leaf_hash(b"subtree").digest();
    let size = TreeSize::new(u64::MAX);
    for (index, path_len, sibling_on_left) in [
        (LeafIndex::new(0), 64, false),
        (LeafIndex::new(u64::MAX - 1), 63, true),
    ] {
        let nodes = inclusion(vec![sibling; path_len]);
        let root = (0..path_len).fold(leaf.digest(), |root, _| {
            if sibling_on_left {
                node_hash(&sibling, &root)
            } else {
                node_hash(&root, &sibling)
            }
        });
        let head = TreeHead::try_from_parts(size, root).expect("nonempty");
        assert_eq!(verify_inclusion(leaf, index, head, &nodes), Ok(()));

        let shorter = inclusion(nodes.nodes()[..path_len - 1].to_vec());
        assert_eq!(
            verify_inclusion(leaf, index, head, &shorter),
            Err(InclusionVerificationError::MalformedProof)
        );
    }
}

proptest::proptest! {
    #[test]
    fn inclusion_round_trips_random_entries_and_rejects_nonminimal_paths(
        entries in proptest::collection::vec(
            proptest::collection::vec(proptest::prelude::any::<u8>(), 0..32),
            1..257,
        ),
        position in proptest::prelude::any::<usize>(),
    ) {
        let leaves: Vec<_> = entries.iter().map(|entry| leaf_hash(entry)).collect();
        let position = position % leaves.len();
        let index = LeafIndex::new(position as u64);
        let head = tree_head(&leaves);
        let generated = inclusion_proof(&leaves, index).unwrap();
        proptest::prop_assert_eq!(
            verify_inclusion(leaves[position], index, head, &generated),
            Ok(()),
        );
        if !generated.nodes().is_empty() {
            let shortened = inclusion(generated.nodes()[..generated.nodes().len() - 1].to_vec());
            proptest::prop_assert_eq!(
                verify_inclusion(leaves[position], index, head, &shortened),
                Err(InclusionVerificationError::MalformedProof),
            );
        }
        let mut extended = generated.into_nodes().into_vec();
        extended.push(TreeHead::empty().root());
        proptest::prop_assert_eq!(
            verify_inclusion(leaves[position], index, head, &inclusion(extended)),
            Err(InclusionVerificationError::MalformedProof),
        );
    }
}

#[test]
fn fixed_sha256_tree_answers_match() {
    let all = rfc_example_leaves();
    assert_eq!(
        hex(TreeHead::empty().root()),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        hex(all[0].digest()),
        "96a296d224f285c67bee93c30f8a309157f0daa35dc5b87e410b78630a09cfc7"
    );
    assert_eq!(
        hex(tree_head(&all[..2]).root()),
        "a20bf9a7cc2dc8a08f5f415a71b19f6ac427bab54d24eec868b5d3103449953a"
    );
    assert_eq!(
        hex(tree_head(&all[..4]).root()),
        "9bcd51240af4005168f033121ba85be5a6ed4f0e6a5fac262066729b8fbfdecb"
    );
    assert_eq!(
        hex(tree_head(&all).root()),
        "3560191803028444b232018ac047fdb561c09c23a7a6876c85e08b5e4d48e9f3"
    );
}

#[test]
fn rfc_seven_leaf_consistency_paths_match() {
    // RFC 9162 Section 2.1.5 names these nodes. Their digests were
    // derived independently from single-byte entries d0 through d6.
    let all = rfc_example_leaves();
    let cases: &[(usize, &[&str])] = &[
        (
            3,
            &[
                "fcf0a6c700dd13e274b6fba8deea8dd9b26e4eedde3495717cac8408c9c5177f",
                "583c7dfb7b3055d99465544032a571e10a134b1b6f769422bbb71fd7fa167a5d",
                "a20bf9a7cc2dc8a08f5f415a71b19f6ac427bab54d24eec868b5d3103449953a",
                "89c929834ed1459b07f65b5e1a2143a8cf5d8efdf30f49ffffa328bb1d9133bb",
            ],
        ),
        (
            4,
            &["89c929834ed1459b07f65b5e1a2143a8cf5d8efdf30f49ffffa328bb1d9133bb"],
        ),
        (
            6,
            &[
                "4b8c129ed14cce2c08cfc6766db7f8cdb133b5f698b8de3d5890ea7ff7f0a8d1",
                "40d88127d4d31a3891f41598eeed41174e5bc89b1eb9bbd66a8cbfc09956a3fd",
                "9bcd51240af4005168f033121ba85be5a6ed4f0e6a5fac262066729b8fbfdecb",
            ],
        ),
    ];

    let later = tree_head(&all);
    for (prefix, expected) in cases {
        let generated = consistency_proof(&all, nonzero(*prefix)).expect("valid RFC proof");
        assert_eq!(proof_hex(&generated), *expected);
        assert_eq!(
            verify_consistency(tree_head(&all[..*prefix]), later, &generated),
            Ok(())
        );
    }
}

#[test]
fn domain_separation_holds_at_the_smallest_tree() {
    let entry = b"entry";
    assert_ne!(
        leaf_hash(entry).digest(),
        Sha256Digest::from_bytes(Sha256::digest(entry).into())
    );
    let pair = [leaf_hash(b"a"), leaf_hash(b"b")];
    assert_eq!(tree_head(&pair[..1]).root(), pair[0].digest());
    assert_ne!(tree_head(&pair).root(), leaf_hash(b"ab").digest());
}

#[test]
fn heads_follow_the_recursive_definition() {
    let all = leaves(7);
    let left = node_hash(
        &node_hash(&all[0].digest(), &all[1].digest()),
        &node_hash(&all[2].digest(), &all[3].digest()),
    );
    let right = node_hash(
        &node_hash(&all[4].digest(), &all[5].digest()),
        &all[6].digest(),
    );
    assert_eq!(tree_head(&all).root(), node_hash(&left, &right));
}

#[test]
fn every_strict_prefix_of_every_small_tree_proves_consistent() {
    for total in 2..=64usize {
        let all = leaves(total);
        let later = tree_head(&all);
        for prefix in 1..total {
            let earlier = tree_head(&all[..prefix]);
            let generated = consistency_proof(&all, nonzero(prefix)).expect("valid proof");
            assert_eq!(
                verify_consistency(earlier, later, &generated),
                Ok(()),
                "prefix {prefix} of {total} refused its own proof"
            );
        }
    }
}

#[test]
fn verifier_matches_the_iterator_reference() {
    for total in 2..=64usize {
        let all = leaves(total);
        let later = tree_head(&all);
        for prefix in 1..total {
            let earlier = tree_head(&all[..prefix]);
            let honest = consistency_proof(&all, nonzero(prefix)).expect("valid proof");
            let mut candidates = vec![honest.nodes().to_vec()];

            if honest.nodes().len() > 1 {
                candidates.push(honest.nodes()[..honest.nodes().len() - 1].to_vec());
            }

            let mut padded = honest.nodes().to_vec();
            padded.push(TreeHead::empty().root());
            candidates.push(padded);

            for position in 0..honest.nodes().len() {
                let mut mutated = honest.nodes().to_vec();
                mutated[position].0[position % SHA256_DIGEST_BYTES] ^= 1;
                candidates.push(mutated);
            }

            for nodes in candidates {
                let candidate = proof(nodes);
                assert_eq!(
                    verify_consistency(earlier, later, &candidate).is_ok(),
                    verify_consistency_iterator_reference(earlier, later, &candidate),
                    "verifier drifted for {prefix}/{total} with {} proof nodes",
                    candidate.nodes().len()
                );
            }
        }
    }
}

#[test]
fn rewritten_history_fails_verification() {
    for total in 2..=32usize {
        let all = leaves(total);
        let later = tree_head(&all);
        for prefix in 1..total {
            let mut forged = all[..prefix].to_vec();
            forged[0] = leaf_hash(b"forged");
            let generated = consistency_proof(&all, nonzero(prefix)).expect("valid proof");
            assert!(verify_consistency(tree_head(&forged), later, &generated).is_err());
        }
    }
}

#[test]
fn mutated_proof_nodes_fail_verification() {
    let all = leaves(13);
    let later = tree_head(&all);
    for prefix in 1..13usize {
        let earlier = tree_head(&all[..prefix]);
        let honest = consistency_proof(&all, nonzero(prefix)).expect("valid proof");
        for position in 0..honest.nodes().len() {
            let mut tampered = honest.nodes().to_vec();
            tampered[position].0[0] ^= 1;
            assert!(verify_consistency(earlier, later, &proof(tampered)).is_err());
        }
    }
}

#[test]
fn truncated_and_padded_proofs_are_malformed() {
    let all = leaves(11);
    let later = tree_head(&all);
    for prefix in 1..11usize {
        let earlier = tree_head(&all[..prefix]);
        let honest = consistency_proof(&all, nonzero(prefix)).expect("valid proof");

        let mut shorter = honest.nodes().to_vec();
        shorter.pop();
        if shorter.is_empty() {
            assert_eq!(ConsistencyProof::try_from(shorter), Err(ProofError::Empty));
        } else {
            assert!(verify_consistency(earlier, later, &proof(shorter)).is_err());
        }

        let mut longer = honest.nodes().to_vec();
        longer.push(TreeHead::empty().root());
        assert_eq!(
            verify_consistency(earlier, later, &proof(longer)),
            Err(VerificationError::MalformedProof)
        );
    }
}

#[test]
fn imported_states_enforce_structural_bounds() {
    assert_eq!(
        TreeHead::try_from_parts(
            TreeSize::new(0),
            Sha256Digest::from_bytes([0; SHA256_DIGEST_BYTES])
        ),
        Err(TreeHeadError::InvalidEmptyRoot)
    );
    assert_eq!(
        ConsistencyProof::try_from(Vec::new()),
        Err(ProofError::Empty)
    );
    assert_eq!(
        ConsistencyProof::try_from(vec![
            TreeHead::empty().root();
            MAX_CONSISTENCY_PROOF_NODES + 1
        ]),
        Err(ProofError::TooManyNodes {
            nodes: MAX_CONSISTENCY_PROOF_NODES + 1
        })
    );
}

#[test]
fn proof_generation_rejects_non_strict_ranges() {
    let all = leaves(7);
    for prefix in [7usize, 8] {
        assert_eq!(
            consistency_proof(&all, nonzero(prefix)),
            Err(ProofError::InvalidRange {
                prefix: TreeSize::new(prefix as u64),
                total: TreeSize::new(7),
            })
        );
    }
}

#[test]
fn verification_rejects_non_strict_sizes() {
    let all = leaves(7);
    let later = tree_head(&all);
    let one_node = proof(vec![TreeHead::empty().root()]);

    assert_eq!(
        verify_consistency(TreeHead::empty(), later, &one_node),
        Err(VerificationError::InvalidSizeOrder {
            earlier: TreeSize::new(0),
            later: TreeSize::new(7),
        })
    );
    assert_eq!(
        verify_consistency(later, later, &one_node),
        Err(VerificationError::InvalidSizeOrder {
            earlier: TreeSize::new(7),
            later: TreeSize::new(7),
        })
    );
}

#[test]
fn maximal_tree_sizes_reject_malformed_proofs_without_panicking() {
    let root = Sha256Digest::from_bytes([0; SHA256_DIGEST_BYTES]);
    let maximal_path = proof(vec![root; MAX_CONSISTENCY_PROOF_NODES]);
    let cases = [
        (1 << 63, (1 << 63) + 1),
        ((1 << 63) + 1, u64::MAX),
        (u64::MAX - 1, u64::MAX),
    ];

    for (earlier_size, later_size) in cases {
        let earlier =
            TreeHead::try_from_parts(TreeSize::new(earlier_size), root).expect("nonempty");
        let later = TreeHead::try_from_parts(TreeSize::new(later_size), root).expect("nonempty");
        assert!(verify_consistency(earlier, later, &maximal_path).is_err());
    }
}

#[test]
fn verification_distinguishes_root_mismatches() {
    let all = rfc_example_leaves();
    let earlier = tree_head(&all[..3]);
    let later = tree_head(&all);
    let generated = consistency_proof(&all, nonzero(3)).expect("valid proof");
    let forged_root = leaf_hash(b"forged").digest();

    let forged_earlier = TreeHead::try_from_parts(earlier.size(), forged_root).expect("nonempty");
    assert_eq!(
        verify_consistency(forged_earlier, later, &generated),
        Err(VerificationError::EarlierRootMismatch)
    );

    let forged_later = TreeHead::try_from_parts(later.size(), forged_root).expect("nonempty");
    assert_eq!(
        verify_consistency(earlier, forged_later, &generated),
        Err(VerificationError::LaterRootMismatch)
    );
}

#[test]
fn digest_hex_matches_fixed_answers_and_ignores_flags() {
    let empty = TreeHead::empty().root();
    let spelled = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
    assert_eq!(format!("{empty:x}"), spelled);
    assert_eq!(format!("{empty:#x}"), spelled);
    assert_eq!(format!("{empty:>80x}"), spelled);
    assert_eq!(Sha256Digest::from_lower_hex(spelled), Ok(empty));
    for (byte, digit) in [(0x00, "0"), (0xff, "f")] {
        let digest = Sha256Digest::from_bytes([byte; SHA256_DIGEST_BYTES]);
        assert_eq!(format!("{digest:x}"), digit.repeat(64));
        assert_eq!(Sha256Digest::from_lower_hex(&digit.repeat(64)), Ok(digest));
    }
}

#[test]
fn digest_hex_refuses_every_noncanonical_spelling() {
    let spelled = hex(TreeHead::empty().root());
    let mut one_upper = spelled.clone();
    one_upper.replace_range(10..11, "C");
    let cases = [
        (String::new(), DigestHexError::InvalidLength { length: 0 }),
        (
            spelled[1..].to_string(),
            DigestHexError::InvalidLength { length: 63 },
        ),
        (
            format!("{spelled}0"),
            DigestHexError::InvalidLength { length: 65 },
        ),
        (
            format!("{spelled}\n"),
            DigestHexError::InvalidLength { length: 65 },
        ),
        (
            format!("0x{spelled}"),
            DigestHexError::InvalidLength { length: 66 },
        ),
        (
            format!("0x{}", &spelled[2..]),
            DigestHexError::InvalidDigit { index: 1 },
        ),
        (
            format!(" {}", &spelled[1..]),
            DigestHexError::InvalidDigit { index: 0 },
        ),
        (
            format!("{}\n", &spelled[..63]),
            DigestHexError::InvalidDigit { index: 63 },
        ),
        (
            spelled.to_uppercase(),
            DigestHexError::InvalidDigit { index: 0 },
        ),
        (one_upper, DigestHexError::InvalidDigit { index: 10 }),
        (
            format!("{}g", &spelled[..63]),
            DigestHexError::InvalidDigit { index: 63 },
        ),
        (
            format!("\u{e9}{}", &spelled[2..]),
            DigestHexError::InvalidDigit { index: 0 },
        ),
    ];
    for (text, expected) in cases {
        assert_eq!(
            Sha256Digest::from_lower_hex(&text),
            Err(expected),
            "{text:?}"
        );
    }
}

#[test]
fn tree_size_parses_exactly_its_display_spelling() {
    for leaves in [0, 1, 9, 10, u64::MAX] {
        assert_eq!(leaves.to_string().parse(), Ok(TreeSize::new(leaves)));
    }
    let cases = [
        ("", TreeSizeParseError::Empty),
        ("+0", TreeSizeParseError::InvalidDigit { index: 0 }),
        ("+1", TreeSizeParseError::InvalidDigit { index: 0 }),
        ("-0", TreeSizeParseError::InvalidDigit { index: 0 }),
        (" 1", TreeSizeParseError::InvalidDigit { index: 0 }),
        ("1 ", TreeSizeParseError::InvalidDigit { index: 1 }),
        ("1\n", TreeSizeParseError::InvalidDigit { index: 1 }),
        ("1_000", TreeSizeParseError::InvalidDigit { index: 1 }),
        ("0x1", TreeSizeParseError::InvalidDigit { index: 1 }),
        ("\u{661}", TreeSizeParseError::InvalidDigit { index: 0 }),
        ("00", TreeSizeParseError::LeadingZero),
        ("01", TreeSizeParseError::LeadingZero),
        ("18446744073709551616", TreeSizeParseError::Overflow),
        ("99999999999999999999", TreeSizeParseError::Overflow),
        ("00000000000000000000", TreeSizeParseError::LeadingZero),
        (
            "1234567890123456789x",
            TreeSizeParseError::InvalidDigit { index: 19 },
        ),
    ];
    for (text, expected) in cases {
        assert_eq!(text.parse::<TreeSize>(), Err(expected), "{text:?}");
    }
}

/// No `u64` has more than 20 digits, so longer text is refused by length
/// alone, ahead of every refusal that would read it.
#[test]
fn tree_size_refuses_overlong_text_before_reading_it() {
    let cases = [
        "123456789012345678901".to_owned(),
        "000000000000000000000".to_owned(),
        "12345678901234567890x".to_owned(),
        "+12345678901234567890".to_owned(),
        "9".repeat(1 << 16),
        format!("{}x", "9".repeat(1 << 16)),
    ];
    for text in cases {
        assert_eq!(
            text.parse::<TreeSize>(),
            Err(TreeSizeParseError::TooLong { length: text.len() }),
            "{} bytes",
            text.len()
        );
    }
    assert_eq!(u64::MAX.to_string().len(), 20);
}

proptest::proptest! {
    #[test]
    fn digest_hex_round_trips_every_digest(
        bytes in proptest::prelude::any::<[u8; SHA256_DIGEST_BYTES]>(),
    ) {
        let digest = Sha256Digest::from_bytes(bytes);
        let spelled = format!("{digest:x}");
        proptest::prop_assert_eq!(&spelled, &hex(digest));
        proptest::prop_assert_eq!(Sha256Digest::from_lower_hex(&spelled), Ok(digest));
    }

    #[test]
    fn digest_hex_refuses_any_single_noncanonical_character(
        bytes in proptest::prelude::any::<[u8; SHA256_DIGEST_BYTES]>(),
        index in 0..SHA256_HEX_DIGITS,
        replacement in proptest::prelude::any::<char>(),
    ) {
        let mut spelled = format!("{:x}", Sha256Digest::from_bytes(bytes));
        spelled.replace_range(index..=index, replacement.encode_utf8(&mut [0; 4]));
        let parsed = Sha256Digest::from_lower_hex(&spelled);
        if matches!(replacement, '0'..='9' | 'a'..='f') {
            let digest = parsed.unwrap();
            proptest::prop_assert_eq!(format!("{digest:x}"), spelled);
        } else if replacement.is_ascii() {
            proptest::prop_assert_eq!(parsed, Err(DigestHexError::InvalidDigit { index }));
        } else {
            proptest::prop_assert_eq!(
                parsed,
                Err(DigestHexError::InvalidLength {
                    length: SHA256_HEX_DIGITS - 1 + replacement.len_utf8(),
                })
            );
        }
    }

    #[test]
    fn digest_hex_accepts_only_canonical_text(
        text in "[0-9a-fA-F x+-]{62,66}|\\PC{0,70}",
    ) {
        let canonical = text.len() == SHA256_HEX_DIGITS
            && text.bytes().all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'));
        match Sha256Digest::from_lower_hex(&text) {
            Ok(digest) => {
                proptest::prop_assert!(canonical);
                proptest::prop_assert_eq!(format!("{digest:x}"), text);
            }
            Err(_) => proptest::prop_assert!(!canonical),
        }
    }

    #[test]
    fn tree_size_round_trips_every_u64(leaves in proptest::prelude::any::<u64>()) {
        let size = TreeSize::new(leaves);
        proptest::prop_assert_eq!(size.to_string().parse(), Ok(size));
    }

    #[test]
    fn tree_size_refuses_signed_padded_and_zero_led_spellings(
        leaves in proptest::prelude::any::<u64>(),
        pad in proptest::sample::select(vec![" ", "\t", "\n", "\u{a0}", "\u{3000}"]),
    ) {
        let spelled = leaves.to_string();
        for text in [
            format!("+{spelled}"),
            format!("-{spelled}"),
            format!("0{spelled}"),
            format!("{pad}{spelled}"),
            format!("{spelled}{pad}"),
        ] {
            proptest::prop_assert!(text.parse::<TreeSize>().is_err(), "{:?}", text);
        }
    }

    #[test]
    fn tree_size_accepts_only_display_spellings(text in "[+ 0-9-]{0,22}|\\PC{0,24}") {
        let display = text.parse::<u64>().is_ok_and(|leaves| leaves.to_string() == text);
        proptest::prop_assert_eq!(text.parse::<TreeSize>().is_ok(), display);
    }
}
