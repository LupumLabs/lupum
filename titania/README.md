# Titania

Titania implements two deterministic commitment primitives for Minerva's
assurance ledger:

- RFC 8785 JSON canonicalization over the ledger's integer-only value domain
- RFC 9162 Merkle tree heads, inclusion proofs, and consistency proofs

The crate performs no I/O and owns no ledger policy. Callers compose entries,
persist checkpoints, choose canonicalization limits, and map typed refusals at
their boundary.

The JCS API admits only integers in the interoperable safe-integer range and
requires explicit depth, node, and output-byte limits. Canonical values are
opaque, own their canonical UTF-8, and report bounded usage without exposing
their contents in debug output. Programmatic objects reject duplicate names
and establish RFC 8785 UTF-16 member order. Titania intentionally owns no raw
JSON parser or `serde_json::Value` adapter: parsing, duplicate-name rejection,
and schema validation precede construction of the typed canonical value.

The history-tree API keeps SHA-256 digests, leaf hashes, leaf indices, tree
heads, and bounded proof paths distinct. Tree heads bind roots to `u64` leaf
counts. Inclusion proofs establish that a leaf at an index belongs to a head;
the one-leaf path is empty. Consistency proofs use the strict RFC range
`0 < earlier < later`; equal checkpoints are compared directly.

```rust
use titania::tree::{inclusion_proof, leaf_hash, tree_head, verify_inclusion, LeafIndex};

let leaves = [leaf_hash(b"row 0"), leaf_hash(b"row 1")];
let head = tree_head(&leaves);
let index = LeafIndex::new(1);
let proof = inclusion_proof(&leaves, index).unwrap();
verify_inclusion(leaves[1], index, head, &proof).unwrap();
```

For a ledger, the bytes hashed above must follow its leaf-composition rules.
The verifier must obtain the expected tree head from a trusted checkpoint;
proof verification alone does not authenticate that head.

`VerifiedExtension::try_new` borrows a proof checked against exact earlier and
later heads, preserving typed verifier errors. `try_splice` concatenates two
verified paths into an owned, bounded proof when the entire shared head matches
and its size is a power of two. It distinguishes mismatched heads from an
unaligned join; the latter requires a separately obtained direct proof. See the
`try_splice` rustdoc example. `HeadExtension::try_new` classifies any pair of
heads: equal heads and growth from the empty tree take no proof, and strict
growth requires one that verifies. It refuses surplus and missing proofs, and
reports a fork or a shrink apart from a bad proof. These APIs establish no
checkpoint policy or head authenticity.

Digests format as 64 lowercase hex digits through `LowerHex` and parse back
with `Sha256Digest::from_lower_hex`. `TreeSize` parses exactly its decimal
`Display` form: no sign, whitespace, or leading zero. Both parsers refuse every
other spelling, judge the length before reading any byte, and never retain the
rejected text in their errors.

## Verification

```sh
cargo +1.98.0 test --locked
cargo +1.98.0 clippy --all-targets --locked -- -D warnings
```

## License

Licensed under either Apache License, Version 2.0 or the MIT license, at your
option.
