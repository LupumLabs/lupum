# Titania correspondence

This subject states the meaning of the generated consistency verifier
`tree.verify_consistency` over the pinned Charon/Aeneas extraction of the
`titania` crate (`MinervaExtract/Titania`, roots `tree_head`,
`consistency_proof` and `verify_consistency`, with `empty_digest`, `leaf_hash`
and `node_hash` opaque). It relates the generated verifier to the kernel
verifier `verify` of `MinervaOrder.HistoryTree`. See
[the extraction lane](../../../../MinervaExtract/README.md) for the generated
files, the external models and the two recorded repairs.

| Leaf | Content |
| --- | --- |
| `Transport` | `WalkRel`, `runWalk_rel`, `walkAccept_rel` and `verify_rel`. The walk, walk acceptance and `verify` transport along each bi-unique relation that the node hashes respect, on every input. Generic in both carriers; no generated code. |
| `Loop` | `LoopInv`, `LoopExit` and `verifyConsistencyLoop_spec`. The generated loop is `runWalk` over generated digests from every start state with the cursor in range. It never fails, and the slice length minus the cursor decreases. |
| `Verifier` | The transfer theorem, the generated-digest form, totality, the one failure, the size refusals, exact length and the machine-width form. |
| `Entry` | `verifyConsistency_generated_agreement`, `verifyConsistency_explainEntries` and `treeHead_taggedTreeRoot`. K3 and the entry-level binding at generated acceptance, and the later-head premise from the generated `tree.tree_head`. |

Dependency boundary: `Transport` imports `MinervaOrder.HistoryTreeCompleteness`;
`Loop` imports `Titania.Proofs` (the generated graph, the intrinsic models, the
relations and the premise structures); `Verifier` imports `Loop`, `Transport`
and `MinervaOrder.HistoryTreeWidth`; `Entry` imports `Verifier` and
`MinervaOrder.HistoryTreeEntryBinding`. `check_titania_owners` in
`proofs/verify-lean.sh` pins the leaf inventory and these imports. No leaf
declares an axiom. Every public value of each leaf has an exact axiom guard;
the counts are in `module-guard-counts.tsv`. A guard lists the foundations and
at most the opaque hash boundaries of `MinervaExtract/Titania/FunsExternal.lean`.
Each theorem of `Loop` and `Verifier`, and each value of `Entry`, lists
`tree.node_hash`, because the generated verifier calls it; `treeHead_taggedTreeRoot` also lists
`tree.empty_digest` and `tree.leaf_hash`, because it takes
`DigestHashRefinement` and `LeafHashRefinement`.

## Premises

The relations and premise structures are in `Titania.Proofs`. `TreeHeadRel`
relates a generated head to a statement root and a leaf count, and `SliceRel`
relates the generated node slice to a statement proof, digest by digest.
`NodeHashRefinement hash` states that the opaque `tree.node_hash` succeeds and
refines `nodeHash hash`. The verifier reads no other hash boundary, so
`tree.empty_digest` is not a premise. `nodeHashRefinement` projects
`DigestHashRefinement` onto it. `LeafHashRefinement hash` states the same for
the opaque `tree.leaf_hash` and `leafHash hash`; no generated body calls the
leaf hash, and only `treeHead_taggedTreeRoot` takes this premise.

## Theorems

- `verifyConsistency_ok_iff`: for every generated input, under `TreeHeadRel`
  for both heads, `SliceRel` for the proof and `NodeHashRefinement hash`,
  `tree.verify_consistency earlier later proof = ok (.Ok ())` holds exactly
  when `m < n ∧ verify (nodeHash hash) m n earlierRoot laterRoot proof'`. The
  conjunct `m < n` is the house policy for equal sizes: the generated callee
  refuses them, and `verify` accepts an empty proof between equal heads.
- `verifyConsistency_ok_iff_of_nonempty`: for a nonempty node slice, the Rust
  type invariant, the conjunct drops.
- `verifyConsistency_ok_iff_generated`: the same statement over generated
  digests, for each node function that the opaque node hash returns.
  `verifyConsistency_spec` gives the `ok` verdict when the prefix is a power of
  two or the slice is nonempty.
- `verifyConsistency_total`: the generated verifier returns `ok` when the sizes
  are not strict, the prefix is a power of two, or the slice is nonempty.
- `verifyConsistency_empty_fails`: on an empty slice, at strict sizes whose
  prefix is not a power of two, the generated verifier fails with
  `arrayOutOfBounds` at `nodes[0]`. With `verifyConsistency_total`, this is
  the only input class without an `ok` result. The Rust constructor of
  `ConsistencyProof` refuses an empty slice; the generated type does not keep
  that check.
- `verifyConsistency_ok_strict`: acceptance gives `1 ≤ m < n`.
- `verifyConsistency_equal_refuses`: equal sizes give `InvalidSizeOrder`.
- `verifyConsistency_wrong_length`: at `1 ≤ m < n`, a proof whose length is
  not `consistencyLength m n` is refused.
- `verifyConsistency_ok_iff_machine`: the right side as `machineVerify` over
  the 64-bit size registers.
- `verifyConsistency_generated_agreement`: K3 at generated acceptance. When the
  later head is related to the canonical head of statement leaf digests, an
  accepted run gives `.ok` (the claimed earlier root and proof are the
  generated transcript of the first `m` leaves) or `.bad`, a
  `VerifierCollisionTrace`: two distinct node inputs with one `nodeHash hash`
  output at one located step.
- `verifyConsistency_explainEntries`: `explainEntries` at generated acceptance.
  Against known earlier and later record lists, with the earlier records at the
  claimed earlier root, an accepted run gives `.ok` (the earlier records are
  the first `m` later records, and the proof is the generated proof) or `.bad`,
  an `EntryFailure` whose `collision` is two unequal byte strings with one
  `hash` output. The earlier record count is a result, not a premise.
- `treeHead_taggedTreeRoot`: under `DigestHashRefinement` and
  `LeafHashRefinement`, the generated `tree.tree_head` over the outputs of
  `tree.leaf_hash` for entry slices related to the records gives a head related
  to `taggedTreeRoot hash entries` and the record count, the later-head premise
  of `verifyConsistency_explainEntries`.

## Refusals at the Rust level

The middle column is the path of the generated code. Theorems fix the
`InvalidSizeOrder` rows and the `arrayOutOfBounds` row; for the other rows they
state only that the result is not `ok (Ok ())`.

| Input | Generated result | Kernel side |
| --- | --- | --- |
| `m = 0` or `n < m` | `ok (Err InvalidSizeOrder)` | `verify` is false |
| `m = n` | `ok (Err InvalidSizeOrder)` | `verify` accepts `[]` between equal heads; `m < n` is false |
| `m < n`, prefix not a power of two, empty slice | `fail arrayOutOfBounds` | `verify` is false |
| total register zero with nodes left | `ok (Err MalformedProof)` | `runWalk` is `none` |
| nodes end with a nonzero total register | `ok (Err MalformedProof)` | the final counter is not zero |
| earlier accumulator differs from the earlier root | `ok (Err EarlierRootMismatch)` | `walkAccept` is false |
| later accumulator differs from the later root | `ok (Err LaterRootMismatch)` | `walkAccept` is false |

## Not established

- The typed variant of each `Err` beyond `InvalidSizeOrder` is not stated.
- No statement bounds the probability of a SHA-256 collision. The collision
  extraction is constructive: a refuted agreement gives two unequal preimages
  with one output.
- SHA-256 conformance of the opaque hash boundaries is not proved;
  `NodeHashRefinement` is a premise.
- Charon/Aeneas translation adequacy, the two recorded repairs of
  `extract-titania.sh` and the executable models of `trailing_zeros`,
  `trailing_ones` and `is_power_of_two` are assumed. Claim
  `TITANIA-CONSISTENCY-GENERATED-MODEL` of `MinervaExtract/claims.json`
  records these assumptions and governs this subject.
- `verify_inclusion`, the extension module (`VerifiedExtension`,
  `HeadExtension`, `try_splice`) and the digest and size text codecs are not
  extracted.
- Native execution, rustc, LLVM and binary preservation are outside the
  statements.

## Verification

From `proofs/`: `./verify-lean.sh Titania Minerva.Verification.Titania.Entry`.
From the repository root: `cargo test --locked --test proof_hygiene` and
`cargo test --locked -p titania`. The generated model is checked by
`AENEAS_ROOT=<pinned checkout> proofs/MinervaExtract/extract-titania.sh`.
