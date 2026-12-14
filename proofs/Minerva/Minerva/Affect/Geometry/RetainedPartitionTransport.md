# Transporting retained partitions

[`RetainedPartitionTransport.lean`](RetainedPartitionTransport.lean) strengthens
the pointwise reconstruction in
[`RetainedPartition`](RetainedPartition.md) to an isomorphism of full evidence
algebras. It reuses the existing `Algebra.product` of cell-determined
subalgebras; it introduces no parallel evidence carrier or product operation.

```text
partitionAlgebraIso o X :
  X ≅ Algebra.product (fun label : ULift (Fin n) =>
    ((cell o label.down).determined X).algebra)
```

The index `ULift` only aligns universes with the existing product API.
`splitHom` factors each cell cut through its determined subalgebra using
`Algebra.Sub.lift`, then uses `Algebra.productLift`. `partsEquiv` is the existing
`partitionEquiv` with this lifted index. Its inverse selects the fixed part at
the actual retained tag. `partitionAlgebraIso_reconstruct` exposes that formula.
`Monad.Algebra.isoMk` certifies the inverse's full action law from the full split
map and carrier equivalence.

`reconstruct_map` proves that moving all fixed parts along any world arrow and
then reconstructing equals moving the complete reconstructed value.
`reconstruct_action` proves the same compatibility for the entire
future-profile algebra action. This is stronger than a pointwise roundtrip or
preservation of binary joins. No nonbottom or label-realization premise is
needed; those belong to mask-operator faithfulness. At each context element
exactly one retained cell is active and all other fixed parts are bottom.
The result does not claim that arbitrary computation products preserve joint
evidence, or that a tag-only observation reconstructs its omitted payload.

Pure context substitution is the existing `Algebra.reindex` along a natural
map `σ : Δ ⟶ Γ`. `cell_cut_substitute` specializes the previously proved
full-cut reindex law. `cellSubstituteIso` and `partsSubstituteIso` transport the
existing cell subalgebras and their product while retaining the underlying
full values. The two commuting squares are equalities of full algebra maps:

```text
reindex σ (splitHom o X) ; partsSubstituteIso.hom
  = splitHom (substitute σ o) (reindex σ X)

partsSubstituteIso.hom ; partitionAlgebraIso(substitute σ o, reindex σ X).inv
  = reindex σ (partitionAlgebraIso(o, X).inv)
```

`split_substitute` and `reconstruct_substitute` certify these equations.
They require no injectivity premise on `σ`. They concern the reindexed target
algebra; they do not reconstruct source context coordinates erased by `σ`.
Neither statement admits arbitrary effectful substitutions or supplies a dCBPV
elaboration rule.

[`RetainedPartitionTransportExamples.lean`](RetainedPartitionTransportExamples.lean)
builds separately. An actual false-to-true world advance preserves
reconstruction while retaining tag and payload. The inhabited free algebra
example checks full future-profile action. A natural projection merges two
Boolean payload values while preserving the tag; both full algebra-map squares
still commute for the reindexed target algebra.

A source adapter can now use a natural full-algebra isomorphism rather than only
rebuilding a carrier equivalence at each world. It must still establish the
invariant readout, exact source encoding, and source correspondence. In
particular, a Vav partial-bit adapter must use the actual
[`RecordSigma.read_returns`](../../../../Vav/Vav/RecordRead.lean) evidence when
restricting its `Result (Option Bool)` readout to the three successful
observations. Failure and divergence alternatives cannot be silently mapped to
`none`. Source lowering, runtime adequacy and dCBPV sequencing remain separate
obligations. Every public declaration has a compiler-checked axiom guard.
