# Finite retained partitions

[`RetainedPartition.lean`](RetainedPartition.lean) generalizes the invariant
Boolean readout to a retained tag in `Fin n`. The carrier remains the existing
natural-map type `Γ ⟶ const (ULift (Fin n))`; `ofEvaluation` requires the exact
transport equation at every world arrow. The module introduces no source
outcome type or new evidence algebra.

A Boolean `mask` of the tags is the existing `PersistentObservation.Observation`.
`phase` and singleton `cell` therefore use the existing future cosieve masks
and full-algebra cuts. `cell_cover` and `cell_disjoint` certify that every
context element belongs to exactly one cell. `mask_cut` and `cell_cut` are
identity on admitted tags and bottom otherwise. Composition gives context
substitution, with `mask_substitute` and `cell_substitute` proving its behavior.
These are retained observations, not causal past downsets, and mask complement
is not a claim about intuitionistic negation of arbitrary persistent phases.

`partitionEquiv o X c` has the exact carrier

```text
X.A.obj c ≃ ∀ label : Fin n, ((cell o label).determined X).carrier.obj c
```

Each component retains a fixed part of the complete algebra value. The inverse
selects the part at `tag o c`; `inactive_bottom` proves all other parts are
bottom. This requires neither a chosen finite join operation nor nonbottom
witnesses. There is no positivity assumption on `n`: the supplied readout at
`c` already supplies a tag. `groupedEquiv` reuses the existing Boolean gluing
equivalence for any regrouping mask. These are carrier equivalences at a given
context element, not new claims about computation products or independent
payload reconstruction from tags.

Operator faithfulness has a separate, exact boundary:
`mask_operator_injective_iff` proves that the map from *all syntactic masks* to
cut operators on `X` is injective precisely when every label has some context
element carrying that tag and some nonbottom `X` value there. A label absent
from the observed image, or realized only at bottom-only carriers, cannot be
distinguished by these operators. The witness need not exist at every context
element. `mask_same_on_image` gives an equality rule for masks that agree on
all observed tags.

[`RetainedPartitionExamples.lean`](RetainedPartitionExamples.lean) builds
separately from the umbrella. Three retained terminal labels accompany an
arbitrary payload; their partition reconstructs full evidence although the tag
projection merges distinct payloads. A natural `Option Bool` readout specializes
to the three labels `none`, `some false`, and `some true`, with exact fibers.
An unrealized third tag produces distinct masks with equal cuts on every
algebra. An inhabited free algebra with all three tags realizes faithful masks.
A readout into `Fin 0` is impossible on the example's inhabited context.

Two current source contacts explain the intended boundary:
[`affectio::desc::Outcome`](../../../../../affectio/src/desc.rs) retains
`Ok`, `Refusal`, or `Fault` together with history, resource, and trace;
[`Desc.RunResult`](../../../../MinervaExtract/Desc/Result.lean) classifies its
sequencing result while retaining the raw outcome and its admission proofs.
Neither is a tag-only carrier.
[`Vav.RecordSigma.read`](../../../../Vav/Vav/RecordRead.lean) proves a natural
indexed read into `Result (Option Bool)` and proves that these reads return.
The partial-bit example takes an already supplied natural `Option Bool`
readout; it does not erase source failure/divergence alternatives or implement
that extraction adapter. Adapters must establish their exact tag encoding,
transport law, and source correspondence separately; runtime adequacy and
dCBPV elaboration remain separate obligations. Every public declaration has a
compiler-checked axiom guard using the existing foundation.
