# Restricted mask faithfulness

[`RetainedMaskKernel.lean`](RetainedMaskKernel.lean) adds two exact criteria to
the existing retained-partition interfaces. It adds no evidence carrier,
runtime constructor, or production operation.

`mask_cut_eq_iff` says that two Boolean masks have equal full-algebra cut
operators precisely when they agree on every label with an actual nonbottom
realization:

```text
∃ c : Γ.Elements, ∃ x : X.A.obj c,
  tag o c = label ∧ x ≠ Algebra.bottom X c
```

The operator kernel therefore depends on both the readout's realized labels
and the algebra's available evidence. A syntactic enum label or a bottom-only
realization supplies no separating witness. Reconstruction from the cell-fixed
parts still needs neither kind of witness.

`mask_operator_injective_substitute_iff` characterizes the operators after a
pure context map `σ : Δ ⟶ Γ`. Every syntactic label must have a nonbottom
witness at some image context `(CategoryOfElements.map σ).obj c`, with
`c : Δ.Elements`. The criterion uses the original target algebra `X` at that
image. Its proof reuses the existing full-cut reindex law to identify the
reindexed bottom. It requires no new context transport construction or
countermodel dependency.

Context-map injectivity compares context values. Mask-operator injectivity
compares Boolean functions on the retained labels. The examples make their
independence explicit on the existing inhabited free model:

| Pure context map | Context values | Surviving tags | Full reconstruction | Mask operators |
| --- | --- | --- | --- | --- |
| `selectZero` | Injective | Only tag 0 | Commutes | Faithfulness lost |
| Existing `forgetBit` | Noninjective | All three tags | Commutes | Faithfulness retained |

[`RetainedMaskKernelExamples.lean`](RetainedMaskKernelExamples.lean) uses the
existing constant contexts, full free algebra, reconstruction square, and
payload projection. `one_not_realized` exposes the missing image witness;
`faithful_before_collapsed_after` certifies the loss under an injective
restriction. `forgetBit_masks_faithful` verifies the exact positive criterion
for a noninjective projection. These examples build outside the public umbrella.

For a source adapter, the natural readout and reconstruction law are separate
from any claim that all source masks remain distinguishable after restricting
the admitted context. The latter needs the image witnesses in the theorem.
A Vav partial-bit adapter still needs the actual
[`RecordSigma.read_returns`](../../../../Vav/Vav/RecordRead.lean) proof when
restricting `Result (Option Bool)` to its three successful observations;
failure and divergence alternatives cannot be silently classified as `none`.
These criteria provide no source correspondence, native runtime adequacy, or
effectful/dCBPV substitution rule. Every declaration has a compiler-checked
axiom guard.
