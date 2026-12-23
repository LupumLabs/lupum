# dCBPV+ and mixed geometry

The architectural target is the existing dependent CBPV language. Vav is the
Rust language implementation being developed from the Lean semantic
exploration, with Charon/Aeneas extraction and correspondence proofs;
[its design](https://github.com/almanaculum/wills/blob/62a98688d75da9784de74eeb8cd9ef3b08da6e9b/docs/VAV_DESIGN.md) connects this work to rzk, Cubical Agda, and Rust.
`affect` mediates the pure and resource-sensitive judgments. Three crates carry
the current geometry and execution prototype. `affectus` owns the finite
indexing geometry: the simplex category,
the Cartesian cube category, and the nerve that compares them. `affectio` owns
the affine execution boundary: `Computation`, the sealed `Substitution` that
admits only `CubeMap`, and the constant-state reference model. `affect` is the
façade over both. The constant-state model and `FnOnce` wrapper are a bounded
execution prototype. They are not the language's value/computation model or
its dependent Kleisli extension.

## Equality and directed composition

A candidate semantic organization is a simplicial object in cubical sets:

```text
X : Δᵒᵖ → cSet
equivalently, X : (□ × Δ)ᵒᵖ → Set
```

Here `□` is a chosen cube category and `cSet = Set^(□ᵒᵖ)`. This describes the
underlying indexing, not yet a model of the language. Cubical fibrancy and
composition operations, suitable Segal conditions in the simplicial direction,
and their stability under substitution still need to be specified and proved.
Completeness/Rezk conditions are additional choices if equivalence of objects
is to agree with identity. Simplicial indexing alone does not make a type a
category, and it can also describe spaces in which all arrows are invertible.

The proposed roles are:

| Direction | Intended interpretation | Required evidence |
| --- | --- | --- |
| Cubical | Equality and transport of values, types, and computation witnesses | Admitted path/composition operations and their substitution laws |
| Simplicial | Potentially noninvertible computational composition or refinement | A specified arrow interpretation and compositional coherence |
| Mixed | Families of directed arrows varying over equality parameters | Compatibility of both actions and the relevant dependent lifting operations |

Operational reduction, program composition, and information refinement are
different candidate arrow interpretations. The evaluator must select which it
uses, or supply a relation between them. A two-simplex witnessing composition
does not assert that two effects commute. Reversible equality transport does
not reverse a resource transition.

The two-direction distinction has precedent in
[Riehl and Shulman's synthetic category theory](https://arxiv.org/abs/1705.07442).
[Weaver and Licata](https://dlicata.wescreates.wesleyan.edu/pubs/wl20bicubical/wl20bicubical.pdf)
give a constructive bicubical approach. These support investigating separate
path and arrow directions; neither establishes this particular mixed model or
its interpretation of dCBPV+.

The current `CubeSimplex` implements only the nerve of the Boolean cube poset.
Its two commuting actions are a useful finite comparison, not independent
homotopical and directed dimensions with the structure above. Its variance is
also not the carrier's. `map_cube` is covariant in `CubeMap` and `reindex` is
contravariant in `SimplexMap`, so `d ↦ N({0 < 1}^d)` is a functor
`□ × Δᵒᵖ → Set`, while the carrier above is a presheaf on `□ × Δ`. The
variance-correct comparison is the nerve and realization adjunction that this
functor induces between cubical sets and simplicial sets. A later mixed
geometry must not silently upgrade `CubeSimplex` to either stronger meaning.

## What Affect must mediate

For each pure context `Γ`, the language needs a value category `V_Γ`, a
computation category `C_Γ`, comprehension, and an indexed adjunction
`F_Γ ⊣ U_Γ`. For a context substitution `σ : Δ → Γ`, its comparisons must be
typed separately:

```text
σ_C* F_Γ ≅ F_Δ σ_V*
σ_V* U_Γ ≅ U_Δ σ_C*
```

Their identity/composition coherence and compatibility with unit and counit
are obligations. The monad `T_Γ = U_Γ F_Γ` is derived from this structure.
Neither its existence nor geometric coherence alone supplies the extra
dependent Kleisli extension of
[dCBPV+](https://arxiv.org/abs/1603.04298).

Dependent sequencing must retain the continuation's actual context. A
schematic substitution law is:

```text
σ*(dlet m k) ≃ dlet (σ*m) (σ_m* k)
```

`σ_m` is the induced map on the returned support or comprehension context of
`m`. Both sides must be placed in the same result family using explicit
comparisons before asserting equality. Reindexing `k` with only the original
base map loses its dependence on the returned value and witness. The same
discipline applies to a dependent tail telescope and to intermediate resource
states.

The execution boundary also needs a distinction between reusable descriptions
and affine captured computations. In ordinary CBPV, a thunk `U B` inhabits the
value fragment. Identifying every such value with the present `FnOnce` wrapper
would conflict with unrestricted contraction of value variables. We must
choose a resource discipline: for example, reusable pure descriptions supplied
with capabilities at execution, or a separate affine context/thunk type for
captured capabilities. `Computation` currently implements only the latter
kind of ownership behavior, without a corresponding language judgment.

For a successful execution, a useful target *schema* retains:

```text
input:   γ : Γ, r : R(γ), admitted computation c
output:  a : A(γ), r' : R'(γ,a), w : W(γ,r,c,a,r')
```

The witness names the actual returned value and state. An evaluator must also
specify domain refusal with its returned state, outer failure, divergence, and
empty choice where admitted. Those cases cannot be collapsed into an absent
success. This schema alone is neither an evaluation rule nor dependent
Kleisli extension. Cubical transport must preserve these subjects; geometric
copying supplies no permission to duplicate a live resource.

## Objectwise finite subsets do not preserve filling

Let `C(Bool)` be the vertex-coskeletal cubical object: an `n`-cube is a Boolean
labeling of the `2^n` vertices, restricted by precomposition. A compatible open
box whose faces cover every vertex has a filler in `C(Bool)`: read the labels
off the faces. Let
`P_f C(Bool)` take finite sets of labelings at each dimension, with image
restrictions. It has a compatible open 3-box with no filler: omit the face
`z = 1`, require equal labels at the two `z = 1` vertices of the faces `x = 0`,
`y = 1`, and `x = 1`, and unequal labels at those of `y = 0`. Every shared edge
receives all four label pairs, so the box is compatible. Any labeling in a
filler satisfies three equalities and one inequality around the top square, so
a filler is empty, but its image on `z = 0` must be all sixteen labelings. The
test `objectwise_finite_subsets_lose_an_open_box_filler` in
[affectus/tests/geometry.rs](../affectus/tests/geometry.rs) states the box
with `CubeMap` face inclusions and checks all 256 labelings.

The consequence is narrow. A finite-set effect applied objectwise to cube
representatives is not an endofunctor on fibrant objects. This does not rule
out a finite-subset type constructed
internally, for example a Kuratowski-finite HIT, which is fibrant by
construction. On that route the world-indexed tail is a product over an
internal poset of sets, and the open obligations are again the dependent
extension below and decidable equality of the value fibers.

## Representation isomorphisms before higher paths

The first construction keeps the ordinary set-valued identity and adds declared
representation isomorphisms `e : A ≅ A'` of value families, natural in worlds,
with telescope and motive comparisons that respect the signed transports. A
certificate is a commuting square: two programs and two such isomorphisms with
equal reencoded composites. This is a strict double category with programs
horizontal and isomorphisms vertical. Its cubical direction is a groupoid
nerve. It is a certificate format, not a fibrant cubical model, and it needs
no Kan, Segal, or univalence condition.

Equivariance of the dependent extension under `e` follows from existing
theorems. With the labels of [proofs/MinervaOrder/README.md](../proofs/MinervaOrder/README.md):
instantiate K4 at the Kleisli map `g = η ∘ e`; the unit law K1 turns the
pulled-back extension into the reencoded body; compose with K3 for the motive
comparison and with the admitted negative-map law S1 for the telescope
comparison. Each factor is mechanized:
[FutureEvidenceNestedExtension](../proofs/MinervaOrder/MinervaOrder/FutureEvidenceNestedExtension.lean)
(K4),
[FutureEvidenceDependentExtensionMaps](../proofs/MinervaOrder/MinervaOrder/FutureEvidenceDependentExtensionMaps.lean)
(K3), and
[FutureEvidenceTailSubstitution](../proofs/MinervaOrder/MinervaOrder/FutureEvidenceTailSubstitution.lean)
(S1). The composite is not yet assembled in Lean.

Escalate to a simplicial object in a structured cubical model only when a
source example needs a non-identity path between complete program composites.
Escalate to a bicubical directed model only when constructive directed universe
transport is a program operation and the signed families fit its variance
classes. Before either, decide whether witness identity is rigid or transported,
and whether the directed arrows are programs or behavior inclusions: the signed
transports live over inclusion, which is a thin category, while program
composition is not.

## Connect to the existing language work

The first semantic adapters should use the repository's established subjects:

- [FutureEvidenceIndexed](../proofs/MinervaOrder/MinervaOrder/FutureEvidenceIndexed.lean)
  and [FutureEvidenceAlgebra](../proofs/MinervaOrder/MinervaOrder/FutureEvidenceAlgebra.lean)
  for ordinary context substitution and computation algebras.
- [RestrictedEvidenceSupportedLet](../proofs/MinervaOrder/MinervaOrder/RestrictedEvidenceSupportedLet.lean)
  for continuation support, lifted substitution, and supported sequencing.
- [FutureEvidenceDependentExtension](../proofs/MinervaOrder/MinervaOrder/FutureEvidenceDependentExtension.lean)
  for the signed dependent-extension construction with its stated family
  premises, rather than an unrestricted extension assumption.
- [FutureEvidenceNestedExtension](../proofs/MinervaOrder/MinervaOrder/FutureEvidenceNestedExtension.lean)
  and [FutureEvidenceBaseExtension](../proofs/MinervaOrder/MinervaOrder/FutureEvidenceBaseExtension.lean)
  for changing-motive composition and ordinary base substitution of that
  extension.
- [ResultModel.Dependent](../proofs/MinervaExtract/ResultModel/Dependent.lean)
  for dependent sequencing over the pinned generated result carriers, retaining
  their distinct outcome branches.

These Lean results need explicit interpretation and correspondence to become
Agda or native Rust evidence. Their applicability conditions remain in force;
mixed geometry does not remove the existing powerset or quotient-descent
obstructions.

The next Vav language contact should take one admitted fragment of the existing
language, implement its value/computation and resource judgments, and establish
substitution plus preservation for its evaluator using the concrete Affectio
protocol where applicable. Its simplest dependent
sequence should return a value, a changed resource state, and a witness consumed
by the next stage. Geometric compatibility can then be checked on that subject.
The hybrid is a target for coherent semantics, not a prerequisite for defining
or running a small-step evaluator. General Kan/Segal structure and a full
dCBPV+ adequacy theorem remain further work.

## Lean module ownership

The Lean package is `Minerva`. Vav's semantic foundations remain here; language
ownership does not require renaming or duplicating the established proofs.
New effect semantics belong under
`Minerva.Affect`; its current `Indexed` and `DependentSequencing` modules
import the established evidence semantics without duplicating definitions or
changing their premises. Future finite geometry belongs in
`Minerva.Affect.Geometry`. Cross-domain semantic interpretations belong in
`Minerva.Integration`, and native implementation correspondence belongs in
`Minerva.Verification`. See the [public Lean module guide](../proofs/README.md).

The existing `MinervaOrder.*` declaration names and imports remain valid during
this gradual migration. These entry points add no Rust/Lean correspondence
claim and do not turn the constant-state prototype into dependent semantics.
