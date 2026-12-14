import MinervaOrder.FutureEvidenceSequencingBridge
import MinervaOrder.FutureEvidenceHistoryErasure
import MinervaOrder.FutureEvidenceLaxFull
import MinervaOrder.FutureEvidenceDiscardChart
import Minerva.Affect.Geometry
import Minerva.Affect.OrderedAggregate

/-!
# Parallel schema: worlds, topes, and ordered computation types

DESIGN SPECIFICATION, parallel to the supporting `DcbpvPlus.lean` inventory.
The `DcbpvPlusChallenge` target checks these declarations; it does not establish
the proposed language. Obligations remain prose until they have faithful types.
Start with `dCBPVplus/README.md` for the focused extension question.

The schema has three layers, and they are the layers that the verified library
already uses without naming them.

1. Worlds. A small category `C`. It is external: no term quantifies over arrows.
2. Topes. A tope is an upward closed class of worlds. It gives a cosieve at every
   world, and these cosieves are stable under restriction. Topes are closed under
   meet, join, top, and bottom. This is the logic of shape constraints.
3. Types over both. A value type is a diagram on `C`. A computation type is an
   ordered diagram with stable least future upper bounds. The profile monad is
   derived: its algebras are exactly these structures (`StableSuprema.algebra`,
   `StableSuprema.ofAlgebra`). No finite-powerset carrier is primitive.

The cut along a tope is a full idempotent endomorphism of every computation
type. Its fixed elements form a full subalgebra: the computations that are
determined by their obligations on the tope. The verified
`Tope.familyFixedIso` in `FutureEvidenceTopeExtension.lean` identifies this
subalgebra with compatible open data.
It selects the canonical least extension, not all extensions of a boundary
datum. No operation here needs arrows as terms; this does not preclude a
geometric organization by restriction, extension, gluing, and descent.

The three sequencing judgments and the two algebraic erasure certificates are
records over these layers. Each consumes the certificate that the verified
library proves necessary, and no judgment produces the certificate of another.
The third erasure certificate of `DcbpvPlus.lean`, a witness transport map, is a
value map between total diagrams. It acts on the result of `Produces` by
`FutureEvidence.map`, it consumes no algebra, and it is not a constructor of
`ErasureCertificate`.

 adds a separate research target: a relative display lift and a closed
geometric type fragment whose formation entails its dependent sequencing laws.
The existing `CompType` characterization is not the report's lower-profile
two-monad or its conditional algebra comparison. The obligation ledger below
separates that target from phase consolidation, A1, and extraction correspondence.
These comments introduce no new axiom, admitted constructor, or claim of a lift.
-/

namespace MinervaChallenge.DcbpvTopes

open CategoryTheory MinervaOrder FutureEvidence FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C]

/-! ## Layer 2: topes

The tope layer is verified in `FutureEvidenceTope`: topes, their cosieves, the cut along a tope
as a full idempotent endomorphism, the lattice laws of cuts, and the determined subalgebra.
Fullness as one inequality is verified in `FutureEvidenceLaxFull`. -/

#check @Tope
#check @Tope.cosieve_restrict
#check @Tope.cutHom
#check @Tope.cutHom_inter
#check @Tope.cutHom_comm
#check @Tope.cutHom_union
#check @Tope.determined
#check @Tope.determined_inter
#check @Tope.determined_free
#check @full_iff
#check @DependentHandler.ofLax

/-! The discard certificate is an equality of two cosieves at each profile:
the arrows that carry a displayed value and the arrows where the restriction is a
displayed return (`DiscardChart.safe_iff_cosieve_eq`). They have the `Cosieve`
type of `Tope.cosieve` and commute with restriction. They need not come from a
tope. -/

#check @DiscardChart.safe_iff_cosieve_eq
#check @DiscardChart.valueCosieve_restrict
#check @DiscardChart.returnCosieve_restrict

/-! ## Layer 3: computation types, without a primitive powerset -/

/-- A computation type: an ordered diagram with stable least future upper bounds. -/
structure CompType (C : Type u) [Category.{u} C] where
  order : OrderedDiagram C
  suprema : order.StableSuprema

/-- Every computation type is a full algebra, and every full algebra is a computation type. -/
noncomputable def CompType.algebra (K : CompType C) : Algebra C := K.suprema.algebra

noncomputable def CompType.ofAlgebra (X : Algebra C) : CompType C :=
  ⟨OrderedDiagram.ofAlgebra X, OrderedDiagram.StableSuprema.ofAlgebra X⟩

/-! ## The judgments, as records of the certificates they consume -/

variable {A D : C ⥤ Type u}

/-- Producing a witness: a strict program and a strict dependent continuation. The result is a
program into the total diagram. No certificate is consumed. -/
structure Produces (B : A.Elements ⥤ Type u) where
  program : Program D A
  continuation : Continuation B

noncomputable def Produces.result {B : A.Elements ⥤ Type u} (r : Produces (D := D) B) :
    Program D (totalFunctor B) :=
  Program.pairseq r.program r.continuation

/-- Enumerating witnesses: consumes an enumeration of the display. Coverage is a separate
proposition and is not a field. -/
structure Enumerates {E : C ⥤ Type u} (p : E ⟶ A) where
  program : Program D A
  enumeration : Enumeration p

/-- Resolving evidence: consumes a dependent handler. The result is an algebra element and no
tag. -/
structure Resolves (P : Algebra A.Elements) (Q : Algebra C) where
  program : Program D A
  reading : Section P.A
  handler : DependentHandler P Q

noncomputable def Resolves.result {P : Algebra A.Elements} {Q : Algebra C}
    (r : Resolves (D := D) P Q) : D ⟶ Q.A :=
  r.handler.seq r.program r.reading

/-- The algebraic erasure certificates, in increasing strength. A witness transport map is a
value map and is not listed here. -/
inductive ErasureCertificate (X : Algebra C) (H : C ⥤ Type u) : Type (u + 1)
  | invariantHandler {G Q : Algebra C} (I : HistoryInsertion X H G) (a : G ⟶ Q)
      (invariant : I.Invariant a) : ErasureCertificate X H
  | transparent (proof : Transparent X H) : ErasureCertificate X H

/-! ## Obligations of the schema -/

#check @LateWorld.aggregate_determined_after

/-! T1, discharged in the verified library. `FutureEvidence.Tope.familyFixedIso`
identifies the fixed algebra with compatible open families.
`FutureEvidence.Tope.restrictionAdjunction` and `extensionAdjunction` give both
adjunctions, with ambient composites equal to the cut and the identity.
The local schema above is not a new proof of those results.

T2, discharged for the verified `FutureEvidence.Tope` interface.
`Minerva.Affect.Geometry.Contextual.kernelEquality` lives over the kernel-pair
context. `equality_cosieve` and `equality_cut` identify merging, while
`kernelEquality_reindex` and `reindex_cut` prove pure substitution stability.
`subobjectEquiv` and `subobject_reindex` identify contextual phases and pullback;
both quantifier adjoints satisfy Beck-Chevalley for actual pure pullbacks.
These results do not identify the local illustrative record above with the library type.

T3, discharged. `FutureEvidence.Aggregate.canonical` constructs the coequalizer
of the existing `presentResolve`/`presentTag` pair in full algebras and applies
`Aggregate.ofCoequalizer`. This proves A1 of `DcbpvPlus.lean` (`aggregate_exists`)
in its declared universe, with no carrier quotient and no surjectivity premise.
Neither finite total support nor the finite-generator-cover hypothesis is
an assumption of the construction. Carrier surjectivity does not follow from
existence.

T4, discharged for the verified `FutureEvidence.Tope` and `Algebra` interfaces.
`Minerva.Affect.Geometry.Compatible.gluingIso` is the full-algebra restriction/join
isomorphism. `pullbackIsLimit` supplies the overlap pullback universal property;
`restrict_naturality` and `glue_naturality` give naturality under full maps.
`Geometry.GluingExamples` checks genuine overlap, disjointness, and top/bottom.
This implements the ledger in the verified library; it does not identify the
local illustrative `Tope` record above with the library's type. Finite gluing
alone does not prove arbitrary descent.

T5, discharged by `Minerva.Affect.Geometry.ClosedUnit.no_closed_unit`.
On 0 → 1 with the future-only phase and P = F1, every algebra action on the
prescribed ordinary closed diagram fails to make its prescribed unit full.
The theorem permits an arbitrary carrier isomorphism to that diagram.
`later_ne_empty`, `later_ne_now`, `now_ne_empty`, `later_fixed`, `now_not_fixed`,
and `same_open_restriction` distinguish all three profiles and fixed versus
arbitrary extensions. A different algebraic quotient is not excluded.

T6, discharged by `Minerva.Affect.OrderedAggregate.homOrderIso` and `desc_mono`.
`FullMap.sup` and `bottom` preserve the complete profile action; composition
preserves the binary joins. `restrict_le_iff` reflects order using aggregate
uniqueness. These results consume any supplied `Aggregate`; neither A1 nor
carrier surjectivity is assumed.

T7, direct descent, open. For algebras already over the coarse context, descend
an invariant family of full maps along pointwise surjective erasure. Prove
naturality, the complete action law, uniqueness, and pure base-change stability.
Internally chosen fibre representatives must give the same map by invariance;
no natural section of erasure is assumed. Derive the aggregate fold equation
only when an aggregate is supplied. This neither constructs a history nor
descends genuinely history-dependent types without type-level descent data.

G1 comparison, open. Formalize lower profiles and the composite
discrete/free adjunction comparison with the original value monad, including
multiplication. Do not identify the discrete and ordered second iterations
(already four versus three elements at one world on one generator). Keep the
algebra comparison conditional on persistent finite-generator covers; finite
factorization suffices in the report. The infinite fan refutes universal cover
existence, not by itself every possible algebra comparison.

G2, relative display lift, open. Specify the exact square class for pure
substitution, singleton specialization, and full dependent output graphs, with
identity/pasting closure. Noninjective pure substitution remains admitted by
actual pullback; the collapsing direct-image square is a separate negative
control. Check unit, multiplication, and continuation-map comparisons. The
report's vertical cartesian lift and objectwise cocartesian existence do not
establish these exact cross-base laws. Monotonicity gives only one action
inequality; full maps require the converse too.

G3, formation-and-closure pilot, open. Start from a nonconstant membership-like
positive motive B(R) = R and its free computation family, positive sums, and
products over static arguments. Prove nested sequencing/associativity from
formation and admitted maps, without a program-specific fusion certificate.
Keep static identity; dynamic positive equality witnesses need their own
formation theorem. Test further constructors explicitly, including thunking,
negative tails, phases, varying-domain products, aggregates, and erasure.
Retain the return-equality, destructive-transport, positive-unit, base-collapse,
and product-collision counterexamples. A successful fragment is not the
unchanged all-family CBPV+ model. Defer large syntax/global strictification.

R1, cube correspondence proved; simplex and nerve remain open.
`Minerva.Verification.Cube` identifies admitted production CubeMap records with
`Minerva.Affect.Geometry.Cube.Map` and proves evaluation, composition, identity,
and coordinate-access equations for their shared Aeneas translation. Exact
constructor admission supplies the axis bounds omitted by raw translated records.
The pure semantics includes contextual face pullback and full-algebra gluing.
Use the actual Affectus `SimplexMap` and `CubeSimplex` operations as further subjects;
their variance is cube-covariant and simplex-contravariant. Probe the pinned
Aeneas/Charon support before promising all const-generic/iterator roots. Relate
generated carriers under explicit well-formedness predicates to pure geometry
in `Minerva.Affect.Geometry`; put adapters under `Minerva.Verification`.
The semantic layer must not import extracted models.

R2, execution contact, open. Relate cube evaluation to Affectio's admitted
constant/axis description substitutions and reuse the existing Desc admission,
execution, trace, and authority theorems. Both stages of a bind use the same
substituted context. Sealed execution substitution admits cube maps only;
simplex maps do not gain an execution API from their geometric interpretation.
Cubical currently supplies the Boolean Agda contract frontend using Vav's
extracted lowerer; it does not yet own the cube implementation. Any eventual
geometry migration must preserve variance and dependency direction. An Agda
proof, source digest, or preparation record is not automatically Lean evidence.

The finite geometric boundary is now explicit in
`Minerva.Affect.Geometry.FiniteBoundary` and `Geometry.OpenBox`: exact face
images characterize filling, while the five-face Boolean example has matching
canonical edge images and no filler. `Geometry.CutCoherence` compares the two
three-swap pastings of phase cuts as full maps. Its final equality is
proof-irrelevant; a witness-bearing three-cell or general Squier completion
requires a separate model and theorem. Neither result identifies a geometric
tetrahedron with an independent higher transformation.

`Geometry.BoundaryErasure` adds a finite sufficient certificate for reflecting
fillers: commuting observation squares admit common lifts, and each prescribed
face set is saturated under erasure. The entire finite preimage supplies the
witnesses, with identity and composition laws and no chosen history section.
Noninjective examples pass. Collapsing the open-box labels to unit instead
passes surjectivity and local lifting but fails saturation and reflection.
This is not full-algebra handler descent or an effectful substitution rule.

Acceptance and evidence: `docs/dcbpv-phase-logic.typ` records completed T2;
`docs/dcbpv-phase-geometry.adoc` owns the completed T4/T5/T6 boundary; `docs/dcbpv-geometric-plus.adoc` retains the assessment,
G1–G3 pilot, R1–R2 extraction roadmap, and named negative controls. T3 is
discharged. T7 and G1–G3 are separate theorem boundaries. Every new proved
slice requires focused Lean verification, exact axiom guards, relevant broader
checks, progress notes, and Helen review. The challenge remains outside the
verified library; the named results are imported from that library. -/

end MinervaChallenge.DcbpvTopes
