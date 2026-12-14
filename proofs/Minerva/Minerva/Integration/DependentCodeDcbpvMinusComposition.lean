import Minerva.Integration.DependentCodeDcbpvMinus

/-! Composition and identity for substitution of the finite lexical fragment in the chosen
minus model. checker contract, report lines R:607-678.

C1 is the landed `term_substitution`: the substituted term, followed by the free map along
the final table and the specified comparison `substitutionComparison`, is the model
reindexing of the original term. This module writes that map as `resultComparison`
(`term_comparison`) and adds two laws.

C2 (`term_substitution_comp`). For tables `first` then `second`, the direct comparison of the
composite table, followed by the certificate `compositionCertificate`, equals the successive
comparisons. The certificate is data: the base-equality cast of `contextMap_composition`, then
the model's `computations.composition`, in the repository order
`reindex (σ ≫ τ) ≅ reindex τ ⋙ reindex σ`. The report writes `c_{σ,τ} : (σ ∘ τ)^* ≅ τ^* σ^*`, so
report `c_{σ,τ}` is repository `composition τ σ`. The equation holds on the original term only.
The full-algebra motive cocycle (report N7) is `DependentCodeDcbpvMinusCocycle.n7`. In this assembly the direct and
successive result objects are the same `target`, so the report's result certificate is the
identity; the content of C2 is the certificate on the reindexed side.

C3 (`term_substitution_id`). The identity table's comparison, followed by the certificate
`identityCertificate`, returns the original term. Its premise is `contextMap_id`: the identity
table acts as the identity on the actual comprehension. The landed `contextMap_identity_iff`
states this pointwise iff the snapshot is aligned (`snapshot.formed = contextFormed`).
`formation_unique` (in `Minerva.Affect.DependentCode.Formation`) proves that `CtxOK ctx` has
at most one element, so every snapshot is aligned (`snapshot_aligned`) and C3 holds without a
premise.

`bracketing_pin`: for three tables, both bracketings agree after their certificates.

No comparison normalizer and no canonical certificate tree are introduced. -/

namespace Minerva.Integration.DependentCodeDcbpvMinus

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension
open Minerva.Affect Minerva.Affect.DependentCode
open scoped Classical

/-! ## Every snapshot is aligned -/

/-- Every snapshot is aligned with every formation certificate of its context. -/
theorem snapshot_aligned {ctx : Context} (contextFormed : CtxOK ctx)
    (snapshot : LawfulPackets ctx) : snapshot.formed = contextFormed :=
  formation_unique _ _

/-! ## Model-level reindexing laws

`reindexComputationTerm_composition` and `reindexComputationTerm_identity` are general laws of
every `DcbpvMinus` model. They stay here because the flat `MinervaOrder` tree is closed to new
families. -/

section Model

variable {B : Type*} [Category B]

theorem reindexComputationTerm_map (M : DcbpvMinus B) {Δ Γ : B} (σ : Δ ⟶ Γ)
    {X Y : M.computations.Fiber Γ} (t : M.ComputationTerm X) (k : X ⟶ Y) :
    M.reindexComputationTerm σ (t ≫ k) =
      M.reindexComputationTerm σ t ≫ (M.computations.reindex σ).map k := by
  unfold DcbpvMinus.reindexComputationTerm
  rw [Functor.map_comp]
  simp only [Category.assoc]
  rfl

theorem reindexComputationTerm_cast (M : DcbpvMinus B) {Δ Γ : B} {σ σ' : Δ ⟶ Γ} (same : σ = σ')
    {X : M.computations.Fiber Γ} (t : M.ComputationTerm X) :
    M.reindexComputationTerm σ t ≫
        eqToHom (congrArg (fun f => (M.computations.reindex f).obj X) same) =
      M.reindexComputationTerm σ' t := by
  subst same
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
/-- The model reindexing of computation terms respects the composition comparison. -/
theorem reindexComputationTerm_composition (M : DcbpvMinus B) {Δ Γ Ξ : B} (σ : Δ ⟶ Γ)
    (τ : Γ ⟶ Ξ) {X : M.computations.Fiber Ξ} (t : M.ComputationTerm X) :
    M.reindexComputationTerm (σ ≫ τ) t ≫ (M.computations.composition σ τ).hom.app X =
      M.reindexComputationTerm σ (M.reindexComputationTerm τ t) := by
  apply (M.termHomEquiv _).injective
  unfold DcbpvMinus.termHomEquiv
  rw [Adjunction.homEquiv_naturality_right]
  change M.termHomEquiv _ (M.reindexComputationTerm (σ ≫ τ) t) ≫ _ =
    M.termHomEquiv _ (M.reindexComputationTerm σ (M.reindexComputationTerm τ t))
  rw [M.termHomEquiv_reindex, M.termHomEquiv_reindex, M.termHomEquiv_reindex]
  rw [Category.assoc, M.adjunction.right.composition σ τ X,
    ← Category.assoc (M.reindexValueTerm (σ ≫ τ) _), M.reindexValueTerm_composition σ τ]
  unfold DcbpvMinus.reindexValueTerm
  simp only [Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The model reindexing of computation terms respects the identity comparison. -/
theorem reindexComputationTerm_identity (M : DcbpvMinus B) {Γ : B}
    {X : M.computations.Fiber Γ} (t : M.ComputationTerm X) :
    M.reindexComputationTerm (𝟙 Γ) t ≫ (M.computations.identity Γ).hom.app X = t := by
  apply (M.termHomEquiv _).injective
  unfold DcbpvMinus.termHomEquiv
  rw [Adjunction.homEquiv_naturality_right]
  change M.termHomEquiv _ (M.reindexComputationTerm (𝟙 Γ) t) ≫ _ = M.termHomEquiv _ t
  rw [M.termHomEquiv_reindex, Category.assoc, M.adjunction.right.identity Γ X]
  exact M.reindexValueTerm_identity _

end Model

variable {C : Type} [Category C] {A : C ⥤ Type}

/-! ## C1 as a returned comparison -/

/-- The C1 comparison of one table: the free map along the final table, then the specified
model comparison. -/
noncomputable def resultComparison {source destination : Context} {code : Nested.Code}
    (formed : Nested.Formed destination code) (table : TypedSubst source destination)
    (outer : Formation.Tail A) :
    target (formed.subst table) outer ⟶
      ((dcbpvMinus C).computations.reindex (contextMap table outer)).obj (target formed outer) :=
  ((dcbpvMinus C).computations.reindex (inputProjection source outer)).map
      (snapshotMap (Nested.finalTable formed table) outer).free.map ≫
    (substitutionComparison table outer
      (monad.free.obj (Nested.snapshotValues (code.finalContext destination) outer))).hom

/-- C1, landed as `term_substitution`, with the comparison as one map. -/
theorem term_comparison {source destination : Context} {code : Nested.Code}
    (formed : Nested.Formed destination code) (table : TypedSubst source destination)
    (clock : C ⥤ Nat) (outer : Formation.Tail A) :
    term (formed.subst table) clock outer ≫ resultComparison formed table outer =
      (dcbpvMinus C).reindexComputationTerm (contextMap table outer) (term formed clock outer) :=
  term_substitution formed table clock outer

/-! ## C2 -/

/-- The composition certificate: the base-equality cast of `contextMap_composition`, then the
model composition comparison. -/
noncomputable def compositionCertificate {source middle destination : Context}
    (first : TypedSubst source middle) (second : TypedSubst middle destination)
    (outer : Formation.Tail A) (P : (dcbpvMinus C).computations.Fiber (inputContext destination outer)) :
    ((dcbpvMinus C).computations.reindex (contextMap (first.comp second) outer)).obj P ≅
      ((dcbpvMinus C).computations.reindex (contextMap first outer)).obj
        (((dcbpvMinus C).computations.reindex (contextMap second outer)).obj P) :=
  eqToIso (congrArg (fun f => ((dcbpvMinus C).computations.reindex f).obj P)
      (contextMap_composition first second outer)) ≪≫
    ((dcbpvMinus C).computations.composition (contextMap first outer)
      (contextMap second outer)).app P

/-- The certificate moves the direct reindexing of any term to the successive reindexing. -/
theorem reindex_composite {source middle destination : Context}
    (first : TypedSubst source middle) (second : TypedSubst middle destination)
    (outer : Formation.Tail A) {P : (dcbpvMinus C).computations.Fiber (inputContext destination outer)}
    (t : (dcbpvMinus C).ComputationTerm P) :
    (dcbpvMinus C).reindexComputationTerm (contextMap (first.comp second) outer) t ≫
        (compositionCertificate first second outer P).hom =
      (dcbpvMinus C).reindexComputationTerm (contextMap first outer)
        ((dcbpvMinus C).reindexComputationTerm (contextMap second outer) t) := by
  unfold compositionCertificate
  rw [Iso.trans_hom, eqToIso.hom, ← Category.assoc,
    reindexComputationTerm_cast (dcbpvMinus C) (contextMap_composition first second outer) t]
  exact reindexComputationTerm_composition (dcbpvMinus C) _ _ t

/-- C2. The direct comparison of the composite table, then the certificate, equals the
successive comparisons, on the original term. -/
theorem term_substitution_comp {source middle destination : Context} {code : Nested.Code}
    (formed : Nested.Formed destination code) (first : TypedSubst source middle)
    (second : TypedSubst middle destination) (clock : C ⥤ Nat) (outer : Formation.Tail A) :
    term (formed.subst (first.comp second)) clock outer ≫
        resultComparison formed (first.comp second) outer ≫
          (compositionCertificate first second outer (target formed outer)).hom =
      term ((formed.subst second).subst first) clock outer ≫
        resultComparison (formed.subst second) first outer ≫
          ((dcbpvMinus C).computations.reindex (contextMap first outer)).map
            (resultComparison formed second outer) := by
  rw [← Category.assoc, term_comparison, reindex_composite, ← Category.assoc, term_comparison,
    ← reindexComputationTerm_map, term_comparison]

/-- Both routes of C2 are the successive model reindexing of the original term. -/
theorem term_substitution_comp_reindex {source middle destination : Context} {code : Nested.Code}
    (formed : Nested.Formed destination code) (first : TypedSubst source middle)
    (second : TypedSubst middle destination) (clock : C ⥤ Nat) (outer : Formation.Tail A) :
    term (formed.subst (first.comp second)) clock outer ≫
        resultComparison formed (first.comp second) outer ≫
          (compositionCertificate first second outer (target formed outer)).hom =
      (dcbpvMinus C).reindexComputationTerm (contextMap first outer)
        ((dcbpvMinus C).reindexComputationTerm (contextMap second outer)
          (term formed clock outer)) := by
  rw [← Category.assoc, term_comparison, reindex_composite]

/-! ## C3 -/

/-- The identity table acts as the identity on the actual comprehension. -/
theorem contextMap_id {ctx : Context} (contextFormed : CtxOK ctx) (outer : Formation.Tail A) :
    contextMap (TypedSubst.id contextFormed) outer = 𝟙 (inputContext ctx outer) := by
  ext world point
  rcases point with ⟨parent, snapshot⟩
  exact (contextMap_identity_iff contextFormed outer world parent snapshot).mpr
    (snapshot_aligned contextFormed snapshot)

/-- The landed alignment iff, read at the whole comprehension: the identity table is the
identity exactly when every snapshot is aligned. -/
theorem contextMap_id_iff {ctx : Context} (contextFormed : CtxOK ctx) (outer : Formation.Tail A) :
    contextMap (TypedSubst.id contextFormed) outer = 𝟙 (inputContext ctx outer) ↔
      ∀ (world : C) (_ : (totalFunctor outer.context).obj world)
        (snapshot : LawfulPackets ctx), snapshot.formed = contextFormed := by
  constructor
  · intro same world parent snapshot
    apply (contextMap_identity_iff contextFormed outer world parent snapshot).mp
    exact congrArg (fun f : inputContext ctx outer ⟶ inputContext ctx outer =>
      f.app world ⟨parent, snapshot⟩) same
  · intro _
    exact contextMap_id contextFormed outer

/-- The identity certificate: the base-equality cast of `contextMap_id`, then the model identity
comparison. -/
noncomputable def identityCertificate {ctx : Context} (contextFormed : CtxOK ctx) (outer : Formation.Tail A)
    (P : (dcbpvMinus C).computations.Fiber (inputContext ctx outer)) :
    ((dcbpvMinus C).computations.reindex (contextMap (TypedSubst.id contextFormed) outer)).obj P ≅
      P :=
  eqToIso (congrArg (fun f => ((dcbpvMinus C).computations.reindex f).obj P)
      (contextMap_id contextFormed outer)) ≪≫
    ((dcbpvMinus C).computations.identity (inputContext ctx outer)).app P

/-- The identity certificate returns any reindexed term to the term. -/
theorem reindex_identity {ctx : Context} (contextFormed : CtxOK ctx) (outer : Formation.Tail A)
    {P : (dcbpvMinus C).computations.Fiber (inputContext ctx outer)}
    (t : (dcbpvMinus C).ComputationTerm P) :
    (dcbpvMinus C).reindexComputationTerm (contextMap (TypedSubst.id contextFormed) outer) t ≫
        (identityCertificate contextFormed outer P).hom = t := by
  unfold identityCertificate
  rw [Iso.trans_hom, eqToIso.hom, ← Category.assoc,
    reindexComputationTerm_cast (dcbpvMinus C) (contextMap_id contextFormed outer) t]
  exact reindexComputationTerm_identity (dcbpvMinus C) t

/-- C3. The identity table's comparison, then the identity certificate, returns the original
term. -/
theorem term_substitution_id {ctx : Context} {code : Nested.Code}
    (formed : Nested.Formed ctx code) (contextFormed : CtxOK ctx)
    (clock : C ⥤ Nat) (outer : Formation.Tail A) :
    term (formed.subst (TypedSubst.id contextFormed)) clock outer ≫
        resultComparison formed (TypedSubst.id contextFormed) outer ≫
          (identityCertificate contextFormed outer (target formed outer)).hom =
      term formed clock outer := by
  rw [← Category.assoc, term_comparison, reindex_identity]

/-! ## Three tables -/

/-- Both bracketings of three tables agree after their certificates, on the original term. -/
theorem bracketing_pin {source first second destination : Context} {code : Nested.Code}
    (formed : Nested.Formed destination code) (σ : TypedSubst source first)
    (τ : TypedSubst first second) (υ : TypedSubst second destination)
    (clock : C ⥤ Nat) (outer : Formation.Tail A) :
    term (formed.subst ((σ.comp τ).comp υ)) clock outer ≫
        resultComparison formed ((σ.comp τ).comp υ) outer ≫
          (compositionCertificate (σ.comp τ) υ outer (target formed outer)).hom ≫
            (compositionCertificate σ τ outer
              (((dcbpvMinus C).computations.reindex (contextMap υ outer)).obj
                (target formed outer))).hom =
      term (formed.subst (σ.comp (τ.comp υ))) clock outer ≫
        resultComparison formed (σ.comp (τ.comp υ)) outer ≫
          (compositionCertificate σ (τ.comp υ) outer (target formed outer)).hom ≫
            ((dcbpvMinus C).computations.reindex (contextMap σ outer)).map
              (compositionCertificate τ υ outer (target formed outer)).hom := by
  have left := term_substitution_comp_reindex formed (σ.comp τ) υ clock outer
  have right := term_substitution_comp_reindex formed σ (τ.comp υ) clock outer
  rw [← Category.assoc (resultComparison formed ((σ.comp τ).comp υ) outer),
    ← Category.assoc (term _ clock outer), left, reindex_composite,
    ← Category.assoc (resultComparison formed (σ.comp (τ.comp υ)) outer),
    ← Category.assoc (term _ clock outer), right,
    ← reindexComputationTerm_map, reindex_composite]

end Minerva.Integration.DependentCodeDcbpvMinus

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.snapshot_aligned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.snapshot_aligned

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.reindexComputationTerm_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.reindexComputationTerm_map

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.reindexComputationTerm_cast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.reindexComputationTerm_cast

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.reindexComputationTerm_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.reindexComputationTerm_composition

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.reindexComputationTerm_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.reindexComputationTerm_identity

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.resultComparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.resultComparison

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.term_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.term_comparison

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.compositionCertificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.compositionCertificate

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.reindex_composite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.reindex_composite

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.term_substitution_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.term_substitution_comp

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.term_substitution_comp_reindex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.term_substitution_comp_reindex

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.contextMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.contextMap_id

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.contextMap_id_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.contextMap_id_iff

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.identityCertificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.identityCertificate

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.reindex_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.reindex_identity

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.term_substitution_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.term_substitution_id

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.bracketing_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.bracketing_pin
