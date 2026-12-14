import Minerva.Affect.DependentCode.NestedCoherence
import Minerva.Affect.DependentCode.NestedInterpretationSubstitution
import MinervaOrder.FutureEvidenceDcbpvMinus

/-! The admitted finite lexical fragment in the chosen complete-profile minus model.
The model comprehension retains the original whole snapshot. Its full maps use
the selected signed families; ordinary model morphisms acquire no signed law.
Ordered source answers remain separate from their finite-set observation. -/

namespace Minerva.Integration.DependentCodeDcbpvMinus

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension
open Minerva.Affect Minerva.Affect.DependentCode
open scoped Classical

variable {C : Type} [Category C] {A : C ⥤ Type}

private theorem transpose_map {Γ : C ⥤ Type} {P Q : Algebra Γ.Elements}
    (t : (dcbpvMinus C).ComputationTerm P) (h : P ⟶ Q) :
    (dcbpvMinus C).termHomEquiv _ (t ≫ h) =
      (dcbpvMinus C).termHomEquiv _ t ≫ h.f := rfl

private theorem reindex_term_apply {D E : C ⥤ Type} (substitution : D ⟶ E)
    (P : Algebra E.Elements) (t : (dcbpvMinus C).ComputationTerm P) (x : D.Elements) :
    ((dcbpvMinus C).termHomEquiv _
        ((dcbpvMinus C).reindexComputationTerm substitution t)).app x PUnit.unit =
      ((dcbpvMinus C).termHomEquiv _ t).app ((CategoryOfElements.map substitution).obj x) PUnit.unit := by
  change t.f.app _ ((Behavior.pure (B := reindex substitution
    (FunctorToTypesUnit.unit : E.Elements ⥤ Type)) PUnit.unit).extendContext substitution) =
      t.f.app _ (Behavior.pure PUnit.unit)
  exact congrArg
    (fun profile : Behavior (FunctorToTypesUnit.unit : E.Elements ⥤ Type)
      ((CategoryOfElements.map substitution).obj x) => t.f.app _ profile)
    (Behavior.extendContext_pure (B := (FunctorToTypesUnit.unit : E.Elements ⥤ Type))
      substitution x PUnit.unit)

/-- This is the chosen model's actual comprehension of the snapshot value. -/
abbrev inputContext (ctx : Context) (outer : Formation.Tail A) : C ⥤ Type :=
  totalFunctor (Nested.snapshotValues ctx outer)

abbrev inputProjection (ctx : Context) (outer : Formation.Tail A) :
    inputContext ctx outer ⟶ totalFunctor outer.context :=
  totalProjection (Nested.snapshotValues ctx outer)

noncomputable abbrev target {ctx : Context} {code : Nested.Code}
    (_formed : Nested.Formed ctx code) (outer : Formation.Tail A) :
    (dcbpvMinus C).computations.Fiber (inputContext ctx outer) :=
  (Algebra.reindex (inputProjection ctx outer)).obj
    (monad.free.obj (Nested.snapshotValues (code.finalContext ctx) outer))

/-- Feed the actual generic snapshot through the constructed signed map, then transpose. -/
noncomputable def term {ctx : Context} {code : Nested.Code}
    (formed : Nested.Formed ctx code) (clock : C ⥤ Nat) (outer : Formation.Tail A) :
    (dcbpvMinus C).ComputationTerm (target formed outer) :=
  ((dcbpvMinus C).termHomEquiv _).symm
    ((dcbpvMinus C).comprehension.toCoherentComprehensionData.generic
        (Nested.snapshotValues ctx outer) ≫
      ((dcbpvMinus C).values.reindex (inputProjection ctx outer)).map
        (Nested.signed formed clock outer).map ≫
      ((dcbpvMinus C).adjunction.right.comparison (inputProjection ctx outer)).hom.app
        (monad.free.obj (Nested.snapshotValues (code.finalContext ctx) outer)))

theorem term_transpose {ctx : Context} {code : Nested.Code}
    (formed : Nested.Formed ctx code) (clock : C ⥤ Nat) (outer : Formation.Tail A) :
    (dcbpvMinus C).termHomEquiv _ (term formed clock outer) =
      (dcbpvMinus C).comprehension.toCoherentComprehensionData.generic
          (Nested.snapshotValues ctx outer) ≫
        ((dcbpvMinus C).values.reindex (inputProjection ctx outer)).map
          (Nested.signed formed clock outer).map ≫
        ((dcbpvMinus C).adjunction.right.comparison (inputProjection ctx outer)).hom.app
          (monad.free.obj (Nested.snapshotValues (code.finalContext ctx) outer)) :=
  ((dcbpvMinus C).termHomEquiv _).apply_symm_apply _

/-- The free comparison is an algebra isomorphism, rather than a carrier equality. -/
theorem term_full {ctx : Context} {code : Nested.Code}
    (formed : Nested.Formed ctx code) (clock : C ⥤ Nat) (outer : Formation.Tail A) :
    term formed clock outer =
      ((dcbpvMinus C).adjunction.left.app (inputContext ctx outer)).map
          ((dcbpvMinus C).comprehension.toCoherentComprehensionData.generic
            (Nested.snapshotValues ctx outer)) ≫
        ((dcbpvMinus C).adjunction.left.comparison (inputProjection ctx outer)).inv.app
          (Nested.snapshotValues ctx outer) ≫
        ((dcbpvMinus C).computations.reindex (inputProjection ctx outer)).map
          (Nested.free formed clock outer).map := by
  apply ((dcbpvMinus C).termHomEquiv _).injective
  rw [term_transpose]
  unfold DcbpvMinus.termHomEquiv
  erw [Adjunction.homEquiv_naturality_left,
    (dcbpvMinus C).adjunction.transpose_reindex]
  congr 2
  exact congrArg (elementsPrecomp (inputProjection ctx outer)).map
    ((Algebra.homEquiv _ _).apply_symm_apply (Nested.signed formed clock outer).map).symm

theorem term_apply {ctx : Context} {code : Nested.Code}
    (formed : Nested.Formed ctx code) (clock : C ⥤ Nat) (outer : Formation.Tail A)
    (x : (totalFunctor outer.context).Elements) (snapshot : LawfulPackets ctx) :
    ((dcbpvMinus C).termHomEquiv _ (term formed clock outer)).app
        ⟨x.1, ⟨x.2, snapshot⟩⟩ PUnit.unit =
      (Nested.signed formed clock outer).map.app x snapshot := by
  rw [term_transpose]
  rfl

/-- All future components are the support of the complete independently interpreted list. -/
theorem term_future {ctx : Context} {code : Nested.Code}
    (formed : Nested.Formed ctx code) (clock : C ⥤ Nat) (outer : Formation.Tail A)
    {x y : (totalFunctor outer.context).Elements} (arrow : x ⟶ y)
    (snapshot : LawfulPackets ctx) :
    (((dcbpvMinus C).termHomEquiv _ (term formed clock outer)).app
        ⟨x.1, ⟨x.2, snapshot⟩⟩ PUnit.unit).app arrow =
      (Nested.queryDen formed snapshot (clock.obj y.1)).toFinset := by
  rw [term_apply]
  exact Nested.signed_future formed clock outer arrow snapshot

/-- The retained source table acts on whole snapshots; constant signed transport supplies compatibility. -/
def snapshotMap {source destination : Context} (table : TypedSubst source destination)
    (outer : Formation.Tail A) :
    PositiveValueMap (Nested.snapshotFamily source outer) (Nested.snapshotFamily destination outer) where
  map := { app _ := ↾(Nested.pullSnapshot table), naturality _ _ _ := rfl }
  preserves := by ext x snapshot; rfl

def contextMap {source destination : Context} (table : TypedSubst source destination)
    (outer : Formation.Tail A) : inputContext source outer ⟶ inputContext destination outer :=
  totalNatTrans (snapshotMap table outer).map

theorem contextMap_projection {source destination : Context}
    (table : TypedSubst source destination) (outer : Formation.Tail A) :
    contextMap table outer ≫ inputProjection destination outer = inputProjection source outer := rfl

theorem contextMap_composition {source middle destination : Context}
    (first : TypedSubst source middle) (second : TypedSubst middle destination)
    (outer : Formation.Tail A) :
    contextMap (first.comp second) outer = contextMap first outer ≫ contextMap second outer := by
  ext world point
  exact congrArg (Sigma.mk point.1) (Nested.pullSnapshot_composition_eq first second point.2)

/-- The whole-record identity condition is visible at each actual comprehension point. -/
theorem contextMap_identity_iff {ctx : Context} (contextFormed : CtxOK ctx)
    (outer : Formation.Tail A) (world : C) (parent : (totalFunctor outer.context).obj world)
    (snapshot : LawfulPackets ctx) :
    (contextMap (TypedSubst.id contextFormed) outer).app world ⟨parent, snapshot⟩ =
        ⟨parent, snapshot⟩ ↔ snapshot.formed = contextFormed := by
  constructor
  · intro same
    apply (Nested.pullSnapshot_identity_iff contextFormed snapshot).mp
    exact eq_of_heq (Sigma.mk.inj same).2
  · intro aligned
    exact congrArg (Sigma.mk parent) ((Nested.pullSnapshot_identity_iff contextFormed snapshot).mpr aligned)

/-- Generator naturality is derived from the existing complete ordered substitution theorem. -/
theorem signed_square {source destination : Context} {code : Nested.Code}
    (formed : Nested.Formed destination code) (table : TypedSubst source destination)
    (clock : C ⥤ Nat) (outer : Formation.Tail A) :
    (Nested.signed (formed.subst table) clock outer).comp
        (snapshotMap (Nested.finalTable formed table) outer).free.toValue =
      (snapshotMap table outer).comp (Nested.signed formed clock outer) := by
  apply PositiveValueMap.ext
  ext x snapshot
  apply Behavior.ext
  intro y arrow
  exact Nested.signed_substitution formed table clock outer arrow snapshot

/-- The signed square holds on every complete input profile, by the free universal property. -/
theorem full_square {source destination : Context} {code : Nested.Code}
    (formed : Nested.Formed destination code) (table : TypedSubst source destination)
    (clock : C ⥤ Nat) (outer : Formation.Tail A) :
    (Nested.free (formed.subst table) clock outer).comp
        (snapshotMap (Nested.finalTable formed table) outer).free =
      (snapshotMap table outer).free.comp (Nested.free formed clock outer) := by
  apply PositiveMap.ext
  apply (Algebra.homEquiv _ _).injective
  ext x snapshot
  change ((Nested.free (formed.subst table) clock outer).map.f.app x (Behavior.pure snapshot)).map
      (snapshotMap (Nested.finalTable formed table) outer).map =
    (Nested.free formed clock outer).map.f.app x
      ((Behavior.pure snapshot).map (snapshotMap table outer).map)
  have pure := congrArg (fun h => h.app x snapshot) (unit_natural (snapshotMap table outer).map)
  change Behavior.pure (B := Nested.snapshotValues destination outer) (Nested.pullSnapshot table snapshot) =
    (Behavior.pure snapshot).map (snapshotMap table outer).map at pure
  rw [Nested.free_pure, ← pure, Nested.free_pure]
  exact congrArg (fun h => h.map.app x snapshot) (signed_square formed table clock outer)

theorem full_square_apply {source destination : Context} {code : Nested.Code}
    (formed : Nested.Formed destination code) (table : TypedSubst source destination)
    (clock : C ⥤ Nat) (outer : Formation.Tail A)
    (x : (totalFunctor outer.context).Elements) (profile : Behavior (Nested.snapshotValues source outer) x) :
    ((Nested.free (formed.subst table) clock outer).map.f.app x profile).map
        (snapshotMap (Nested.finalTable formed table) outer).map =
      (Nested.free formed clock outer).map.f.app x (profile.map (snapshotMap table outer).map) :=
  congrArg (fun h => h.map.f.app x profile) (full_square formed table clock outer)

/-- The actual model comparison for the commuting comprehension square. -/
noncomputable def substitutionComparison {source destination : Context}
    (table : TypedSubst source destination) (outer : Formation.Tail A)
    (P : Algebra (totalFunctor outer.context).Elements) :
    ((dcbpvMinus C).computations.reindex (inputProjection source outer)).obj P ≅
      ((dcbpvMinus C).computations.reindex (contextMap table outer)).obj
        (((dcbpvMinus C).computations.reindex (inputProjection destination outer)).obj P) :=
  eqToIso (congrArg (fun f => ((dcbpvMinus C).computations.reindex f).obj P)
      (contextMap_projection table outer).symm) ≪≫
    ((dcbpvMinus C).computations.composition (contextMap table outer)
      (inputProjection destination outer)).app P

/-- Typed substitution commutes with the chosen model term through its specified comparison. -/
theorem term_substitution {source destination : Context} {code : Nested.Code}
    (formed : Nested.Formed destination code) (table : TypedSubst source destination)
    (clock : C ⥤ Nat) (outer : Formation.Tail A) :
    term (formed.subst table) clock outer ≫
        ((dcbpvMinus C).computations.reindex (inputProjection source outer)).map
          (snapshotMap (Nested.finalTable formed table) outer).free.map ≫
        (substitutionComparison table outer
          (monad.free.obj (Nested.snapshotValues (code.finalContext destination) outer))).hom =
      (dcbpvMinus C).reindexComputationTerm (contextMap table outer) (term formed clock outer) := by
  apply ((dcbpvMinus C).termHomEquiv _).injective
  change @Eq ((FunctorToTypesUnit.unit : (inputContext source outer).Elements ⥤ Type) ⟶
    ((Algebra.reindex (contextMap table outer)).obj (target formed outer)).A) _ _
  ext point terminalPoint
  cases terminalPoint
  rcases point with ⟨world, parent, snapshot⟩
  have square := full_square_apply formed table clock outer ⟨world, parent⟩ (Behavior.pure snapshot)
  have pure := congrArg (fun h => h.app ⟨world, parent⟩ snapshot)
    (unit_natural (snapshotMap table outer).map)
  change Behavior.pure (B := Nested.snapshotValues destination outer) (Nested.pullSnapshot table snapshot) =
    (Behavior.pure snapshot).map (snapshotMap table outer).map at pure
  rw [Nested.free_pure, ← pure, Nested.free_pure] at square
  change (((dcbpvMinus C).termHomEquiv _ (term (formed.subst table) clock outer)).app
      ⟨world, ⟨parent, snapshot⟩⟩ PUnit.unit).map (snapshotMap (Nested.finalTable formed table) outer).map =
    ((dcbpvMinus C).termHomEquiv _
      ((dcbpvMinus C).reindexComputationTerm (contextMap table outer) (term formed clock outer))).app
        ⟨world, ⟨parent, snapshot⟩⟩ PUnit.unit
  have first := term_apply (formed.subst table) clock outer
    (⟨world, parent⟩ : (totalFunctor outer.context).Elements) snapshot
  have second := term_apply formed clock outer
    (⟨world, parent⟩ : (totalFunctor outer.context).Elements) (Nested.pullSnapshot table snapshot)
  have reindexed := reindex_term_apply (contextMap table outer) (target formed outer)
    (term formed clock outer) (⟨world, ⟨parent, snapshot⟩⟩ : (inputContext source outer).Elements)
  exact (congrArg (fun profile => profile.map (snapshotMap (Nested.finalTable formed table) outer).map)
    first).trans (square.trans (second.symm.trans reindexed.symm))

/-- Transpose the selected signed extension in the same minus model. -/
noncomputable def extensionTerm (ctx : Context) (outer : Formation.Tail A)
    (boundary : Body (monad.free.obj (Nested.snapshotValues ctx outer))) :
    (dcbpvMinus C).ComputationTerm (monad.free.obj (Nested.snapshotValues ctx outer)) :=
  ((dcbpvMinus C).termHomEquiv _).symm
    (DependentExtension.extend (Nested.snapshotFamily ctx outer).free boundary)

theorem extensionTerm_transpose (ctx : Context) (outer : Formation.Tail A)
    (boundary : Body (monad.free.obj (Nested.snapshotValues ctx outer))) :
    (dcbpvMinus C).termHomEquiv _ (extensionTerm ctx outer boundary) =
      DependentExtension.extend (Nested.snapshotFamily ctx outer).free boundary :=
  ((dcbpvMinus C).termHomEquiv _).apply_symm_apply _

/-- The ordinary model reindexing reads back exactly the supplied signed boundary. -/
theorem extensionTerm_unit (ctx : Context) (outer : Formation.Tail A)
    (boundary : Body (monad.free.obj (Nested.snapshotValues ctx outer))) :
    (dcbpvMinus C).termHomEquiv _
        ((dcbpvMinus C).reindexComputationTerm (unitLift outer.context)
          (extensionTerm ctx outer boundary)) = boundary := by
  rw [(dcbpvMinus C).termHomEquiv_reindex]
  change Functor.whiskerLeft (CategoryOfElements.map (unitLift outer.context))
    ((dcbpvMinus C).termHomEquiv _ (extensionTerm ctx outer boundary)) = boundary
  rw [extensionTerm_transpose]
  exact DependentExtension.unit_law (Nested.snapshotFamily ctx outer).free boundary

theorem extensionTerm_map {first second : Context} (outer : Formation.Tail A)
    (h : PositiveMap (Nested.snapshotFamily first outer).free (Nested.snapshotFamily second outer).free)
    (boundary : Body (monad.free.obj (Nested.snapshotValues first outer))) :
    extensionTerm first outer boundary ≫ h.map =
      extensionTerm second outer (mapBody h.map boundary) := by
  apply ((dcbpvMinus C).termHomEquiv _).injective
  rw [transpose_map, extensionTerm_transpose, extensionTerm_transpose]
  exact AlgebraicSection.extend_map_of_algebraic h boundary

/-- The full substitution square also commutes after the actual chosen extension. -/
theorem extensionTerm_substitution {source destination : Context} {code : Nested.Code}
    (formed : Nested.Formed destination code) (table : TypedSubst source destination)
    (clock : C ⥤ Nat) (outer : Formation.Tail A)
    (boundary : Body (monad.free.obj (Nested.snapshotValues source outer))) :
    extensionTerm source outer boundary ≫ (Nested.free (formed.subst table) clock outer).map ≫
        (snapshotMap (Nested.finalTable formed table) outer).free.map =
      extensionTerm destination outer (mapBody (snapshotMap table outer).free.map boundary) ≫
        (Nested.free formed clock outer).map := by
  have square := congrArg PositiveMap.map (full_square formed table clock outer)
  change (Nested.free (formed.subst table) clock outer).map ≫
      (snapshotMap (Nested.finalTable formed table) outer).free.map =
    (snapshotMap table outer).free.map ≫ (Nested.free formed clock outer).map at square
  change _ ≫ ((Nested.free (formed.subst table) clock outer).map ≫
    (snapshotMap (Nested.finalTable formed table) outer).free.map) = _
  exact (congrArg (fun h => extensionTerm source outer boundary ≫ h) square).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (fun h => h ≫ (Nested.free formed clock outer).map)
        (extensionTerm_map outer (snapshotMap table outer).free boundary)))

/-- Each existing lexical prefix uses this same model construction at its actual current base. -/
theorem prefix_term_future {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {R : Type} [Category R] {rootClock : R ⥤ Nat} {clock : C ⥤ Nat}
    {outer : Formation.Tail A} {snapshot : LawfulPackets ctx}
    {entered : R ⥤ (totalFunctor outer.context).Elements}
    {back : (totalFunctor outer.context).Elements ⥤ R}
    (coherent : Nested.PrefixCoherence formed rootClock clock outer snapshot entered back)
    {x y : R} (arrow : x ⟶ y) :
    (((dcbpvMinus C).termHomEquiv _ (term formed clock outer)).app
        ⟨(entered.obj x).1, ⟨(entered.obj x).2, snapshot⟩⟩ PUnit.unit).app (entered.map arrow) =
      (Nested.queryDen formed snapshot (rootClock.obj y)).toFinset := by
  rw [term_apply]
  exact coherent.future arrow

theorem prefix_extension {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {R : Type} [Category R] {rootClock : R ⥤ Nat} {clock : C ⥤ Nat}
    {outer : Formation.Tail A} {snapshot : LawfulPackets ctx}
    {entered : R ⥤ (totalFunctor outer.context).Elements}
    {back : (totalFunctor outer.context).Elements ⥤ R}
    (coherent : Nested.PrefixCoherence formed rootClock clock outer snapshot entered back)
    (boundary : Body (monad.free.obj (Nested.snapshotValues ctx outer))) :
    extensionTerm ctx outer boundary ≫ (Nested.free formed clock outer).map =
      extensionTerm (code.finalContext ctx) outer
        (mapBody (Nested.free formed clock outer).map boundary) := by
  apply ((dcbpvMinus C).termHomEquiv _).injective
  rw [transpose_map, extensionTerm_transpose, extensionTerm_transpose]
  exact coherent.preserves boundary

end Minerva.Integration.DependentCodeDcbpvMinus

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.inputContext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.inputContext

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.inputProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.inputProjection

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.target

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.term

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.term_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.term_transpose

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.term_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.term_full

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.term_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.term_apply

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.term_future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.term_future

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.snapshotMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.snapshotMap

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.contextMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.contextMap

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.contextMap_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.contextMap_projection

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.contextMap_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.contextMap_composition

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.contextMap_identity_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.contextMap_identity_iff

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.signed_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.signed_square

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.full_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.full_square

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.full_square_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.full_square_apply

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.substitutionComparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.substitutionComparison

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.term_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.term_substitution

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.extensionTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.extensionTerm

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.extensionTerm_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.extensionTerm_transpose

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.extensionTerm_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.extensionTerm_unit

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.extensionTerm_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.extensionTerm_map

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.extensionTerm_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.extensionTerm_substitution

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.prefix_term_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.prefix_term_future

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.prefix_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.prefix_extension
