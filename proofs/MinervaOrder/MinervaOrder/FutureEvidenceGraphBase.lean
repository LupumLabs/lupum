import MinervaOrder.FutureEvidenceRecordBase
import MinervaOrder.FutureEvidenceLiftedFree

/-! Ordinary base comparison is algebraic on the full common record graph. -/

namespace MinervaOrder.FutureEvidence.RecordControl

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement Assignment

universe u

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u} (θ : D ⟶ E)
  {A : E.Elements ⥤ Type u} (view : Readout A)

noncomputable def freeBaseIso :
    monad.free.obj (record (baseReadout θ view)) ≅
      (Algebra.liftReindex θ (baseLift θ view)).obj (monad.free.obj (record view)) :=
  monad.free.mapIso (recordBaseIso θ view) ≪≫
    (Algebra.liftedFreeIso θ (baseLift θ view) (record view)).symm

noncomputable def graphBaseMap : FutureEvidence.diagram (record (baseReadout θ view)) ⟶
    baseValues θ view ⋙ FutureEvidence.diagram (record view) :=
  (freeBaseIso θ view).hom.f

noncomputable def graphBase (x : (totalFunctor (context (baseReadout θ view))).Elements) :
    Graph (baseReadout θ view) x ≃ Graph view ((baseValues θ view).obj x) where
  toFun := (graphBaseMap θ view).app x
  invFun := (freeBaseIso θ view).inv.f.app x
  left_inv Z := congrArg (fun f => f.f.app x Z) (freeBaseIso θ view).hom_inv_id
  right_inv Z := congrArg (fun f => f.f.app x Z) (freeBaseIso θ view).inv_hom_id

theorem graphBase_action (x : (totalFunctor (context (baseReadout θ view))).Elements)
    (Z : Behavior (FutureEvidence.diagram (record (baseReadout θ view))) x) :
    graphBase θ view x Z.join =
      ((Algebra.liftReindex θ (baseLift θ view)).obj (monad.free.obj (record view))).a.app x
        (Z.map (freeBaseIso θ view).hom.f) :=
  Algebra.hom_action (freeBaseIso θ view).hom x Z

theorem graphBase_restrict {x y : (totalFunctor (context (baseReadout θ view))).Elements}
    (h : x ⟶ y) (Z : Graph (baseReadout θ view) x) :
    graphBase θ view y (Z.restrict h) =
      (graphBase θ view x Z).restrict ((baseValues θ view).map h) := by
  exact (graphBaseMap θ view).naturality_apply h Z

theorem graphBase_precompose (x : (totalFunctor (context (baseReadout θ view))).Elements)
    (Z : Graph (baseReadout θ view) x) :
    (graphBase θ view x Z).precompose (baseValues θ view) =
      Z.map (recordBaseIso θ view).hom :=
  congrArg (fun f => f.app x (Z.map (recordBaseIso θ view).hom))
    (liftedContextIso θ (baseLift θ view) (record view)).inv_hom_id

open scoped Classical in
theorem graphBase_future {x y : (totalFunctor (context (baseReadout θ view))).Elements}
    (h : x ⟶ y) (Z : Graph (baseReadout θ view) x) :
    (graphBase θ view x Z).app ((baseValues θ view).map h) =
      (Z.app h).image ((recordBaseIso θ view).hom.app y) :=
  congrArg (fun Q => Q.app h) (graphBase_precompose θ view x Z)

theorem graphBase_source (x : (totalFunctor (context (baseReadout θ view))).Elements)
    (Z : Graph (baseReadout θ view) x) :
    graphBase θ view x (source (baseReadout θ view) Z) =
      source view (graphBase θ view x Z) := rfl

theorem freeBase_target :
    (targetMap (baseReadout θ view)).map ≫ (freeBaseIso θ view).hom =
      (freeBaseIso θ view).hom ≫
        (Algebra.liftReindex θ (baseLift θ view)).map (targetMap view).map := by
  change monad.free.map (complement (baseReadout θ view)) ≫ (freeBaseIso θ view).hom =
    (freeBaseIso θ view).hom ≫
      (Algebra.liftReindex θ (baseLift θ view)).map (monad.free.map (complement view))
  let i := Algebra.liftedFreeReindex θ (baseLift θ view)
  let k := (recordBaseIso θ view).hom
  let f := Functor.whiskerLeft (baseValues θ view) (complement view)
  change monad.free.map (complement (baseReadout θ view)) ≫
      (monad.free.map k ≫ i.inv.app (record view)) =
    (monad.free.map k ≫ i.inv.app (record view)) ≫ _
  calc
    _ = monad.free.map (complement (baseReadout θ view) ≫ k) ≫ i.inv.app (record view) := by
      rw [monad.free.map_comp, Category.assoc]
    _ = monad.free.map (k ≫ f) ≫ i.inv.app (record view) :=
      congrArg (fun q => monad.free.map q ≫ i.inv.app (record view)) (recordBase_complement θ view)
    _ = monad.free.map k ≫ (monad.free.map f ≫ i.inv.app (record view)) := by
      rw [monad.free.map_comp, Category.assoc]
    _ = monad.free.map k ≫ (i.inv.app (record view) ≫
        (Algebra.liftReindex θ (baseLift θ view)).map (monad.free.map (complement view))) :=
      congrArg (fun q => monad.free.map k ≫ q) (i.inv.naturality (complement view))
    _ = _ := (Category.assoc _ _ _).symm

theorem graphBase_target (x : (totalFunctor (context (baseReadout θ view))).Elements)
    (Z : Graph (baseReadout θ view) x) :
    graphBase θ view x (target (baseReadout θ view) Z) =
      target view (graphBase θ view x Z) :=
  congrArg (fun f => f.f.app x Z) (freeBase_target θ view)

noncomputable def relationBase (x : (totalFunctor (context (baseReadout θ view))).Elements)
    (X Y : Graph (baseReadout θ view) x) :
    Relation (baseReadout θ view) X Y ≃
      Relation view (graphBase θ view x X) (graphBase θ view x Y) where
  toFun Z := ⟨graphBase θ view x Z.val, by
    constructor
    · exact congrArg (graphBase θ view x) Z.property.1
    · exact (graphBase_target θ view x Z.val).symm.trans
        (congrArg (graphBase θ view x) Z.property.2)⟩
  invFun Z := ⟨(graphBase θ view x).symm Z.val, by
    constructor
    · apply (graphBase θ view x).injective
      exact ((graphBase θ view x).apply_symm_apply Z.val).trans Z.property.1
    · apply (graphBase θ view x).injective
      rw [graphBase_target, (graphBase θ view x).apply_symm_apply]
      exact Z.property.2⟩
  left_inv Z := Subtype.ext ((graphBase θ view x).symm_apply_apply Z.val)
  right_inv Z := Subtype.ext ((graphBase θ view x).apply_symm_apply Z.val)

end MinervaOrder.FutureEvidence.RecordControl

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.freeBaseIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.freeBaseIso

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.graphBaseMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.graphBaseMap

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.graphBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.graphBase

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.graphBase_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.graphBase_action

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.graphBase_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.graphBase_restrict

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.graphBase_precompose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.graphBase_precompose

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.graphBase_future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.graphBase_future

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.graphBase_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.graphBase_source

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.freeBase_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.freeBase_target

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.graphBase_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.graphBase_target

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.relationBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.relationBase
