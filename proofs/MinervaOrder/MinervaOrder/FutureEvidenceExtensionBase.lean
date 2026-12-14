import MinervaOrder.FutureEvidenceSignedBase
import MinervaOrder.FutureEvidenceTailSubstitution

/-! Reconstructing a signed body commutes with its native dependent extension. -/

namespace MinervaOrder.FutureEvidence.RecordControl

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement Assignment DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u} (θ : D ⟶ E)
  {A : E.Elements ⥤ Type u} (view : Readout A)

noncomputable def pulledBody (b : Body (monad.free.obj (record view))) : Body (pulledAlgebra θ view) :=
  TailSubstitution.body (controlNegativePush θ view) (BaseSubstitution.body θ b)

noncomputable def baseBody (b : Body (monad.free.obj (record view))) :
    Body (monad.free.obj (record (baseReadout θ view))) :=
  mapBody (signedBaseIso θ view).inv (pulledBody θ view b)

theorem pulledBody_extend (b : Body (monad.free.obj (record view))) :
    extend (pulledMotive θ view) (pulledBody θ view b) =
      (extend (motive view) b).precompose (baseValues θ view) := by
  change extend ((controlNegativePush θ view).positiveFamily
      (BaseSubstitution.positiveFamily θ (motive view)))
    (TailSubstitution.body (controlNegativePush θ view) (BaseSubstitution.body θ b)) = _
  rw [TailSubstitution.extend_pull, BaseSubstitution.extend_pull]
  rfl

theorem baseBody_extend (b : Body (monad.free.obj (record view))) :
    extend (motive (baseReadout θ view)) (baseBody θ view b) =
      (extend (motive view) b).precompose (baseValues θ view) ≫ (signedBaseIso θ view).inv.f := by
  exact (extend_map (signedBaseBackward θ view) (pulledBody θ view b)).symm.trans
    (congrArg (fun s => s ≫ (signedBaseIso θ view).inv.f) (pulledBody_extend θ view b))

theorem graphBase_extend (b : Body (monad.free.obj (record view)))
    (x : (totalFunctor (context (baseReadout θ view))).Elements) :
    graphBase θ view x ((extend (motive (baseReadout θ view)) (baseBody θ view b)).app x PUnit.unit) =
      (extend (motive view) b).app ((baseValues θ view).obj x) PUnit.unit := by
  have comparison := congrArg (fun s => s.app x PUnit.unit) (baseBody_extend θ view b)
  exact (congrArg (graphBase θ view x) comparison).trans
    ((graphBase θ view x).apply_symm_apply _)

private theorem chosenMap_injective {K : Type u} [Category.{u} K] {B : K ⥤ Type u}
    {Θ : (FutureEvidence.diagram B).Elements ⥤ Type u} {N : NegativeTail Θ}
    {P : Algebra (totalFunctor Θ).Elements} (F : PositiveFamily N P) :
    Function.Injective (chosenMap F) := by
  intro b c same
  ext x t
  cases t
  let w := ((singletonWitness Θ).app x.1 x.2).2
  exact (chosenMap_unit F b x w).symm.trans
    ((congrArg (fun k => k.app ((CategoryOfElements.map (unitLift Θ)).obj x) w) same).trans
      (chosenMap_unit F c x w))

theorem pulledBody_chosen (b : Body (monad.free.obj (record view)))
    (x : (totalFunctor (context (baseReadout θ view))).Elements)
    (w : (MembershipTransport.generators (context (baseReadout θ view))).obj x) :
    (chosenMap (pulledMotive θ view) (pulledBody θ view b)).app x w =
      (chosenMap (motive view) b).app ((baseValues θ view).obj x) (baseWitness θ w) := by
  change (chosenMap ((controlNegativePush θ view).positiveFamily
      (BaseSubstitution.positiveFamily θ (motive view)))
    (TailSubstitution.body (controlNegativePush θ view) (BaseSubstitution.body θ b))).app x w = _
  rw [TailSubstitution.chosenMap_pull, BaseSubstitution.chosenMap_pull]
  rfl

theorem fillBody_forward (entry : A ⟶ bits E.Elements) :
    mapBody (signedBaseIso θ view).hom
        (fillBody (baseReadout θ view) (Functor.whiskerLeft (CategoryOfElements.map θ) entry)) =
      pulledBody θ view (fillBody view entry) := by
  apply chosenMap_injective (pulledMotive θ view)
  refine (chosenMap_map (signedBaseForward θ view)
    (fillBody (baseReadout θ view) (Functor.whiskerLeft (CategoryOfElements.map θ) entry))).symm.trans ?_
  ext x w
  have localFill := fill_chosen (baseReadout θ view)
    (Functor.whiskerLeft (CategoryOfElements.map θ) entry) x w
  have mapped := recordBase_fill θ view entry x w
  exact (congrArg ((signedBaseIso θ view).hom.f.app x) localFill).trans
    ((signedBase_pure θ view x _).trans
      ((congrArg (Behavior.pure (B := record view)) mapped).trans
        ((fill_chosen view entry ((baseValues θ view).obj x) (baseWitness θ w)).symm.trans
          (pulledBody_chosen θ view (fillBody view entry) x w).symm)))

theorem baseBody_fill (entry : A ⟶ bits E.Elements) :
    baseBody θ view (fillBody view entry) =
      fillBody (baseReadout θ view) (Functor.whiskerLeft (CategoryOfElements.map θ) entry) := by
  unfold baseBody
  rw [← fillBody_forward, mapBody_comp, (signedBaseIso θ view).hom_inv_id, mapBody_id]

theorem fill_extend_base (entry : A ⟶ bits E.Elements)
    (x : (totalFunctor (context (baseReadout θ view))).Elements) :
    graphBase θ view x
        ((extend (motive (baseReadout θ view))
          (fillBody (baseReadout θ view) (Functor.whiskerLeft (CategoryOfElements.map θ) entry))).app x PUnit.unit) =
      (extend (motive view) (fillBody view entry)).app ((baseValues θ view).obj x) PUnit.unit := by
  rw [← baseBody_fill θ view entry]
  exact graphBase_extend θ view (fillBody view entry) x

end MinervaOrder.FutureEvidence.RecordControl

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.pulledBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.pulledBody

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.baseBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.baseBody

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.pulledBody_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.pulledBody_extend

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.baseBody_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.baseBody_extend

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.graphBase_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.graphBase_extend

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.pulledBody_chosen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.pulledBody_chosen

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.fillBody_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.fillBody_forward

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.baseBody_fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.baseBody_fill

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.fill_extend_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.fill_extend_base
