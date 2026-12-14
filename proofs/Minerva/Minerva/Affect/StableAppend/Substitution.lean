import Minerva.Affect.StableAppend.Positive
import MinervaOrder.FutureEvidenceTailPositive

/-! Direct stable formation compared with structural admitted substitution. -/

namespace Minerva.Affect.StableAppend

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {M : NegativeTail Ψ} {D : Type u}

/-- Direct formation retains the same child as structural value reindexing. -/
theorem family_comp (h : NegativeMap M N) (d : Descriptor N D) (V : D → Type u) :
    family (h.comp d) V = reindex (totalNatTrans h.map) (family d V) := rfl

/-- The free comparison keeps the actual algebra reindexing carrier explicit. -/
noncomputable def freeComparison (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) :
    monad.free.obj (family (h.comp d) V) ≅
      (Algebra.reindex (totalNatTrans h.map)).obj (monad.free.obj (family d V)) :=
  monad.free.mapIso (eqToIso (family_comp h d V)) ≪≫
    ((Algebra.freeReindex (totalNatTrans h.map)).app (family d V)).symm

theorem freeComparison_forward (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) (x : (totalFunctor Ψ).Elements)
    (R : Behavior (family (h.comp d) V) x) :
    (freeComparison h d V).hom.f.app x R =
      (R.map (eqToHom (family_comp h d V))).extendContext (totalNatTrans h.map) := rfl

theorem freeComparison_backward (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) (x : (totalFunctor Ψ).Elements)
    (R : Behavior (family d V) ((CategoryOfElements.map (totalNatTrans h.map)).obj x)) :
    (freeComparison h d V).inv.f.app x R =
      (R.precompose (CategoryOfElements.map (totalNatTrans h.map))).map
        (eqToHom (family_comp h d V).symm) := rfl

private theorem map_pure {K : Type u} [Category.{u} K] {B F : K ⥤ Type u}
    (α : B ⟶ F) (x : K) (v : B.obj x) :
    (Behavior.pure v).map α = Behavior.pure (B := F) (α.app x v) :=
  (congrArg (fun f => f.app x v) (unit_natural α)).symm

private theorem family_cast_heq {K : Type u} [Category.{u} K] {B F : K ⥤ Type u}
    (same : B = F) (x : K) (v : B.obj x) : (eqToHom same).app x v ≍ v := by
  subst F
  rfl

private theorem reindex_cast_pure {K : Type u} [Category.{u} K] {T U : K ⥤ Type u}
    {α β : T ⟶ U} (same : α = β) (B : U.Elements ⥤ Type u) (x : T.Elements)
    (v : B.obj ((CategoryOfElements.map α).obj x)) :
    (eqToHom (congrArg (fun f => reindex f (FutureEvidence.diagram B)) same)).app x
        (Behavior.pure v) =
      Behavior.pure (B := B)
        ((eqToHom (congrArg (fun f => reindex f B) same)).app x v) := by
  subst β
  rfl

theorem freeComparison_pure (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) (x : (totalFunctor Ψ).Elements)
    (v : (family (h.comp d) V).obj x) :
    (freeComparison h d V).hom.f.app x (Behavior.pure v) =
      Behavior.pure (B := family d V) ((eqToHom (family_comp h d V)).app x v) := by
  rw [freeComparison_forward, map_pure]
  exact Behavior.extendContext_pure (totalNatTrans h.map) x _

theorem freeComparison_inverse_pure (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) (x : (totalFunctor Ψ).Elements)
    (v : (family d V).obj ((CategoryOfElements.map (totalNatTrans h.map)).obj x)) :
    (freeComparison h d V).inv.f.app x (Behavior.pure v) =
      Behavior.pure (B := family (h.comp d) V)
        ((eqToHom (family_comp h d V).symm).app x v) := by
  rw [freeComparison_backward, comparison_unit]
  exact map_pure (eqToHom (family_comp h d V).symm) x v

theorem freeComparison_left_inverse (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) (x : (totalFunctor Ψ).Elements)
    (R : Behavior (family (h.comp d) V) x) :
    (freeComparison h d V).inv.f.app x ((freeComparison h d V).hom.f.app x R) = R :=
  congrArg (fun f => f.f.app x R) (freeComparison h d V).hom_inv_id

theorem freeComparison_right_inverse (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) (x : (totalFunctor Ψ).Elements)
    (R : Behavior (family d V) ((CategoryOfElements.map (totalNatTrans h.map)).obj x)) :
    (freeComparison h d V).hom.f.app x ((freeComparison h d V).inv.f.app x R) = R :=
  congrArg (fun f => f.f.app x R) (freeComparison h d V).inv_hom_id

/-- The comparison preserves multiplication on every behavior, not only pure children. -/
theorem freeComparison_action (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) (x : (totalFunctor Ψ).Elements)
    (R : Behavior (monad.free.obj (family (h.comp d) V)).A x) :
    (freeComparison h d V).hom.f.app x R.join =
      ((Algebra.reindex (totalNatTrans h.map)).obj
        (monad.free.obj (family d V))).a.app x (R.map (freeComparison h d V).hom.f) :=
  Algebra.hom_action (freeComparison h d V).hom x R

theorem freeComparison_inverse_action (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) (x : (totalFunctor Ψ).Elements)
    (R : Behavior ((Algebra.reindex (totalNatTrans h.map)).obj
      (monad.free.obj (family d V))).A x) :
    (freeComparison h d V).inv.f.app x
        (((Algebra.reindex (totalNatTrans h.map)).obj
          (monad.free.obj (family d V))).a.app x R) =
      (R.map (freeComparison h d V).inv.f).join :=
  Algebra.hom_action (freeComparison h d V).inv x R

/-- The formed comparison also preserves the independently specified signed action. -/
noncomputable def freeComparisonPositive (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) :
    PositiveMap (freeFamily (h.comp d) V) (h.positiveFamily (freeFamily d V)) where
  map := (freeComparison h d V).hom
  preserves := by
    apply Algebra.reindex_free_hom_ext _ (family (h.comp d) V)
    intro x v
    change (h.positiveFamily (freeFamily d V)).transport.f.app x
        ((freeComparison h d V).hom.f.app
          ((CategoryOfElements.map (smallerTail Ψ M)).obj x) (Behavior.pure v)) =
      (freeComparison h d V).hom.f.app
        ((CategoryOfElements.map (largerTail Ψ)).obj x)
        ((freeFamily (h.comp d) V).transport.f.app x (Behavior.pure v))
    rw [freeComparison_pure, free_pure, freeComparison_pure]
    change (h.positiveTransport (freeFamily d V).transport).f.app x
        (Behavior.pure ((eqToHom (family_comp h d V)).app
          ((CategoryOfElements.map (smallerTail Ψ M)).obj x) v)) = _
    rw [NegativeMap.positiveTransport_apply]
    let w : (family d V).obj ((CategoryOfElements.map
        (smallerTail Ψ M ≫ totalNatTrans h.map)).obj x) :=
      (eqToHom (family_comp h d V)).app
        ((CategoryOfElements.map (smallerTail Ψ M)).obj x) v
    refine (congrArg ((freeFamily d V).transport.f.app
      ((CategoryOfElements.map h.onTail).obj x))
        (reindex_cast_pure h.smaller_square.symm (family d V) x w)).trans ?_
    refine (free_pure d V ((CategoryOfElements.map h.onTail).obj x)
      ((eqToHom (congrArg (fun f => reindex f (family d V))
        h.smaller_square.symm)).app x w)).trans ?_
    apply congrArg (Behavior.pure (B := family d V))
    apply eq_of_heq
    exact ((cast_heq _ _).trans
      ((family_cast_heq (congrArg (fun f => reindex f (family d V))
        h.smaller_square.symm) x w).trans
        (family_cast_heq (family_comp h d V)
          ((CategoryOfElements.map (smallerTail Ψ M)).obj x) v))).trans
      ((family_cast_heq (family_comp h d V)
        ((CategoryOfElements.map (largerTail Ψ)).obj x) _).trans (cast_heq _ v)).symm

/-- The inverse comparison separately preserves the signed action. -/
noncomputable def freeComparisonInversePositive (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) :
    PositiveMap (h.positiveFamily (freeFamily d V)) (freeFamily (h.comp d) V) where
  map := (freeComparison h d V).inv
  preserves := by
    have key := (freeComparisonPositive h d V).preserves
    refine (((Algebra.reindex (smallerTail Ψ M)).mapIso
      (freeComparison h d V)).inv_comp_eq).mpr ?_
    rw [← Category.assoc]
    exact (((Algebra.reindex (largerTail Ψ)).mapIso
      (freeComparison h d V)).eq_comp_inv).mpr key.symm

theorem freeComparison_precompose (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) (x : (totalFunctor Ψ).Elements)
    (R : Behavior (family (h.comp d) V) x) :
    ((freeComparison h d V).hom.f.app x R).precompose
        (CategoryOfElements.map (totalNatTrans h.map)) =
      R.map (eqToHom (family_comp h d V)) := by
  rw [freeComparison_forward]
  exact Behavior.precompose_extendContext (totalNatTrans h.map) _

open scoped Classical in
theorem freeComparison_future (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) {x y : (totalFunctor Ψ).Elements} (f : x ⟶ y)
    (R : Behavior (family (h.comp d) V) x) :
    ((freeComparison h d V).hom.f.app x R).app
        ((CategoryOfElements.map (totalNatTrans h.map)).map f) =
      (R.app f).image ((eqToHom (family_comp h d V)).app y) :=
  congrArg (fun Q => Q.app f) (freeComparison_precompose h d V x R)

/-- Extension commutes at the explicit full-algebra comparison and mapped boundary. -/
theorem freeExtension_comparison (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) (body : Body (monad.free.obj (family (h.comp d) V))) :
    (freeExtension (h.comp d) V).1 body ≫ (freeComparison h d V).hom.f =
      (pulledFreeExtension h d V).1 (mapBody (freeComparison h d V).hom body) :=
  extend_map (freeComparisonPositive h d V) body

theorem pulledFreeExtension_comparison (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u)
    (body : Body ((Algebra.reindex (totalNatTrans h.map)).obj
      (monad.free.obj (family d V)))) :
    (pulledFreeExtension h d V).1 body ≫ (freeComparison h d V).inv.f =
      (freeExtension (h.comp d) V).1 (mapBody (freeComparison h d V).inv body) :=
  extend_map (freeComparisonInversePositive h d V) body

/-- An original boundary pulls first, then compares with the directly formed family. -/
theorem freeExtension_original_body (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) (body : Body (monad.free.obj (family d V))) :
    (freeExtension (h.comp d) V).1
        (mapBody (freeComparison h d V).inv (TailSubstitution.body h body)) ≫
          (freeComparison h d V).hom.f =
      Section.precompose (CategoryOfElements.map (totalNatTrans h.map))
        ((freeExtension d V).1 body) := by
  rw [freeExtension_comparison, mapBody_comp, Iso.inv_hom_id, mapBody_id]
  exact freeExtension_pull h d V body

end Minerva.Affect.StableAppend

/-- info: 'Minerva.Affect.StableAppend.family_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.family_comp

/-- info: 'Minerva.Affect.StableAppend.freeComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeComparison

/-- info: 'Minerva.Affect.StableAppend.freeComparison_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeComparison_forward

/-- info: 'Minerva.Affect.StableAppend.freeComparison_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeComparison_backward

/-- info: 'Minerva.Affect.StableAppend.freeComparison_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeComparison_pure

/-- info: 'Minerva.Affect.StableAppend.freeComparison_inverse_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeComparison_inverse_pure

/-- info: 'Minerva.Affect.StableAppend.freeComparison_left_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeComparison_left_inverse

/-- info: 'Minerva.Affect.StableAppend.freeComparison_right_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeComparison_right_inverse

/-- info: 'Minerva.Affect.StableAppend.freeComparison_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeComparison_action

/-- info: 'Minerva.Affect.StableAppend.freeComparison_inverse_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeComparison_inverse_action

/-- info: 'Minerva.Affect.StableAppend.freeComparisonPositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeComparisonPositive

/-- info: 'Minerva.Affect.StableAppend.freeComparisonInversePositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeComparisonInversePositive

/-- info: 'Minerva.Affect.StableAppend.freeComparison_precompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeComparison_precompose

/-- info: 'Minerva.Affect.StableAppend.freeComparison_future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeComparison_future

/-- info: 'Minerva.Affect.StableAppend.freeExtension_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeExtension_comparison

/-- info: 'Minerva.Affect.StableAppend.pulledFreeExtension_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.pulledFreeExtension_comparison

/-- info: 'Minerva.Affect.StableAppend.freeExtension_original_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeExtension_original_body
