import MinervaOrder.FutureEvidenceMotiveCoupling

/-!
# Constructing coupled sections from free generators

A natural lift of the generators over the unit extends uniquely to a full
section. The source certificate is a generator equation; the profile law is
derived from the free algebra rather than required of source callers.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C]

namespace ResolvedIndex

variable {A : C ⥤ Type u}
  (K : Algebra (diagram A).Elements)

noncomputable def freeSection (j : A ⟶ totalFunctor K.A)
    (over : j ≫ totalProjection K.A = unit A) :
    Algebra.FullSection (projection (monad.free.obj A) K) := by
  let s := (Algebra.homEquiv A (coupling (monad.free.obj A) K)).symm j
  refine ⟨s, ?_⟩
  apply (Algebra.homEquiv A (monad.free.obj A)).injective
  change unit A ≫ (s.f ≫ totalProjection K.A) = unit A ≫ 𝟙 (diagram A)
  rw [← Category.assoc]
  have generators : unit A ≫ s.f = j :=
    (Algebra.homEquiv A (coupling (monad.free.obj A) K)).apply_symm_apply j
  exact (congrArg (fun k => k ≫ totalProjection K.A) generators).trans
    (over.trans (Category.comp_id (unit A)).symm)

theorem freeSection_pure (j : A ⟶ totalFunctor K.A)
    (over : j ≫ totalProjection K.A = unit A) (c : C) (a : A.obj c) :
    (freeSection K j over).val.f.app c (Behavior.pure a) = j.app c a :=
  congrArg (fun m => m.app c a)
    ((Algebra.homEquiv A (coupling (monad.free.obj A) K)).apply_symm_apply j)

theorem freeSection_unique (j : A ⟶ totalFunctor K.A)
    (over : j ≫ totalProjection K.A = unit A)
    (s : Algebra.FullSection (projection (monad.free.obj A) K))
    (generators : unit A ≫ s.val.f = j) : s = freeSection K j over := by
  apply Subtype.ext
  apply (Algebra.homEquiv A (coupling (monad.free.obj A) K)).injective
  exact generators.trans
    ((Algebra.homEquiv A (coupling (monad.free.obj A) K)).apply_symm_apply j).symm

variable {K} {L : Algebra (diagram A).Elements}

theorem freeSection_map (m : K ⟶ L) (j : A ⟶ totalFunctor K.A)
    (over : j ≫ totalProjection K.A = unit A) :
    (freeSection L (j ≫ totalNatTrans m.f) over).val =
      (freeSection K j over).val ≫ couplingMap (monad.free.obj A) m := by
  apply (Algebra.homEquiv A (coupling (monad.free.obj A) L)).injective
  ext c a
  change (freeSection L (j ≫ totalNatTrans m.f) over).val.f.app c (Behavior.pure a) =
    (totalNatTrans m.f).app c ((freeSection K j over).val.f.app c (Behavior.pure a))
  rw [freeSection_pure, freeSection_pure]
  rfl

end ResolvedIndex

namespace Aggregate

variable {A : C ⥤ Type u} (B : A.Elements ⥤ Type u)
  (K : Algebra (diagram (totalFunctor B)).Elements)

/-- A generator lift supplies the full branch certificate consumed by free aggregation. -/
noncomputable def freeBranchLift (j : totalFunctor B ⟶ totalFunctor K.A)
    (over : j ≫ totalProjection K.A = FutureEvidence.unit (totalFunctor B)) :
    (Aggregate.free B).BranchLift (ResolvedIndex.projection (monad.free.obj (totalFunctor B)) K) :=
  (Aggregate.free B).sectionEquiv _ (ResolvedIndex.freeSection K j over)

set_option backward.isDefEq.respectTransparency false in
theorem freeBranchLift_pure (j : totalFunctor B ⟶ totalFunctor K.A)
    (over : j ≫ totalProjection K.A = FutureEvidence.unit (totalFunctor B))
    (x : A.Elements) (b : B.obj x) :
    (freeBranchLift B K j over).val.j.app x.1 ⟨x.2, Behavior.pure b⟩ =
      j.app x.1 ⟨x.2, b⟩ := by
  change (ResolvedIndex.freeSection K j over).val.f.app x.1
    ((Aggregate.free B).unit.j.app x.1 ⟨x.2, Behavior.pure b⟩) = _
  rw [Aggregate.free_unit_pure, ResolvedIndex.freeSection_pure]

theorem lift_freeBranchLift (j : totalFunctor B ⟶ totalFunctor K.A)
    (over : j ≫ totalProjection K.A = FutureEvidence.unit (totalFunctor B)) :
    (Aggregate.free B).liftSection (freeBranchLift B K j over) =
      ResolvedIndex.freeSection K j over :=
  ((Aggregate.free B).sectionEquiv _).left_inv _

end Aggregate

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.freeSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.freeSection

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.freeSection_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.freeSection_pure

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.freeSection_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.freeSection_unique

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.freeSection_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.freeSection_map

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.freeBranchLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.freeBranchLift

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.freeBranchLift_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.freeBranchLift_pure

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.lift_freeBranchLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.lift_freeBranchLift
