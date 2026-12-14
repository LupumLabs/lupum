import MinervaOrder.FutureEvidenceLiftedAlgebra

/-! Free algebra comparison through an ordinary lifted context map. -/

namespace MinervaOrder.FutureEvidence.Algebra

open CategoryTheory FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u}
  (θ : D ⟶ E) {A : E.Elements ⥤ Type u} {B : D.Elements ⥤ Type u}
  (α : B ⟶ RestrictedEvidence.reindex θ A)

noncomputable def liftedFreeIso (X : A.Elements ⥤ Type u) :
    (liftReindex θ α).obj (monad.free.obj X) ≅
      monad.free.obj (elementsLift (CategoryOfElements.map θ) α ⋙ X) :=
  Monad.Algebra.isoMk (liftedContextIso θ α X) (by
    ext c R
    change (R.map (liftedContextIso θ α X).hom).join =
      (((liftedContextIso θ α (diagram X)).inv.app c R).join).precompose
        (elementsLift (CategoryOfElements.map θ) α)
    rw [comparison_multiplication]
    have cancel := congrArg (fun f => f.app c R) (liftedContextIso θ α (diagram X)).inv_hom_id
    change (((liftedContextIso θ α (diagram X)).inv.app c R).precompose
      (elementsLift (CategoryOfElements.map θ) α)) = R at cancel
    rw [cancel]
    rfl)

theorem liftedFreeIso_natural {X Y : A.Elements ⥤ Type u} (f : X ⟶ Y) :
    (liftReindex θ α).map (monad.free.map f) ≫ (liftedFreeIso θ α Y).hom =
      (liftedFreeIso θ α X).hom ≫
        monad.free.map (Functor.whiskerLeft (elementsLift (CategoryOfElements.map θ) α) f) := by
  apply Monad.Algebra.Hom.ext
  ext c R
  rfl

noncomputable def liftedFreeReindex : monad.free ⋙ liftReindex θ α ≅
    (Functor.whiskeringLeft B.Elements A.Elements (Type u)).obj
      (elementsLift (CategoryOfElements.map θ) α) ⋙ monad.free :=
  NatIso.ofComponents (liftedFreeIso θ α) (fun f => liftedFreeIso_natural θ α f)

end MinervaOrder.FutureEvidence.Algebra

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftedFreeIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftedFreeIso

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftedFreeIso_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftedFreeIso_natural

/-- info: 'MinervaOrder.FutureEvidence.Algebra.liftedFreeReindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.liftedFreeReindex
