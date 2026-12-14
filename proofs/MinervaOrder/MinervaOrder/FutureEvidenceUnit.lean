import MinervaOrder.FutureEvidenceIso
import MinervaOrder.FunctorToTypesUnit

namespace MinervaOrder.FutureEvidence.Algebra

open CategoryTheory FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] (Γ : C ⥤ Type u)

noncomputable def unitHomEquiv
    (P Q : Algebra (totalFunctor (FunctorToTypesUnit.unit : Γ.Elements ⥤ Type u)).Elements) :
    (P ⟶ Q) ≃
      ((reindex (FunctorToTypesUnit.displayIso Γ).hom).obj P ⟶
        (reindex (FunctorToTypesUnit.displayIso Γ).hom).obj Q) :=
  isoHomEquiv (FunctorToTypesUnit.displayIso Γ) P Q

theorem unitEliminate_beta
    {P Q : Algebra (totalFunctor (FunctorToTypesUnit.unit : Γ.Elements ⥤ Type u)).Elements}
    (f : (reindex (FunctorToTypesUnit.displayIso Γ).hom).obj P ⟶
      (reindex (FunctorToTypesUnit.displayIso Γ).hom).obj Q) :
    (reindex (FunctorToTypesUnit.displayIso Γ).hom).map ((unitHomEquiv Γ P Q).symm f) = f :=
  (unitHomEquiv Γ P Q).apply_symm_apply f

theorem unitEliminate_eta
    {P Q : Algebra (totalFunctor (FunctorToTypesUnit.unit : Γ.Elements ⥤ Type u)).Elements}
    (f : P ⟶ Q) :
    (unitHomEquiv Γ P Q).symm ((reindex (FunctorToTypesUnit.displayIso Γ).hom).map f) = f :=
  (unitHomEquiv Γ P Q).symm_apply_apply f

noncomputable def unitTermEquiv
    (P : Algebra (totalFunctor (FunctorToTypesUnit.unit : Γ.Elements ⥤ Type u)).Elements) :
    (monad.free.obj ((Functor.const _).obj PUnit) ⟶ P) ≃
      (monad.free.obj ((Functor.const _).obj PUnit) ⟶
        (reindex (FunctorToTypesUnit.displayIso Γ).hom).obj P) :=
  isoFreeHomEquiv (FunctorToTypesUnit.displayIso Γ) ((Functor.const _).obj PUnit) P

theorem unitEliminate_substitution {Δ : C ⥤ Type u} (θ : Δ ⟶ Γ)
    {P Q : Algebra (totalFunctor (FunctorToTypesUnit.unit : Γ.Elements ⥤ Type u)).Elements}
    (f : (reindex (FunctorToTypesUnit.displayIso Γ).hom).obj P ⟶
      (reindex (FunctorToTypesUnit.displayIso Γ).hom).obj Q) :
    let e := FunctorToTypesUnit.displayIso Γ
    let e' := FunctorToTypesUnit.displayIso Δ
    let τ := RestrictedEvidence.extensionMap θ (FunctorToTypesUnit.unit : Γ.Elements ⥤ Type u)
    let comparison := reindexSquareIso e.hom e'.hom τ θ
      (FunctorToTypesUnit.displayIso_substitution Γ θ).symm
    (reindex τ).map ((unitHomEquiv Γ P Q).symm f) =
      (isoHomEquiv e' ((reindex τ).obj P) ((reindex τ).obj Q)).symm
        (comparison.hom.app P ≫ (reindex θ).map f ≫ comparison.inv.app Q) :=
  isoEliminate_reindex (FunctorToTypesUnit.displayIso Γ) (FunctorToTypesUnit.displayIso Δ)
    (RestrictedEvidence.extensionMap θ (FunctorToTypesUnit.unit : Γ.Elements ⥤ Type u)) θ
    (FunctorToTypesUnit.displayIso_substitution Γ θ) f

end MinervaOrder.FutureEvidence.Algebra

/-- info: 'MinervaOrder.FutureEvidence.Algebra.unitHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.unitHomEquiv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.unitEliminate_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.unitEliminate_beta

/-- info: 'MinervaOrder.FutureEvidence.Algebra.unitEliminate_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.unitEliminate_eta

/-- info: 'MinervaOrder.FutureEvidence.Algebra.unitTermEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.unitTermEquiv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.unitEliminate_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.unitEliminate_substitution
