import MinervaOrder.FutureEvidenceIso
import MinervaOrder.FunctorToTypesSigma

namespace MinervaOrder.FutureEvidence.Algebra

open CategoryTheory FunctorToTypesSlice FunctorToTypesSigma

universe u

variable {C : Type u} [Category.{u} C] {Γ : C ⥤ Type u}
variable (A : Γ.Elements ⥤ Type u) (B : (totalFunctor A).Elements ⥤ Type u)

/-- Both motives are actual algebras over the complete pair context. -/
noncomputable def sigmaHomEquiv (P Q : Algebra (totalFunctor (sigma A B)).Elements) :
    (P ⟶ Q) ≃
      ((reindex (displayIso A B).hom).obj P ⟶ (reindex (displayIso A B).hom).obj Q) :=
  isoHomEquiv (displayIso A B) P Q

theorem sigmaEliminate_beta {P Q : Algebra (totalFunctor (sigma A B)).Elements}
    (f : (reindex (displayIso A B).hom).obj P ⟶ (reindex (displayIso A B).hom).obj Q) :
    (reindex (displayIso A B).hom).map ((sigmaHomEquiv A B P Q).symm f) = f :=
  (sigmaHomEquiv A B P Q).apply_symm_apply f

theorem sigmaEliminate_eta {P Q : Algebra (totalFunctor (sigma A B)).Elements} (f : P ⟶ Q) :
    (sigmaHomEquiv A B P Q).symm ((reindex (displayIso A B).hom).map f) = f :=
  (sigmaHomEquiv A B P Q).symm_apply_apply f

noncomputable def sigmaTermEquiv (P : Algebra (totalFunctor (sigma A B)).Elements) :
    (monad.free.obj ((Functor.const _).obj PUnit) ⟶ P) ≃
      (monad.free.obj ((Functor.const _).obj PUnit) ⟶ (reindex (displayIso A B).hom).obj P) :=
  isoFreeHomEquiv (displayIso A B) ((Functor.const _).obj PUnit) P

theorem sigmaEliminate_substitution {Δ : C ⥤ Type u} (θ : Δ ⟶ Γ)
    {P Q : Algebra (totalFunctor (sigma A B)).Elements}
    (f : (reindex (displayIso A B).hom).obj P ⟶ (reindex (displayIso A B).hom).obj Q) :
    let e := displayIso (RestrictedEvidence.reindex θ A)
      (RestrictedEvidence.reindex (RestrictedEvidence.extensionMap θ A) B)
    let τ := RestrictedEvidence.extensionMap θ (sigma A B)
    let σ := RestrictedEvidence.extensionMap (RestrictedEvidence.extensionMap θ A) B
    let comparison := reindexSquareIso (displayIso A B).hom e.hom τ σ
      (displayIso_substitution A B θ).symm
    (reindex τ).map ((sigmaHomEquiv A B P Q).symm f) =
      (isoHomEquiv e ((reindex τ).obj P) ((reindex τ).obj Q)).symm
        (comparison.hom.app P ≫ (reindex σ).map f ≫ comparison.inv.app Q) :=
  isoEliminate_reindex (displayIso A B)
    (displayIso (RestrictedEvidence.reindex θ A)
      (RestrictedEvidence.reindex (RestrictedEvidence.extensionMap θ A) B))
    (RestrictedEvidence.extensionMap θ (sigma A B))
    (RestrictedEvidence.extensionMap (RestrictedEvidence.extensionMap θ A) B)
    (displayIso_substitution A B θ) f

end MinervaOrder.FutureEvidence.Algebra

/-- info: 'MinervaOrder.FutureEvidence.Algebra.sigmaHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.sigmaHomEquiv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.sigmaEliminate_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.sigmaEliminate_beta

/-- info: 'MinervaOrder.FutureEvidence.Algebra.sigmaEliminate_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.sigmaEliminate_eta

/-- info: 'MinervaOrder.FutureEvidence.Algebra.sigmaTermEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.sigmaTermEquiv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.sigmaEliminate_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.sigmaEliminate_substitution
