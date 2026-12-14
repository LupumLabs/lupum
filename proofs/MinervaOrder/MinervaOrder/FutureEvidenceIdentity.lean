import MinervaOrder.FutureEvidenceIso
import MinervaOrder.FunctorToTypesIdentity

namespace MinervaOrder.FutureEvidence.Algebra

open CategoryTheory FunctorToTypesSlice FunctorToTypesIdentity

universe u

variable {C : Type u} [Category.{u} C] {Γ : C ⥤ Type u}
variable (A : Γ.Elements ⥤ Type u)

/-- Identity elimination acts on full algebra maps between arbitrary dependent motives. -/
noncomputable def identityHomEquiv (P Q : Algebra (totalFunctor (identity A)).Elements) :
    (P ⟶ Q) ≃
      ((reindex (reflexivityIso A).hom).obj P ⟶ (reindex (reflexivityIso A).hom).obj Q) :=
  isoHomEquiv (reflexivityIso A) P Q

theorem identityEliminate_beta {P Q : Algebra (totalFunctor (identity A)).Elements}
    (f : (reindex (reflexivityIso A).hom).obj P ⟶ (reindex (reflexivityIso A).hom).obj Q) :
    (reindex (reflexivityIso A).hom).map ((identityHomEquiv A P Q).symm f) = f :=
  (identityHomEquiv A P Q).apply_symm_apply f

theorem identityEliminate_eta {P Q : Algebra (totalFunctor (identity A)).Elements} (f : P ⟶ Q) :
    (identityHomEquiv A P Q).symm ((reindex (reflexivityIso A).hom).map f) = f :=
  (identityHomEquiv A P Q).symm_apply_apply f

noncomputable def identityTermEquiv (P : Algebra (totalFunctor (identity A)).Elements) :
    (monad.free.obj ((Functor.const _).obj PUnit) ⟶ P) ≃
      (monad.free.obj ((Functor.const _).obj PUnit) ⟶ (reindex (reflexivityIso A).hom).obj P) :=
  isoFreeHomEquiv (reflexivityIso A) ((Functor.const _).obj PUnit) P

theorem identityEliminate_substitution {Δ : C ⥤ Type u} (θ : Δ ⟶ Γ)
    {P Q : Algebra (totalFunctor (identity A)).Elements}
    (f : (reindex (reflexivityIso A).hom).obj P ⟶ (reindex (reflexivityIso A).hom).obj Q) :
    let e := reflexivityIso (RestrictedEvidence.reindex θ A)
    let σ := RestrictedEvidence.extensionMap θ A
    let τ := RestrictedEvidence.extensionMap
      (RestrictedEvidence.extensionMap σ (RestrictedEvidence.reindex (totalProjection A) A))
      (identity A)
    let comparison := reindexSquareIso (reflexivityIso A).hom e.hom τ σ
      (reflexivityIso_substitution A θ).symm
    (reindex τ).map ((identityHomEquiv A P Q).symm f) =
      (isoHomEquiv e ((reindex τ).obj P) ((reindex τ).obj Q)).symm
        (comparison.hom.app P ≫ (reindex σ).map f ≫ comparison.inv.app Q) :=
  isoEliminate_reindex (reflexivityIso A) (reflexivityIso (RestrictedEvidence.reindex θ A))
    (RestrictedEvidence.extensionMap
      (RestrictedEvidence.extensionMap (RestrictedEvidence.extensionMap θ A)
        (RestrictedEvidence.reindex (totalProjection A) A)) (identity A))
    (RestrictedEvidence.extensionMap θ A) (reflexivityIso_substitution A θ) f

end MinervaOrder.FutureEvidence.Algebra

/-- info: 'MinervaOrder.FutureEvidence.Algebra.identityHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.identityHomEquiv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.identityEliminate_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.identityEliminate_beta

/-- info: 'MinervaOrder.FutureEvidence.Algebra.identityEliminate_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.identityEliminate_eta

/-- info: 'MinervaOrder.FutureEvidence.Algebra.identityTermEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.identityTermEquiv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.identityEliminate_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.identityEliminate_substitution
