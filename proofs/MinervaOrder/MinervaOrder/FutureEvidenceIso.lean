import MinervaOrder.FutureEvidenceAlgebra
import MinervaOrder.FutureEvidenceBeckChevalley
import MinervaOrder.FunctorToTypesIso

namespace MinervaOrder.FutureEvidence.Algebra

open CategoryTheory FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] {Γ Δ : C ⥤ Type u}

/-- The inverse context map supplies the inverse on full algebra maps. -/
noncomputable def reindexEquivalence (e : Γ ≅ Δ) :
    Algebra Δ.Elements ≌ Algebra Γ.Elements :=
  CategoryTheory.Equivalence.mk (reindex e.hom) (reindex e.inv)
    (reindexIdentity.symm ≪≫
      (eqToIso (congrArg reindex e.inv_hom_id)).symm ≪≫
      reindexComposition e.inv e.hom)
    ((reindexComposition e.hom e.inv).symm ≪≫
      eqToIso (congrArg reindex e.hom_inv_id) ≪≫ reindexIdentity)

noncomputable def isoHomEquiv (e : Γ ≅ Δ) (P Q : Algebra Δ.Elements) :
    (P ⟶ Q) ≃ ((reindex e.hom).obj P ⟶ (reindex e.hom).obj Q) :=
  (reindexEquivalence e).fullyFaithfulFunctor.homEquiv

theorem isoHomEquiv_apply (e : Γ ≅ Δ) {P Q : Algebra Δ.Elements} (f : P ⟶ Q) :
    isoHomEquiv e P Q f = (reindex e.hom).map f := rfl

/-- Specializing the source to free unit gives computation-term elimination. -/
noncomputable def isoFreeHomEquiv (e : Γ ≅ Δ) (A : Δ.Elements ⥤ Type u)
    (P : Algebra Δ.Elements) :
    (monad.free.obj A ⟶ P) ≃
      (monad.free.obj (RestrictedEvidence.reindex e.hom A) ⟶ (reindex e.hom).obj P) :=
  (isoHomEquiv e (monad.free.obj A) P).trans
    (Iso.homCongr ((freeReindex e.hom).app A) (Iso.refl _))

set_option backward.isDefEq.respectTransparency false in
theorem isoFreeHomEquiv_apply (e : Γ ≅ Δ) {A : Δ.Elements ⥤ Type u}
    {P : Algebra Δ.Elements} (f : monad.free.obj A ⟶ P) :
    isoFreeHomEquiv e A P f = (freeReindex e.hom).inv.app A ≫ (reindex e.hom).map f := by
  simp [isoFreeHomEquiv, Iso.homCongr, isoHomEquiv_apply]

variable {Γ' Δ' : C ⥤ Type u} (e : Γ ≅ Δ) (e' : Γ' ≅ Δ')
  (τ : Δ' ⟶ Δ) (σ : Γ' ⟶ Γ) (comm : σ ≫ e.hom = e'.hom ≫ τ)

set_option backward.isDefEq.respectTransparency false in
/-- Elimination commutes with arbitrary substitution through its typed comparison. -/
theorem isoEliminate_reindex {P Q : Algebra Δ.Elements}
    (f : (reindex e.hom).obj P ⟶ (reindex e.hom).obj Q) :
    (reindex τ).map ((isoHomEquiv e P Q).symm f) =
      (isoHomEquiv e' ((reindex τ).obj P) ((reindex τ).obj Q)).symm
        ((reindexSquareIso e.hom e'.hom τ σ comm.symm).hom.app P ≫
          (reindex σ).map f ≫ (reindexSquareIso e.hom e'.hom τ σ comm.symm).inv.app Q) := by
  apply (isoHomEquiv e' _ _).injective
  rw [Equiv.apply_symm_apply, isoHomEquiv_apply]
  have natural := (reindexSquareIso e.hom e'.hom τ σ comm.symm).hom.naturality
    ((isoHomEquiv e P Q).symm f)
  simp only [Functor.comp_map, ← isoHomEquiv_apply, Equiv.apply_symm_apply] at natural
  have result := congrArg
    (fun k => k ≫ (reindexSquareIso e.hom e'.hom τ σ comm.symm).inv.app Q) natural
  simpa only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id, isoHomEquiv_apply] using result

end MinervaOrder.FutureEvidence.Algebra

/-- info: 'MinervaOrder.FutureEvidence.Algebra.reindexEquivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.reindexEquivalence

/-- info: 'MinervaOrder.FutureEvidence.Algebra.isoHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.isoHomEquiv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.isoHomEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.isoHomEquiv_apply

/-- info: 'MinervaOrder.FutureEvidence.Algebra.isoFreeHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.isoFreeHomEquiv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.isoFreeHomEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.isoFreeHomEquiv_apply

/-- info: 'MinervaOrder.FutureEvidence.Algebra.isoEliminate_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.isoEliminate_reindex
