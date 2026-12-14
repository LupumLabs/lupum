import MinervaOrder.CoherentDependentProducts

/-!
# Elimination along invertible context displays

Every coherent indexed category sends context isomorphisms to equivalences.
This gives dependent elimination, beta/eta, and substitution compatibility for
the strong unit, sum, and identity displays, in both value and computation
fibres. These consequences do not need extra fields in each type-former record.
-/

namespace MinervaOrder.CoherentIndexedCategory

open CategoryTheory

universe b v u w

variable {B : Type b} [Category.{v} B] (D : CoherentIndexedCategory.{b, v, u, w} B)
  {Γ Δ : B}

def reindexEquivalence (e : Γ ≅ Δ) : D.Fiber Δ ≌ D.Fiber Γ :=
  CategoryTheory.Equivalence.mk (D.reindex e.hom) (D.reindex e.inv)
    ((D.identity Δ).symm ≪≫
      (eqToIso (congrArg D.reindex e.inv_hom_id)).symm ≪≫ D.composition e.inv e.hom)
    ((D.composition e.hom e.inv).symm ≪≫
      eqToIso (congrArg D.reindex e.hom_inv_id) ≪≫ D.identity Γ)

def isoHomEquiv (e : Γ ≅ Δ) (P Q : D.Fiber Δ) :
    (P ⟶ Q) ≃ ((D.reindex e.hom).obj P ⟶ (D.reindex e.hom).obj Q) :=
  (D.reindexEquivalence e).fullyFaithfulFunctor.homEquiv

theorem isoHomEquiv_apply (e : Γ ≅ Δ) {P Q : D.Fiber Δ} (f : P ⟶ Q) :
    D.isoHomEquiv e P Q f = (D.reindex e.hom).map f := rfl

theorem isoEliminate_beta (e : Γ ≅ Δ) {P Q : D.Fiber Δ}
    (f : (D.reindex e.hom).obj P ⟶ (D.reindex e.hom).obj Q) :
    (D.reindex e.hom).map ((D.isoHomEquiv e P Q).symm f) = f :=
  (D.isoHomEquiv e P Q).apply_symm_apply f

theorem isoEliminate_eta (e : Γ ≅ Δ) {P Q : D.Fiber Δ} (f : P ⟶ Q) :
    (D.isoHomEquiv e P Q).symm ((D.reindex e.hom).map f) = f :=
  (D.isoHomEquiv e P Q).symm_apply_apply f

set_option backward.isDefEq.respectTransparency false in
theorem isoEliminate_reindex {Γ' Δ' : B} (e : Γ ≅ Δ) (e' : Γ' ≅ Δ')
    (τ : Δ' ⟶ Δ) (σ : Γ' ⟶ Γ) (comm : σ ≫ e.hom = e'.hom ≫ τ)
    {P Q : D.Fiber Δ} (f : (D.reindex e.hom).obj P ⟶ (D.reindex e.hom).obj Q) :
    (D.reindex τ).map ((D.isoHomEquiv e P Q).symm f) =
      (D.isoHomEquiv e' ((D.reindex τ).obj P) ((D.reindex τ).obj Q)).symm
        ((D.squareIso e.hom e'.hom τ σ comm.symm).hom.app P ≫
          (D.reindex σ).map f ≫ (D.squareIso e.hom e'.hom τ σ comm.symm).inv.app Q) := by
  apply (D.isoHomEquiv e' _ _).injective
  rw [Equiv.apply_symm_apply, isoHomEquiv_apply]
  have natural := (D.squareIso e.hom e'.hom τ σ comm.symm).hom.naturality
    ((D.isoHomEquiv e P Q).symm f)
  simp only [Functor.comp_map, ← isoHomEquiv_apply, Equiv.apply_symm_apply] at natural
  have result := congrArg
    (fun k => k ≫ (D.squareIso e.hom e'.hom τ σ comm.symm).inv.app Q) natural
  simpa only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id, isoHomEquiv_apply] using result

end MinervaOrder.CoherentIndexedCategory

/-- info: 'MinervaOrder.CoherentIndexedCategory.reindexEquivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentIndexedCategory.reindexEquivalence

/-- info: 'MinervaOrder.CoherentIndexedCategory.isoHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentIndexedCategory.isoHomEquiv

/-- info: 'MinervaOrder.CoherentIndexedCategory.isoHomEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentIndexedCategory.isoHomEquiv_apply

/-- info: 'MinervaOrder.CoherentIndexedCategory.isoEliminate_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentIndexedCategory.isoEliminate_beta

/-- info: 'MinervaOrder.CoherentIndexedCategory.isoEliminate_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentIndexedCategory.isoEliminate_eta

/-- info: 'MinervaOrder.CoherentIndexedCategory.isoEliminate_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CoherentIndexedCategory.isoEliminate_reindex
