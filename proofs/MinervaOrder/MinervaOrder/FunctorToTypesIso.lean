import MinervaOrder.FunctorToTypesTelescope
import MinervaOrder.RestrictedEvidence

namespace MinervaOrder.FunctorToTypesIso

open CategoryTheory FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {Γ Δ : C ⥤ Type u}

/-- Reindexing along a context isomorphism preserves arbitrary dependent motives. -/
noncomputable def reindexEquivalence (e : Γ ≅ Δ) :
    (Δ.Elements ⥤ Type u) ≌ (Γ.Elements ⥤ Type u) :=
  CategoryTheory.Equivalence.mk (elementsPrecomp e.hom) (elementsPrecomp e.inv)
    (eqToIso (by
      change elementsPrecomp (𝟙 Δ) = elementsPrecomp (e.inv ≫ e.hom)
      rw [e.inv_hom_id]))
    (eqToIso (by
      change elementsPrecomp (e.hom ≫ e.inv) = elementsPrecomp (𝟙 Γ)
      rw [e.hom_inv_id]))

noncomputable def homEquiv (e : Γ ≅ Δ) (P Q : Δ.Elements ⥤ Type u) :
    (P ⟶ Q) ≃ (reindex e.hom P ⟶ reindex e.hom Q) :=
  (reindexEquivalence e).fullyFaithfulFunctor.homEquiv

theorem homEquiv_apply (e : Γ ≅ Δ) {P Q : Δ.Elements ⥤ Type u} (f : P ⟶ Q) :
    homEquiv e P Q f = Functor.whiskerLeft (CategoryOfElements.map e.hom) f := rfl

variable {Γ' Δ' : C ⥤ Type u}

def reindexSquareIso (e : Γ ≅ Δ) (e' : Γ' ≅ Δ')
    (τ : Δ' ⟶ Δ) (σ : Γ' ⟶ Γ) (comm : σ ≫ e.hom = e'.hom ≫ τ) :
    elementsPrecomp τ ⋙ elementsPrecomp e'.hom ≅
      elementsPrecomp e.hom ⋙ elementsPrecomp σ :=
  eqToIso (congrArg elementsPrecomp comm.symm)

set_option backward.isDefEq.respectTransparency false in
theorem eliminate_reindex (e : Γ ≅ Δ) (e' : Γ' ≅ Δ')
    (τ : Δ' ⟶ Δ) (σ : Γ' ⟶ Γ) (comm : σ ≫ e.hom = e'.hom ≫ τ)
    {P Q : Δ.Elements ⥤ Type u} (f : reindex e.hom P ⟶ reindex e.hom Q) :
    (elementsPrecomp τ).map ((homEquiv e P Q).symm f) =
      (homEquiv e' (reindex τ P) (reindex τ Q)).symm
        ((reindexSquareIso e e' τ σ comm).hom.app P ≫
          (elementsPrecomp σ).map f ≫ (reindexSquareIso e e' τ σ comm).inv.app Q) := by
  apply (homEquiv e' (reindex τ P) (reindex τ Q)).injective
  rw [(homEquiv e' (reindex τ P) (reindex τ Q)).apply_symm_apply]
  change (elementsPrecomp e'.hom).map ((elementsPrecomp τ).map ((homEquiv e P Q).symm f)) = _
  have natural := (reindexSquareIso e e' τ σ comm).hom.naturality ((homEquiv e P Q).symm f)
  have reduced : (elementsPrecomp e.hom).map ((homEquiv e P Q).symm f) = f :=
    (homEquiv e P Q).apply_symm_apply f
  simp only [Functor.comp_map, reduced] at natural
  have result := congrArg (fun k => k ≫ (reindexSquareIso e e' τ σ comm).inv.app Q) natural
  simpa only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id] using result

/-- A trailing dependent context retains the same isomorphism. -/
def extensionIso (e : Γ ≅ Δ) (P : Δ.Elements ⥤ Type u) :
    totalFunctor (reindex e.hom P) ≅ totalFunctor P :=
  NatIso.ofComponents (fun c =>
    (Equiv.sigmaCongrLeft (β := fun d => P.obj ⟨c, d⟩) (e.app c).toEquiv).toIso)
    (by intro c d f; exact (extensionMap e.hom P).naturality f)

theorem extensionIso_hom (e : Γ ≅ Δ) (P : Δ.Elements ⥤ Type u) :
    (extensionIso e P).hom = extensionMap e.hom P := rfl

theorem extensionIso_projection (e : Γ ≅ Δ) (P : Δ.Elements ⥤ Type u) :
    (extensionIso e P).hom ≫ totalProjection P =
      totalProjection (reindex e.hom P) ≫ e.hom := rfl

end MinervaOrder.FunctorToTypesIso

/-- info: 'MinervaOrder.FunctorToTypesIso.reindexEquivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIso.reindexEquivalence

/-- info: 'MinervaOrder.FunctorToTypesIso.homEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIso.homEquiv

/-- info: 'MinervaOrder.FunctorToTypesIso.homEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIso.homEquiv_apply

/-- info: 'MinervaOrder.FunctorToTypesIso.reindexSquareIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIso.reindexSquareIso

/-- info: 'MinervaOrder.FunctorToTypesIso.eliminate_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIso.eliminate_reindex

/-- info: 'MinervaOrder.FunctorToTypesIso.extensionIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIso.extensionIso

/-- info: 'MinervaOrder.FunctorToTypesIso.extensionIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIso.extensionIso_hom

/-- info: 'MinervaOrder.FunctorToTypesIso.extensionIso_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesIso.extensionIso_projection
