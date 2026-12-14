import MinervaOrder.FutureEvidenceReturnBaseChange

/-! The chosen pullback displays compare by isomorphisms, not definitional equality. -/

namespace MinervaOrder.FutureEvidence.ReturnDisplay

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{u} C] {A B D X Y : C ⥤ Type u}

namespace BaseChange

def identity (π : X ⟶ A) : obj (𝟙 A) π ≅ X where
  hom := forget (𝟙 A) π
  inv := lift (𝟙 A) π π (𝟙 X) (by simp)
  hom_inv_id := by
    apply hom_ext
    · ext c x
      exact x.property
    · rfl
  inv_hom_id := rfl

def composition (σ : B ⟶ A) (δ : D ⟶ B) (π : X ⟶ A) :
    obj δ (projection σ π) ≅ obj (δ ≫ σ) π where
  hom :=
    { app := fun _ => ↾fun p =>
        ⟨(p.val.1, p.val.2.val.2), p.val.2.property.trans (congrArg (σ.app _) p.property)⟩
      naturality := by intros; rfl }
  inv :=
    { app := fun c => ↾fun p => ⟨(p.val.1, ⟨(δ.app c p.val.1, p.val.2), p.property⟩), rfl⟩
      naturality := by
        intro c d f
        apply ConcreteCategory.hom_ext
        intro p
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change (δ.app d (D.map f p.val.1), X.map f p.val.2) =
            (B.map f (δ.app c p.val.1), X.map f p.val.2)
          exact Prod.ext (δ.naturality_apply f p.val.1) rfl }
  hom_inv_id := by
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact Subtype.ext (Prod.ext p.property.symm rfl)
  inv_hom_id := rfl

theorem identity_projection (π : X ⟶ A) :
    (identity π).hom ≫ π = projection (𝟙 A) π := by
  ext c x
  exact x.property

theorem composition_projection (σ : B ⟶ A) (δ : D ⟶ B) (π : X ⟶ A) :
    (composition σ δ π).hom ≫ projection (δ ≫ σ) π = projection δ (projection σ π) := rfl

end BaseChange

namespace Kernel

variable {π : X ⟶ A} {ρ : Y ⟶ A}

theorem baseChange_identity (h : Kernel π ρ) :
    (baseChange (𝟙 A) h).map ≫ FutureEvidence.map (BaseChange.identity ρ).hom =
      (BaseChange.identity π).hom ≫ h.map := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  exact baseChange_forget (𝟙 A) h x

theorem baseChange_composition (σ : B ⟶ A) (δ : D ⟶ B) (h : Kernel π ρ) :
    (baseChange δ (baseChange σ h)).map ≫ FutureEvidence.map (BaseChange.composition σ δ ρ).hom =
      (BaseChange.composition σ δ π).hom ≫ (baseChange (δ ≫ σ) h).map := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  apply Behavior.ext
  intro d f
  apply Finset.ext
  intro y
  change y ∈ (((baseChange δ (baseChange σ h)).map.app c x).map
    (BaseChange.composition σ δ ρ).hom).app f ↔
    y ∈ ((baseChange (δ ≫ σ) h).map.app c ((BaseChange.composition σ δ π).hom.app c x)).app f
  rw [Behavior.mem_map, mem_baseChange]
  constructor
  · rintro ⟨z, member, same⟩
    obtain ⟨base, member⟩ := (mem_baseChange δ (baseChange σ h) x f z).mp member
    obtain ⟨_, member⟩ := (mem_baseChange σ h x.val.2 f z.val.2).mp member
    subst y
    exact ⟨base, member⟩
  · rintro ⟨base, member⟩
    let z := (BaseChange.composition σ δ ρ).inv.app d y
    refine ⟨z, (mem_baseChange δ (baseChange σ h) x f z).mpr ⟨base, ?_⟩, rfl⟩
    apply (mem_baseChange σ h x.val.2 f z.val.2).mpr
    refine ⟨?_, member⟩
    change δ.app d y.val.1 = B.map f x.val.2.val.1
    rw [base, δ.naturality_apply]
    exact congrArg (B.map f) x.property.symm

end Kernel

end MinervaOrder.FutureEvidence.ReturnDisplay

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.identity

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.composition

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.identity_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.identity_projection

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.composition_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.composition_projection

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.baseChange_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.baseChange_identity

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.baseChange_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.baseChange_composition
