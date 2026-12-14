import MinervaOrder.FutureEvidenceRefinement

/-!
# Ordinary substitution preserves complete-behavior refinements

The inverse uses the existing native context comparison. No injectivity of
the substituted environment map is required.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u} (θ : D ⟶ E)
  {A : E.Elements ⥤ Type u}

theorem Behavior.Included.extendContext {c : D.Elements}
    {R S : Behavior (CategoryOfElements.map θ ⋙ A) c} (included : R.Included S) :
    (R.extendContext θ).Included (S.extendContext θ) := by
  classical
  intro d f
  exact Finset.image_subset_image (included _ _)

theorem Behavior.included_precompose_iff {c : D.Elements}
    (R S : Behavior A ((CategoryOfElements.map θ).obj c)) :
    (R.precompose (CategoryOfElements.map θ)).Included
        (S.precompose (CategoryOfElements.map θ)) ↔ R.Included S := by
  constructor
  · intro included
    have lifted := included.extendContext θ
    simpa only [Behavior.extendContext_precompose] using lifted
  · exact fun included => included.precompose (CategoryOfElements.map θ)

namespace Refinement

variable {C' : Type u} [Category.{u} C'] {B : C ⥤ Type u}

def precompose (J : C' ⥤ C) {c : C'} (p : Refinement B (J.obj c)) :
    Refinement (J ⋙ B) c :=
  ⟨p.lower.precompose J, p.upper.precompose J, p.included.precompose J⟩

def comparison (J : C' ⥤ C) (B : C ⥤ Type u) :
    J ⋙ diagram B ⟶ diagram (J ⋙ B) where
  app _ := ↾fun p => p.precompose J
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro p
    apply ext
    · exact (FutureEvidence.comparison J B).naturality_apply f p.lower
    · exact (FutureEvidence.comparison J B).naturality_apply f p.upper

theorem comparison_lower (J : C' ⥤ C) (B : C ⥤ Type u) :
    comparison J B ≫ lowerProjection (J ⋙ B) =
      Functor.whiskerLeft J (lowerProjection B) ≫ FutureEvidence.comparison J B := rfl

theorem comparison_upper (J : C' ⥤ C) (B : C ⥤ Type u) :
    comparison J B ≫ upperProjection (J ⋙ B) =
      Functor.whiskerLeft J (upperProjection B) ≫ FutureEvidence.comparison J B := rfl

theorem comparison_diagonal (J : C' ⥤ C) (B : C ⥤ Type u) :
    Functor.whiskerLeft J (diagonal B) ≫ comparison J B =
      FutureEvidence.comparison J B ≫ diagonal (J ⋙ B) := rfl

def Chain.precompose (J : C' ⥤ C) {c : C'} (p : Chain B (J.obj c)) : Chain (J ⋙ B) c :=
  ⟨p.first.precompose J, p.middle.precompose J, p.last.precompose J,
    p.firstIncluded.precompose J, p.lastIncluded.precompose J⟩

def chainComparison (J : C' ⥤ C) (B : C ⥤ Type u) :
    J ⋙ chains B ⟶ chains (J ⋙ B) where
  app _ := ↾fun p => p.precompose J
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Chain.ext
    · exact (FutureEvidence.comparison J B).naturality_apply f p.first
    · exact (FutureEvidence.comparison J B).naturality_apply f p.middle
    · exact (FutureEvidence.comparison J B).naturality_apply f p.last

theorem chainComparison_first (J : C' ⥤ C) (B : C ⥤ Type u) :
    chainComparison J B ≫ firstPair (J ⋙ B) =
      Functor.whiskerLeft J (firstPair B) ≫ comparison J B := rfl

theorem chainComparison_last (J : C' ⥤ C) (B : C ⥤ Type u) :
    chainComparison J B ≫ lastPair (J ⋙ B) =
      Functor.whiskerLeft J (lastPair B) ≫ comparison J B := rfl

theorem chainComparison_composite (J : C' ⥤ C) (B : C ⥤ Type u) :
    chainComparison J B ≫ compositePair (J ⋙ B) =
      Functor.whiskerLeft J (compositePair B) ≫ comparison J B := rfl

noncomputable def contextEquiv (c : D.Elements) :
    Refinement A ((CategoryOfElements.map θ).obj c) ≃
      Refinement (CategoryOfElements.map θ ⋙ A) c where
  toFun := precompose (CategoryOfElements.map θ)
  invFun p := ⟨p.lower.extendContext θ, p.upper.extendContext θ, p.included.extendContext θ⟩
  left_inv p := ext (p.lower.extendContext_precompose θ) (p.upper.extendContext_precompose θ)
  right_inv p := ext (p.lower.precompose_extendContext θ) (p.upper.precompose_extendContext θ)

noncomputable def contextIso (A : E.Elements ⥤ Type u) :
    CategoryOfElements.map θ ⋙ diagram A ≅ diagram (CategoryOfElements.map θ ⋙ A) :=
  NatIso.ofComponents (fun c => (contextEquiv θ c).toIso)
    (fun f => (comparison (CategoryOfElements.map θ) A).naturality f)

noncomputable def chainContextEquiv (c : D.Elements) :
    Chain A ((CategoryOfElements.map θ).obj c) ≃ Chain (CategoryOfElements.map θ ⋙ A) c where
  toFun := Chain.precompose (CategoryOfElements.map θ)
  invFun p := ⟨p.first.extendContext θ, p.middle.extendContext θ, p.last.extendContext θ,
    p.firstIncluded.extendContext θ, p.lastIncluded.extendContext θ⟩
  left_inv p := Chain.ext (p.first.extendContext_precompose θ)
    (p.middle.extendContext_precompose θ) (p.last.extendContext_precompose θ)
  right_inv p := Chain.ext (p.first.precompose_extendContext θ)
    (p.middle.precompose_extendContext θ) (p.last.precompose_extendContext θ)

noncomputable def chainContextIso (A : E.Elements ⥤ Type u) :
    CategoryOfElements.map θ ⋙ chains A ≅ chains (CategoryOfElements.map θ ⋙ A) :=
  NatIso.ofComponents (fun c => (chainContextEquiv θ c).toIso)
    (fun f => (chainComparison (CategoryOfElements.map θ) A).naturality f)

theorem contextIso_hom (A : E.Elements ⥤ Type u) :
    (contextIso θ A).hom = comparison (CategoryOfElements.map θ) A := rfl

theorem contextIso_identity (A : D.Elements ⥤ Type u) (c : D.Elements)
    (p : Refinement A c) : (contextIso (𝟙 D) A).hom.app c p = p := by
  apply ext
  · exact FutureEvidence.contextIso_identity A c p.lower
  · exact FutureEvidence.contextIso_identity A c p.upper

theorem contextIso_composition {F : C ⥤ Type u} (ρ : E ⟶ F)
    (A : F.Elements ⥤ Type u) (c : D.Elements)
    (p : Refinement A ((CategoryOfElements.map (θ ≫ ρ)).obj c)) :
    (contextIso (θ ≫ ρ) A).hom.app c p =
      (contextIso θ (CategoryOfElements.map ρ ⋙ A)).hom.app c
        ((contextIso ρ A).hom.app ((CategoryOfElements.map θ).obj c) p) := rfl

end Refinement

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Behavior.Included.extendContext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.Included.extendContext

/-- info: 'MinervaOrder.FutureEvidence.Behavior.included_precompose_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.included_precompose_iff

/-- info: 'MinervaOrder.FutureEvidence.Refinement.precompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.precompose

/-- info: 'MinervaOrder.FutureEvidence.Refinement.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.comparison

/-- info: 'MinervaOrder.FutureEvidence.Refinement.comparison_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.comparison_lower

/-- info: 'MinervaOrder.FutureEvidence.Refinement.comparison_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.comparison_upper

/-- info: 'MinervaOrder.FutureEvidence.Refinement.comparison_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.comparison_diagonal

/-- info: 'MinervaOrder.FutureEvidence.Refinement.Chain.precompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.Chain.precompose

/-- info: 'MinervaOrder.FutureEvidence.Refinement.chainComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.chainComparison

/-- info: 'MinervaOrder.FutureEvidence.Refinement.chainComparison_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.chainComparison_first

/-- info: 'MinervaOrder.FutureEvidence.Refinement.chainComparison_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.chainComparison_last

/-- info: 'MinervaOrder.FutureEvidence.Refinement.chainComparison_composite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.chainComparison_composite

/-- info: 'MinervaOrder.FutureEvidence.Refinement.contextEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.contextEquiv

/-- info: 'MinervaOrder.FutureEvidence.Refinement.contextIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.contextIso

/-- info: 'MinervaOrder.FutureEvidence.Refinement.chainContextEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.chainContextEquiv

/-- info: 'MinervaOrder.FutureEvidence.Refinement.chainContextIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.chainContextIso

/-- info: 'MinervaOrder.FutureEvidence.Refinement.contextIso_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.contextIso_hom

/-- info: 'MinervaOrder.FutureEvidence.Refinement.contextIso_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.contextIso_identity

/-- info: 'MinervaOrder.FutureEvidence.Refinement.contextIso_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.contextIso_composition
