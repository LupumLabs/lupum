import MinervaOrder.FutureEvidenceBeckChevalley
import MinervaOrder.FunctorToTypesSum

namespace MinervaOrder.FutureEvidence.Algebra

open CategoryTheory FunctorToTypesSlice FunctorToTypesSum

universe u

variable {C : Type u} [Category.{u} C]

/-- A restricted full map determines the full action equation at each point
of its branch. This also supports coproducts of arbitrary small arity. -/
theorem action_of_branch {Δ Γ : C ⥤ Type u} (θ : Δ ⟶ Γ)
    {X Y : Algebra Γ.Elements} (f : (reindex θ).obj X ⟶ (reindex θ).obj Y)
    (g : X.A ⟶ Y.A) (h : Functor.whiskerLeft (CategoryOfElements.map θ) g = f.f)
    (c : Δ.Elements) (R : Behavior X.A ((CategoryOfElements.map θ).obj c)) :
    g.app ((CategoryOfElements.map θ).obj c) (X.a.app _ R) =
      Y.a.app _ (R.map g) := by
  have equation := hom_action f c (R.precompose (CategoryOfElements.map θ))
  change f.f.app c (X.a.app _ ((R.precompose (CategoryOfElements.map θ)).extendContext θ)) =
    Y.a.app _ (((R.precompose (CategoryOfElements.map θ)).map f.f).extendContext θ) at equation
  rw [← h] at equation
  change g.app ((CategoryOfElements.map θ).obj c)
    (X.a.app _ ((R.precompose (CategoryOfElements.map θ)).extendContext θ)) =
      Y.a.app _ (((R.precompose (CategoryOfElements.map θ)).map
        (Functor.whiskerLeft (CategoryOfElements.map θ) g)).extendContext θ) at equation
  rw [Behavior.extendContext_map, Behavior.extendContext_precompose] at equation
  exact equation

variable {Γ : C ⥤ Type u} (A B : Γ.Elements ⥤ Type u)

noncomputable def branchGlue {X Y : Algebra (totalFunctor (sum A B)).Elements}
    (f : (reindex (leftInclusion A B)).obj X ⟶ (reindex (leftInclusion A B)).obj Y)
    (g : (reindex (rightInclusion A B)).obj X ⟶ (reindex (rightInclusion A B)).obj Y) : X ⟶ Y where
  f := FunctorToTypesSum.glue A B f.f g.f
  h := by
    ext c R
    rcases c with ⟨w, γ, a | b⟩
    · exact (action_of_branch (leftInclusion A B) f (FunctorToTypesSum.glue A B f.f g.f)
        rfl ⟨w, γ, a⟩ R).symm
    · exact (action_of_branch (rightInclusion A B) g (FunctorToTypesSum.glue A B f.f g.f)
        rfl ⟨w, γ, b⟩ R).symm

/-- Both domains and codomains are arbitrary algebras over the sum context. -/
noncomputable def branchHomEquiv (X Y : Algebra (totalFunctor (sum A B)).Elements) :
    (X ⟶ Y) ≃
      ((reindex (leftInclusion A B)).obj X ⟶ (reindex (leftInclusion A B)).obj Y) ×
      ((reindex (rightInclusion A B)).obj X ⟶ (reindex (rightInclusion A B)).obj Y) where
  toFun f := ((reindex (leftInclusion A B)).map f, (reindex (rightInclusion A B)).map f)
  invFun p := branchGlue A B p.1 p.2
  left_inv f := by
    apply Monad.Algebra.Hom.ext
    exact (FunctorToTypesSum.branchHomEquiv A B X.A Y.A).symm_apply_apply f.f
  right_inv _ := rfl

theorem branchGlue_left {X Y : Algebra (totalFunctor (sum A B)).Elements}
    (f : (reindex (leftInclusion A B)).obj X ⟶ (reindex (leftInclusion A B)).obj Y)
    (g : (reindex (rightInclusion A B)).obj X ⟶ (reindex (rightInclusion A B)).obj Y) :
    (reindex (leftInclusion A B)).map (branchGlue A B f g) = f := rfl

theorem branchGlue_right {X Y : Algebra (totalFunctor (sum A B)).Elements}
    (f : (reindex (leftInclusion A B)).obj X ⟶ (reindex (leftInclusion A B)).obj Y)
    (g : (reindex (rightInclusion A B)).obj X ⟶ (reindex (rightInclusion A B)).obj Y) :
    (reindex (rightInclusion A B)).map (branchGlue A B f g) = g := rfl

theorem branchGlue_identity (X : Algebra (totalFunctor (sum A B)).Elements) :
    branchGlue A B (𝟙 ((reindex (leftInclusion A B)).obj X))
      (𝟙 ((reindex (rightInclusion A B)).obj X)) = 𝟙 X := by
  apply (branchHomEquiv A B X X).injective
  rfl

theorem branchGlue_comp {X Y Z : Algebra (totalFunctor (sum A B)).Elements}
    (f : (reindex (leftInclusion A B)).obj X ⟶ (reindex (leftInclusion A B)).obj Y)
    (g : (reindex (rightInclusion A B)).obj X ⟶ (reindex (rightInclusion A B)).obj Y)
    (f' : (reindex (leftInclusion A B)).obj Y ⟶ (reindex (leftInclusion A B)).obj Z)
    (g' : (reindex (rightInclusion A B)).obj Y ⟶ (reindex (rightInclusion A B)).obj Z) :
    branchGlue A B (f ≫ f') (g ≫ g') = branchGlue A B f g ≫ branchGlue A B f' g' := by
  apply (branchHomEquiv A B X Z).injective
  rfl

variable {Δ : C ⥤ Type u} (θ : Δ ⟶ Γ)

noncomputable def leftBranchReindex :
    reindex (RestrictedEvidence.extensionMap θ (sum A B)) ⋙
        reindex (leftInclusion (RestrictedEvidence.reindex θ A) (RestrictedEvidence.reindex θ B)) ≅
      reindex (leftInclusion A B) ⋙ reindex (RestrictedEvidence.extensionMap θ A) :=
  reindexSquareIso (leftInclusion A B)
    (leftInclusion (RestrictedEvidence.reindex θ A) (RestrictedEvidence.reindex θ B))
    (RestrictedEvidence.extensionMap θ (sum A B)) (RestrictedEvidence.extensionMap θ A)
    (leftInclusion_reindex A B θ)

noncomputable def rightBranchReindex :
    reindex (RestrictedEvidence.extensionMap θ (sum A B)) ⋙
        reindex (rightInclusion (RestrictedEvidence.reindex θ A) (RestrictedEvidence.reindex θ B)) ≅
      reindex (rightInclusion A B) ⋙ reindex (RestrictedEvidence.extensionMap θ B) :=
  reindexSquareIso (rightInclusion A B)
    (rightInclusion (RestrictedEvidence.reindex θ A) (RestrictedEvidence.reindex θ B))
    (RestrictedEvidence.extensionMap θ (sum A B)) (RestrictedEvidence.extensionMap θ B)
    (rightInclusion_reindex A B θ)

theorem branchHomEquiv_reindex {X Y : Algebra (totalFunctor (sum A B)).Elements} (f : X ⟶ Y) :
    let pair := branchHomEquiv (RestrictedEvidence.reindex θ A) (RestrictedEvidence.reindex θ B)
      ((reindex (RestrictedEvidence.extensionMap θ (sum A B))).obj X)
      ((reindex (RestrictedEvidence.extensionMap θ (sum A B))).obj Y)
      ((reindex (RestrictedEvidence.extensionMap θ (sum A B))).map f)
    pair.1 ≫ (leftBranchReindex A B θ).hom.app Y =
      (leftBranchReindex A B θ).hom.app X ≫
        (reindex (RestrictedEvidence.extensionMap θ A)).map (branchHomEquiv A B X Y f).1 ∧
    pair.2 ≫ (rightBranchReindex A B θ).hom.app Y =
      (rightBranchReindex A B θ).hom.app X ≫
        (reindex (RestrictedEvidence.extensionMap θ B)).map (branchHomEquiv A B X Y f).2 :=
  ⟨(leftBranchReindex A B θ).hom.naturality f, (rightBranchReindex A B θ).hom.naturality f⟩

theorem branchGlue_reindex {X Y : Algebra (totalFunctor (sum A B)).Elements}
    (f : (reindex (leftInclusion A B)).obj X ⟶ (reindex (leftInclusion A B)).obj Y)
    (g : (reindex (rightInclusion A B)).obj X ⟶ (reindex (rightInclusion A B)).obj Y) :
    (reindex (RestrictedEvidence.extensionMap θ (sum A B))).map (branchGlue A B f g) =
      branchGlue (RestrictedEvidence.reindex θ A) (RestrictedEvidence.reindex θ B)
        ((leftBranchReindex A B θ).hom.app X ≫
          (reindex (RestrictedEvidence.extensionMap θ A)).map f ≫
          (leftBranchReindex A B θ).inv.app Y)
        ((rightBranchReindex A B θ).hom.app X ≫
          (reindex (RestrictedEvidence.extensionMap θ B)).map g ≫
          (rightBranchReindex A B θ).inv.app Y) := by
  apply Monad.Algebra.Hom.ext
  ext ⟨w, δ, a | b⟩ x <;> rfl

@[implicit_reducible]
noncomputable def emptyBranchHomUnique
    (X Y : Algebra (totalFunctor (FunctorToTypesSum.zero : Γ.Elements ⥤ Type u)).Elements) :
    Unique (X ⟶ Y) where
  default := {
    f := (FunctorToTypesSum.emptyBranchHomUnique X.A Y.A).default
    h := by ext c; exact c.2.2.elim
  }
  uniq f := Monad.Algebra.Hom.ext ((FunctorToTypesSum.emptyBranchHomUnique X.A Y.A).uniq f.f)

end MinervaOrder.FutureEvidence.Algebra

/-- info: 'MinervaOrder.FutureEvidence.Algebra.branchGlue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.branchGlue

/-- info: 'MinervaOrder.FutureEvidence.Algebra.branchHomEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.branchHomEquiv

/-- info: 'MinervaOrder.FutureEvidence.Algebra.branchGlue_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.branchGlue_left

/-- info: 'MinervaOrder.FutureEvidence.Algebra.branchGlue_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.branchGlue_right

/-- info: 'MinervaOrder.FutureEvidence.Algebra.branchGlue_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.branchGlue_identity

/-- info: 'MinervaOrder.FutureEvidence.Algebra.branchGlue_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.branchGlue_comp

/-- info: 'MinervaOrder.FutureEvidence.Algebra.leftBranchReindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.leftBranchReindex

/-- info: 'MinervaOrder.FutureEvidence.Algebra.rightBranchReindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.rightBranchReindex

/-- info: 'MinervaOrder.FutureEvidence.Algebra.branchHomEquiv_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.branchHomEquiv_reindex

/-- info: 'MinervaOrder.FutureEvidence.Algebra.branchGlue_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.branchGlue_reindex

/-- info: 'MinervaOrder.FutureEvidence.Algebra.emptyBranchHomUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.emptyBranchHomUnique

/-- info: 'MinervaOrder.FutureEvidence.Algebra.action_of_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.action_of_branch
