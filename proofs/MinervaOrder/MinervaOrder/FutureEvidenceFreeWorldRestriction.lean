import MinervaOrder.FutureEvidenceWorldRestrictionCoherence

/-!
# Free algebras under invertible profile restriction

The comparison is the existing profile precomposition; its inverse is the
specified hull. Both preserve the full algebra action and pure generators.
-/

namespace MinervaOrder.FutureEvidence.WorldLift

open CategoryTheory

universe u

variable {C D E : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} E]
  (J : D ⥤ C) (bijective : ProfileBijective J) (exact : Exact J)

noncomputable def profileIso (B : C ⥤ Type u) :
    J ⋙ diagram B ≅ diagram (J ⋙ B) where
  hom := comparison J B
  inv := {
    app _ := ↾(hullProfile J exact.finite)
    naturality := by
      intro d e f
      ext R
      exact hullProfile_restrict J exact R f }
  hom_inv_id := by
    ext d R
    exact hullProfile_precompose J bijective exact.finite R
  inv_hom_id := by
    ext d R
    exact precompose_hullProfile J bijective exact.finite R

set_option backward.isDefEq.respectTransparency false in
noncomputable def freeRestrictionIso (B : C ⥤ Type u) :
    restrictObj J exact (monad.free.obj B) ≅ monad.free.obj (J ⋙ B) :=
  Monad.Algebra.isoMk (profileIso J bijective exact B) (by
    ext d R
    change (R.map (comparison J B)).join =
      (hullProfile J exact.finite R).join.precompose J
    rw [comparison_multiplication, precompose_hullProfile J bijective])

theorem freeRestrictionIso_hom (B : C ⥤ Type u) :
    (freeRestrictionIso J bijective exact B).hom.f = comparison J B := rfl

theorem freeRestrictionIso_inv (B : C ⥤ Type u) (d : D) (R : Behavior (J ⋙ B) d) :
    (freeRestrictionIso J bijective exact B).inv.f.app d R = hullProfile J exact.finite R := rfl

theorem freeRestrictionIso_pure (B : C ⥤ Type u) (d : D) (b : B.obj (J.obj d)) :
    (freeRestrictionIso J bijective exact B).hom.f.app d (Behavior.pure b) =
      Behavior.pure (B := J ⋙ B) b := rfl

theorem freeRestrictionIso_inv_pure (B : C ⥤ Type u) (d : D) (b : B.obj (J.obj d)) :
    (freeRestrictionIso J bijective exact B).inv.f.app d (Behavior.pure b) =
      Behavior.pure b :=
  hullProfile_precompose J bijective exact.finite (Behavior.pure b)

theorem freeRestrictionIso_natural {A B : C ⥤ Type u} (f : A ⟶ B) :
    (restriction J exact).map (monad.free.map f) ≫ (freeRestrictionIso J bijective exact B).hom =
      (freeRestrictionIso J bijective exact A).hom ≫ monad.free.map (Functor.whiskerLeft J f) := by
  apply Monad.Algebra.Hom.ext
  ext d R
  rfl

noncomputable def freeRestriction :
    monad.free ⋙ restriction J exact ≅
      (Functor.whiskeringLeft D C (Type u)).obj J ⋙ monad.free :=
  NatIso.ofComponents (freeRestrictionIso J bijective exact)
    (fun f => freeRestrictionIso_natural J bijective exact f)

theorem freeRestrictionIso_identity (exact : Exact (𝟭 C)) (B : C ⥤ Type u) :
    (freeRestrictionIso (𝟭 C) identity_profileBijective exact B).hom =
      (restrictionIdentity exact).hom.app (monad.free.obj B) := by
  apply Monad.Algebra.Hom.ext
  ext c R
  rfl

include bijective in
theorem profileBijective_comp (I : E ⥤ D) (ibijective : ProfileBijective I) :
    ProfileBijective (I ⋙ J) := fun B d => (ibijective (J ⋙ B) d).comp (bijective B (I.obj d))

theorem freeRestrictionIso_comp (I : E ⥤ D) (ibijective : ProfileBijective I)
    (iexact : Exact I) (B : C ⥤ Type u) :
    (freeRestrictionIso (I ⋙ J) (profileBijective_comp J bijective I ibijective) (exact.comp J I iexact) B).hom =
      (restrictionComposition J I exact iexact).hom.app (monad.free.obj B) ≫
        (restriction I iexact).map (freeRestrictionIso J bijective exact B).hom ≫
        (freeRestrictionIso I ibijective iexact (J ⋙ B)).hom := by
  apply Monad.Algebra.Hom.ext
  ext e R
  rfl

include bijective in
/-- Pure generators determine full maps out of the restricted free algebra. -/
theorem restricted_free_hom_ext (B : C ⥤ Type u) {X : Algebra D}
    (f g : restrictObj J exact (monad.free.obj B) ⟶ X)
    (same : ∀ d (b : B.obj (J.obj d)), f.f.app d (Behavior.pure b) = g.f.app d (Behavior.pure b)) :
    f = g := by
  apply (cancel_epi (freeRestrictionIso J bijective exact B).inv).mp
  apply (Algebra.homEquiv (J ⋙ B) X).injective
  ext d b
  change f.f.app d ((freeRestrictionIso J bijective exact B).inv.f.app d (Behavior.pure b)) =
    g.f.app d ((freeRestrictionIso J bijective exact B).inv.f.app d (Behavior.pure b))
  rw [freeRestrictionIso_inv_pure]
  exact same d b

theorem freeRestriction_counit (X : Algebra C) :
    (freeRestrictionIso J bijective exact X.A).hom ≫ monad.adj.counit.app (restrictObj J exact X) =
      (restriction J exact).map (monad.adj.counit.app X) := by
  apply restricted_free_hom_ext J bijective exact X.A
  intro d b
  change (restrictObj J exact X).a.app d (Behavior.pure b) = X.a.app (J.obj d) (Behavior.pure b)
  rw [Algebra.action_pure, Algebra.action_pure]

end MinervaOrder.FutureEvidence.WorldLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.profileIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.profileIso

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.freeRestrictionIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.freeRestrictionIso

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.freeRestrictionIso_hom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.freeRestrictionIso_hom

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.freeRestrictionIso_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.freeRestrictionIso_inv

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.freeRestrictionIso_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.freeRestrictionIso_pure

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.freeRestrictionIso_inv_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.freeRestrictionIso_inv_pure

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.freeRestrictionIso_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.freeRestrictionIso_natural

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.freeRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.freeRestriction

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.freeRestrictionIso_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.freeRestrictionIso_identity

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.profileBijective_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.profileBijective_comp

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.freeRestrictionIso_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.freeRestrictionIso_comp

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.restricted_free_hom_ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.restricted_free_hom_ext

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.freeRestriction_counit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.freeRestriction_counit
