import MinervaOrder.FutureEvidenceWorldRestriction
import MinervaOrder.FutureEvidenceOpenAlgebra

/-!
# Coherence and existing restriction comparisons

Exact world changes compose. An invertible profile restriction is a stronger
sufficient condition, covering the existing open and context restrictions.
The comparison is the specified hull, not an arbitrary carrier isomorphism.
-/

namespace MinervaOrder.FutureEvidence.WorldLift

open CategoryTheory

universe u

variable {C D E : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} E]

/-- Invertibility is stronger than hull exactness. -/
def ProfileBijective (J : D ⥤ C) : Prop :=
  ∀ (B : C ⥤ Type u) (d : D), Function.Bijective (fun Q : Behavior B (J.obj d) => Q.precompose J)

variable (J : D ⥤ C)

theorem hullFinite_of_profileBijective (bijective : ProfileBijective J) : HullFinite J := by
  intro B d R c f
  obtain ⟨Q, same⟩ := (bijective B d).surjective R
  change Q.precompose J = R at same
  apply (Q.app f).finite_toSet.subset
  apply (hull_le_iff J R Q).mpr
  rw [same]
  exact Behavior.Included.refl _

theorem precompose_hullProfile (bijective : ProfileBijective J) (finite : HullFinite J)
    {B : C ⥤ Type u} {d : D} (R : Behavior (J ⋙ B) d) :
    (hullProfile J finite R).precompose J = R := by
  obtain ⟨Q, same⟩ := (bijective B d).surjective R
  change Q.precompose J = R at same
  apply Behavior.Included.antisymm
  · have bound : (hullProfile J finite R).Included Q := by
      apply (hullProfile_le_iff J finite R Q).mpr
      rw [same]
      exact Behavior.Included.refl _
    simpa only [same] using bound.precompose J
  · exact (hullProfile_le_iff J finite R _).mp (Behavior.Included.refl _)

theorem hullProfile_precompose (bijective : ProfileBijective J) (finite : HullFinite J)
    {B : C ⥤ Type u} {d : D} (R : Behavior B (J.obj d)) :
    hullProfile J finite (R.precompose J) = R :=
  (bijective B d).injective (precompose_hullProfile J bijective finite _)

theorem exact_of_profileBijective (bijective : ProfileBijective J) : Exact J where
  finite := hullFinite_of_profileBijective J bijective
  stable := by
    intro B d e R a c f
    let finite := hullFinite_of_profileBijective J bijective
    have same : hullProfile J finite (R.restrict a) =
        (hullProfile J finite R).restrict (J.map a) := by
      apply (bijective B e).injective
      dsimp only
      rw [precompose_hullProfile J bijective]
      have natural := ((comparison J B).naturality_apply a (hullProfile J finite R)).symm
      change ((hullProfile J finite R).precompose J).restrict a =
        ((hullProfile J finite R).restrict (J.map a)).precompose J at natural
      rwa [precompose_hullProfile J bijective] at natural
    ext x
    rw [← mem_hullProfile J finite, ← mem_hullProfile J finite]
    exact Finset.ext_iff.mp (congrArg (fun Q : Behavior B (J.obj e) => Q.app f) same) x

theorem identity_profileBijective : ProfileBijective (𝟭 C) :=
  fun _ _ => ⟨fun _ _ same => same, fun R => ⟨R, rfl⟩⟩

noncomputable def restrictionIdentity (exact : Exact (𝟭 C)) :
    restriction (𝟭 C) exact ≅ 𝟭 (Algebra C) :=
  NatIso.ofComponents (fun X => Monad.Algebra.isoMk (Iso.refl _) (by
    change monad.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    rw [monad.toFunctor.map_id, Category.id_comp, Category.comp_id]
    ext c R
    exact (congrArg (X.a.app c)
      (precompose_hullProfile (𝟭 C) identity_profileBijective exact.finite R)).symm)) (by
      intro X Y h
      apply Monad.Algebra.Hom.ext
      rfl)

variable (K : E ⥤ D)

theorem hull_comp (finite : HullFinite K) {B : C ⥤ Type u} {d : E}
    (R : Behavior ((K ⋙ J) ⋙ B) d) {c : C} (f : J.obj (K.obj d) ⟶ c) :
    hull (K ⋙ J) R f = hull J (hullProfile K finite (B := J ⋙ B) R) f := by
  ext x
  constructor
  · rintro ⟨e, h, g, factor, y, member, rfl⟩
    exact ⟨K.obj e, K.map h, g, factor, y,
      (mem_hullProfile K finite (B := J ⋙ B) R _ y).mpr (hull_intro K (B := J ⋙ B) R h member), rfl⟩
  · rintro ⟨e, h, g, factor, y, member, rfl⟩
    obtain ⟨k, l, m, rfl, z, hz, rfl⟩ := (mem_hullProfile K finite (B := J ⋙ B) R h y).mp member
    refine ⟨k, l, J.map m ≫ g, ?_, z, hz, ?_⟩
    · change J.map (K.map l) ≫ J.map m ≫ g = f
      rw [← Category.assoc, ← J.map_comp]
      exact factor
    · exact B.map_comp_apply (J.map m) g z

theorem hullFinite_comp (first : HullFinite J) (second : HullFinite K) : HullFinite (K ⋙ J) := by
  intro B d R c f
  rw [hull_comp J K second]
  exact first B _ _ c f

theorem hullProfile_comp (first : HullFinite J) (second : HullFinite K)
    {B : C ⥤ Type u} {d : E} (R : Behavior ((K ⋙ J) ⋙ B) d) :
    hullProfile (K ⋙ J) (hullFinite_comp J K first second) R =
      hullProfile J first (hullProfile K second (B := J ⋙ B) R) := by
  ext c f x
  rw [mem_hullProfile, mem_hullProfile, hull_comp]

set_option backward.isDefEq.respectTransparency false in
theorem Exact.comp (first : Exact J) (second : Exact K) : Exact (K ⋙ J) where
  finite := hullFinite_comp J K first.finite second.finite
  stable := by
    intro B d e R a c f
    rw [hull_comp J K second.finite, hull_comp J K second.finite,
      hullProfile_restrict K second (B := J ⋙ B), first.stable]
    rfl

noncomputable def restrictionComposition (first : Exact J) (second : Exact K) :
    restriction (K ⋙ J) (first.comp J K second) ≅ restriction J first ⋙ restriction K second :=
  NatIso.ofComponents (fun X => Monad.Algebra.isoMk (Iso.refl _) (by
    change monad.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    rw [monad.toFunctor.map_id, Category.id_comp, Category.comp_id]
    ext d R
    exact (congrArg (X.a.app _) (hullProfile_comp J K first.finite second.finite R)).symm)) (by
      intro X Y h
      apply Monad.Algebra.Hom.ext
      ext d x
      rfl)

variable (T : Tope C)

theorem tope_profileBijective : ProfileBijective T.inclusion := by
  intro B d
  exact ⟨fun Q R same => by
    have lifted := congrArg (T.liftOpenProfile) same
    exact (T.liftOpenProfile_precompose Q).symm.trans (lifted.trans (T.liftOpenProfile_precompose R)),
    fun R => ⟨T.liftOpenProfile R, T.precompose_liftOpenProfile R⟩⟩

theorem tope_exact : Exact T.inclusion := exact_of_profileBijective _ (tope_profileBijective T)

theorem tope_hullProfile {B : C ⥤ Type u} {d : T.Worlds}
    (R : Behavior (T.inclusion ⋙ B) d) :
    hullProfile T.inclusion (tope_exact T).finite R = T.liftOpenProfile R := by
  apply ((tope_profileBijective T) B d).injective
  exact (precompose_hullProfile _ (tope_profileBijective T) _ R).trans
    (T.precompose_liftOpenProfile R).symm

noncomputable def tope_restrictionIso : restriction T.inclusion (tope_exact T) ≅ T.restriction :=
  NatIso.ofComponents (fun X => Monad.Algebra.isoMk (Iso.refl _) (by
    change monad.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    rw [monad.toFunctor.map_id, Category.id_comp, Category.comp_id]
    ext d R
    exact (congrArg (X.a.app _) (tope_hullProfile T R)).symm)) (by
      intro X Y h
      apply Monad.Algebra.Hom.ext
      rfl)

variable {A B : C ⥤ Type u} (θ : A ⟶ B)

theorem context_profileBijective : ProfileBijective (CategoryOfElements.map θ) :=
  fun X d => (contextEquiv θ (B := X) d).bijective

theorem context_exact : Exact (CategoryOfElements.map θ) :=
  exact_of_profileBijective _ (context_profileBijective θ)

theorem context_hullProfile {X : B.Elements ⥤ Type u} {d : A.Elements}
    (R : Behavior (CategoryOfElements.map θ ⋙ X) d) :
    hullProfile (CategoryOfElements.map θ) (context_exact θ).finite R = R.extendContext θ := by
  apply ((context_profileBijective θ) X d).injective
  exact (precompose_hullProfile _ (context_profileBijective θ) _ R).trans
    (Behavior.precompose_extendContext θ R).symm

noncomputable def context_restrictionIso :
    restriction (CategoryOfElements.map θ) (context_exact θ) ≅ Algebra.reindex θ :=
  NatIso.ofComponents (fun X => Monad.Algebra.isoMk (Iso.refl _) (by
    change monad.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    rw [monad.toFunctor.map_id, Category.id_comp, Category.comp_id]
    ext d R
    exact (congrArg (X.a.app _) (context_hullProfile θ R)).symm)) (by
      intro X Y h
      apply Monad.Algebra.Hom.ext
      rfl)

end MinervaOrder.FutureEvidence.WorldLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.ProfileBijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.ProfileBijective

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hullFinite_of_profileBijective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hullFinite_of_profileBijective

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.precompose_hullProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.precompose_hullProfile

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.exact_of_profileBijective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.exact_of_profileBijective

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hull_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hull_comp

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hullFinite_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hullFinite_comp

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hullProfile_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hullProfile_comp

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.Exact.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.Exact.comp

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.restrictionComposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.restrictionComposition

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.tope_profileBijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.tope_profileBijective

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.tope_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.tope_exact

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.tope_hullProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.tope_hullProfile

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.tope_restrictionIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.tope_restrictionIso

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.context_profileBijective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.context_profileBijective

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.context_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.context_exact

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.context_hullProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.context_hullProfile

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.context_restrictionIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.context_restrictionIso

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.identity_profileBijective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.identity_profileBijective

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.restrictionIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.restrictionIdentity

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hullProfile_precompose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hullProfile_precompose
