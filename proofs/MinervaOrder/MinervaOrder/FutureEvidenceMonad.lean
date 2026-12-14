import MinervaOrder.FutureEvidence
import Mathlib.CategoryTheory.Monad.Basic

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C] {B D : C ⥤ Type u}

def Behavior.pure {c : C} (b : B.obj c) : Behavior B c where
  app f := {B.map f b}
  transport := by
    intro d e f g x member
    rw [Finset.mem_singleton] at member ⊢
    rw [member, B.map_comp_apply]

def unit (B : C ⥤ Type u) : B ⟶ diagram B where
  app _ := ↾Behavior.pure
  naturality c d f := by
    ext b
    apply Behavior.ext
    intro e g
    change {B.map g (B.map f b)} = {B.map (f ≫ g) b}
    rw [B.map_comp_apply]

/-- Only the current component of each returned inner behaviour contributes at an endpoint. -/
noncomputable def Behavior.join {c : C} (R : Behavior (diagram B) c) : Behavior B c := by
  classical
  refine ⟨fun {d} f => (R.app f).biUnion (fun r => r.app (𝟙 d)), ?_⟩
  intro d e f g b member
  obtain ⟨r, hr, hb⟩ := Finset.mem_biUnion.mp member
  refine Finset.mem_biUnion.mpr ⟨r.restrict g, R.transport f g hr, ?_⟩
  change B.map g b ∈ r.app (g ≫ 𝟙 e)
  simpa using r.transport (𝟙 d) g hb

noncomputable def multiplication (B : C ⥤ Type u) : diagram (diagram B) ⟶ diagram B where
  app _ := ↾Behavior.join
  naturality _ _ _ := rfl

theorem unit_natural (θ : B ⟶ D) : θ ≫ unit D = unit B ≫ map θ := by
  classical
  ext c b
  apply Behavior.ext
  intro d f
  change {D.map f (θ.app c b)} = ({B.map f b} : Finset _).image (θ.app d)
  rw [Finset.image_singleton, θ.naturality_apply]

theorem multiplication_natural (θ : B ⟶ D) :
    map (map θ) ≫ multiplication D = multiplication B ≫ map θ := by
  classical
  ext c R
  apply Behavior.ext
  intro d f
  change ((R.app f).image (fun r => r.map θ)).biUnion (fun r => r.app (𝟙 d)) =
    ((R.app f).biUnion (fun r => r.app (𝟙 d))).image (θ.app d)
  ext b
  simp [Behavior.map]
  aesop

theorem join_pure {c : C} (R : Behavior B c) : (Behavior.pure R).join = R := by
  classical
  apply Behavior.ext
  intro d f
  change ({R.restrict f} : Finset _).biUnion (fun r => r.app (𝟙 d)) = R.app f
  simp [Behavior.restrict]

theorem join_map_unit {c : C} (R : Behavior B c) : (R.map (unit B)).join = R := by
  classical
  apply Behavior.ext
  intro d f
  change ((R.app f).image Behavior.pure).biUnion (fun r => r.app (𝟙 d)) = R.app f
  ext b
  simp [Behavior.pure]

theorem join_associative {c : C} (R : Behavior (diagram (diagram B)) c) :
    (R.map (multiplication B)).join = R.join.join := by
  classical
  apply Behavior.ext
  intro d f
  change ((R.app f).image Behavior.join).biUnion (fun r => r.app (𝟙 d)) =
    ((R.app f).biUnion (fun r => r.app (𝟙 d))).biUnion (fun r => r.app (𝟙 d))
  ext b
  simp [Behavior.join]
  aesop

/-- The fixed-context host uses ordinary natural transformations as value morphisms. -/
noncomputable def monad : Monad (C ⥤ Type u) where
  toFunctor := functor
  η := { app := unit, naturality := fun _ _ θ => unit_natural θ }
  μ := { app := multiplication, naturality := fun _ _ θ => multiplication_natural θ }
  assoc B := by
    ext c R
    exact join_associative R
  left_unit B := by
    ext c R
    exact join_pure R
  right_unit B := by
    ext c R
    exact join_map_unit R

variable {C' : Type u} [Category.{u} C']

theorem comparison_unit (J : C' ⥤ C) (c : C') (b : B.obj (J.obj c)) :
    (Behavior.pure b).precompose J = Behavior.pure (B := J ⋙ B) b := rfl

theorem comparison_multiplication (J : C' ⥤ C) (c : C')
    (R : Behavior (diagram B) (J.obj c)) :
    R.join.precompose J = ((R.precompose J).map (comparison J B)).join := by
  classical
  apply Behavior.ext
  intro d f
  change (R.app (J.map f)).biUnion (fun r => r.app (𝟙 (J.obj d))) =
    ((R.app (J.map f)).image (fun r => r.precompose J)).biUnion (fun r => r.app (𝟙 d))
  ext b
  constructor
  · intro member
    obtain ⟨r, hr, hb⟩ := Finset.mem_biUnion.mp member
    refine Finset.mem_biUnion.mpr ⟨r.precompose J, Finset.mem_image.mpr ⟨r, hr, rfl⟩, ?_⟩
    change b ∈ r.app (J.map (𝟙 d))
    rwa [J.map_id]
  · intro member
    obtain ⟨r, hr, hb⟩ := Finset.mem_biUnion.mp member
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
    refine Finset.mem_biUnion.mpr ⟨s, hs, ?_⟩
    change b ∈ s.app (J.map (𝟙 d)) at hb
    rwa [J.map_id] at hb

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.unit_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.unit_natural

/-- info: 'MinervaOrder.FutureEvidence.multiplication_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.multiplication_natural

/-- info: 'MinervaOrder.FutureEvidence.join_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.join_pure

/-- info: 'MinervaOrder.FutureEvidence.join_map_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.join_map_unit

/-- info: 'MinervaOrder.FutureEvidence.join_associative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.join_associative

/-- info: 'MinervaOrder.FutureEvidence.comparison_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.comparison_unit

/-- info: 'MinervaOrder.FutureEvidence.comparison_multiplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.comparison_multiplication

/-- info: 'MinervaOrder.FutureEvidence.monad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.monad
