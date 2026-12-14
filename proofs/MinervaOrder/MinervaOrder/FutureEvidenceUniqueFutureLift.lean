import MinervaOrder.FutureEvidenceWorldRestrictionCoherence

/-!
# Unique future-arrow lifts reconstruct profiles

The certificate is geometric: the map on outgoing arrows, including their
targets, is bijective. Profile invertibility and exact algebra restriction
are consequences.
-/

namespace MinervaOrder.FutureEvidence.WorldLift

open CategoryTheory

universe u

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (J : D ⥤ C)

def futureMap (d : D) : (Σ e : D, d ⟶ e) → (Σ c : C, J.obj d ⟶ c) :=
  fun p => ⟨J.obj p.1, J.map p.2⟩

/-- Targets are part of the lift; no skeletal or thin-category premise is used. -/
def UniqueFutureLift : Prop := ∀ d, Function.Bijective (futureMap J d)

set_option backward.isDefEq.respectTransparency false in
theorem hull_map_eq (lifts : UniqueFutureLift J) {B : C ⥤ Type u} {d e : D}
    (R : Behavior (J ⋙ B) d) (h : d ⟶ e) : hull J R (J.map h) = {x | x ∈ R.app h} := by
  ext x
  constructor
  · rintro ⟨k, a, b, factor, y, member, rfl⟩
    obtain ⟨⟨t, g⟩, liftEq⟩ := (lifts k).surjective ⟨J.obj e, b⟩
    have combined : futureMap J d ⟨t, a ≫ g⟩ = futureMap J d ⟨e, h⟩ := by
      change (⟨J.obj t, J.map (a ≫ g)⟩ : Σ c, J.obj d ⟶ c) = ⟨J.obj e, J.map h⟩
      rw [J.map_comp]
      have mapped := congrArg (fun p : Σ c, J.obj k ⟶ c =>
        (⟨p.1, J.map a ≫ p.2⟩ : Σ c, J.obj d ⟶ c)) liftEq
      exact mapped.trans (congrArg (Sigma.mk (J.obj e)) factor)
    have same := (lifts d).injective combined
    obtain ⟨rfl, sameArrow⟩ := Sigma.mk.inj_iff.mp same
    have gEq : J.map g = b := eq_of_heq (Sigma.mk.inj liftEq).2
    have aEq : a ≫ g = h := eq_of_heq sameArrow
    rw [← gEq]
    exact aEq ▸ R.transport a g member
  · exact fun member => hull_intro J R h member

theorem hullFinite_of_uniqueFutureLift (lifts : UniqueFutureLift J) : HullFinite J := by
  intro B d R c f
  obtain ⟨⟨e, h⟩, same⟩ := (lifts d).surjective ⟨c, f⟩
  obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp same
  rw [hull_map_eq J lifts]
  exact (R.app h).finite_toSet

set_option backward.isDefEq.respectTransparency false in
theorem precompose_hull_of_uniqueFutureLift (lifts : UniqueFutureLift J)
    (finite : HullFinite J) {B : C ⥤ Type u} {d : D} (R : Behavior (J ⋙ B) d) :
    (hullProfile J finite R).precompose J = R := by
  apply Behavior.ext_mem
  intro e h x
  change x ∈ (hullProfile J finite R).app (J.map h) ↔ _
  rw [mem_hullProfile, hull_map_eq J lifts]
  rfl

theorem profileBijective_of_uniqueFutureLift (lifts : UniqueFutureLift J) : ProfileBijective J := by
  intro B d
  constructor
  · intro Q R same
    apply Behavior.ext
    intro c f
    obtain ⟨⟨e, h⟩, mapped⟩ := (lifts d).surjective ⟨c, f⟩
    obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp mapped
    exact congrArg (fun P : Behavior (J ⋙ B) d => P.app h) same
  · intro R
    exact ⟨hullProfile J (hullFinite_of_uniqueFutureLift J lifts) R,
      precompose_hull_of_uniqueFutureLift J lifts _ R⟩

theorem UniqueFutureLift.exact (lifts : UniqueFutureLift J) : Exact J :=
  exact_of_profileBijective J (profileBijective_of_uniqueFutureLift J lifts)

theorem uniqueFutureLift_id : UniqueFutureLift (𝟭 C) :=
  fun _ => ⟨fun _ _ same => same, fun p => ⟨p, rfl⟩⟩

theorem UniqueFutureLift.comp {E : Type u} [Category.{u} E] (K : E ⥤ D)
    (first : UniqueFutureLift J) (second : UniqueFutureLift K) :
    UniqueFutureLift (K ⋙ J) :=
  fun d => (first (K.obj d)).comp (second d)

theorem tope_uniqueFutureLift (T : Tope C) : UniqueFutureLift T.inclusion := by
  intro d
  constructor
  · rintro ⟨⟨c, hc⟩, f⟩ ⟨⟨e, he⟩, g⟩ same
    obtain ⟨rfl, sameArrow⟩ := Sigma.mk.inj_iff.mp same
    have eq : f = g := by
      apply ObjectProperty.hom_ext
      exact eq_of_heq sameArrow
    cases eq
    rfl
  · rintro ⟨c, f⟩
    exact ⟨⟨⟨c, T.up f d.property⟩, ObjectProperty.homMk f⟩, rfl⟩

theorem projection_uniqueFutureLift (A : C ⥤ Type u) :
    UniqueFutureLift (CategoryOfElements.π A) := by
  intro x
  constructor
  · rintro ⟨⟨c, a⟩, ⟨f, hf⟩⟩ ⟨⟨d, b⟩, ⟨g, hg⟩⟩ same
    obtain ⟨rfl, sameArrow⟩ := Sigma.mk.inj_iff.mp same
    have arrowEq : f = g := eq_of_heq sameArrow
    subst g
    have tagEq : a = b := hf.symm.trans hg
    subst b
    rfl
  · rintro ⟨c, f⟩
    exact ⟨⟨⟨c, A.map f x.2⟩, CategoryOfElements.homMk _ _ f rfl⟩, rfl⟩

theorem context_uniqueFutureLift {A B : C ⥤ Type u} (θ : A ⟶ B) :
    UniqueFutureLift (CategoryOfElements.map θ) := by
  intro x
  let first := futureMap (CategoryOfElements.map θ) x
  let second := futureMap (CategoryOfElements.π B) ((CategoryOfElements.map θ).obj x)
  have combined : Function.Bijective (second ∘ first) := projection_uniqueFutureLift A x
  have outer := projection_uniqueFutureLift B ((CategoryOfElements.map θ).obj x)
  exact ⟨fun _ _ same => combined.injective (congrArg second same), fun y => by
    obtain ⟨z, same⟩ := combined.surjective (second y)
    exact ⟨z, outer.injective same⟩⟩

end MinervaOrder.FutureEvidence.WorldLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.futureMap' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.futureMap

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.UniqueFutureLift' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.UniqueFutureLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hull_map_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hull_map_eq

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hullFinite_of_uniqueFutureLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hullFinite_of_uniqueFutureLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.precompose_hull_of_uniqueFutureLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.precompose_hull_of_uniqueFutureLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.profileBijective_of_uniqueFutureLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.profileBijective_of_uniqueFutureLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.UniqueFutureLift.exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.UniqueFutureLift.exact

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.uniqueFutureLift_id' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.uniqueFutureLift_id

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.UniqueFutureLift.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.UniqueFutureLift.comp

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.tope_uniqueFutureLift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.tope_uniqueFutureLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.projection_uniqueFutureLift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.projection_uniqueFutureLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.context_uniqueFutureLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.context_uniqueFutureLift
