import MinervaOrder.FutureEvidence
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Size of complete future profiles

A profile has boundedly many value occurrences, even with infinitely many
nonempty coordinates. The bounds count arrows, so parallel futures stay distinct.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory Cardinal

universe u

variable {C : Type u} [Category.{u} C] {B : C ⥤ Type u}

namespace Behavior

abbrev Occurrence {c : C} (R : Behavior B c) :=
  Σ p : (Σ d, c ⟶ d), ↥(R.app p.2)

theorem cardinal_occurrence_le {c : C} (R : Behavior B c) (β : Cardinal.{u})
    (infinite : ℵ₀ ≤ β) (arrows : #(Σ d, c ⟶ d) ≤ β) : #R.Occurrence ≤ β := by
  rw [Occurrence, Cardinal.mk_sigma]
  apply (Cardinal.sum_le_mk_mul_iSup _).trans
  apply (mul_le_mul' arrows ?_).trans (Cardinal.mul_eq_self infinite).le
  apply ciSup_le'
  intro p
  exact (Cardinal.lt_aleph0_of_finite ↥(R.app p.2)).le.trans infinite

private noncomputable def coordinates {c : C} (R : Behavior B c) :
    (Σ d, c ⟶ d) → Finset (Σ d, B.obj d) :=
  by
    classical
    exact fun p => (R.app p.2).image (Sigma.mk p.1)

private theorem coordinates_injective (c : C) :
    Function.Injective (coordinates (B := B) (c := c)) := by
  classical
  intro R S same
  apply Behavior.ext
  intro d f
  exact (Finset.image_injective sigma_mk_injective)
    (congrFun same ⟨d, f⟩)

theorem cardinal_le (c : C) (β ν : Cardinal.{u}) (infinite : ℵ₀ ≤ ν)
    (arrows : #(Σ d, c ⟶ d) ≤ β) (values : #(Σ d, B.obj d) ≤ ν) :
    #(Behavior B c) ≤ ν ^ β := by
  classical
  have finite_sets : #(Finset (Σ d, B.obj d)) ≤ ν :=
    (Cardinal.mk_le_of_surjective List.toFinset_surjective).trans
      ((Cardinal.mk_list_le_max _).trans (max_le infinite values))
  apply (Cardinal.mk_le_of_injective (coordinates_injective (B := B) c)).trans
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
  exact (Cardinal.power_le_power_right finite_sets).trans
    (Cardinal.power_le_power_left (ne_of_gt (Cardinal.aleph0_pos.trans_le infinite)) arrows)

end Behavior

theorem cardinal_profiles_le (B : C ⥤ Type u) (β ν : Cardinal.{u})
    (infinite : ℵ₀ ≤ ν) (worlds : #C ≤ ν)
    (arrows : ∀ c : C, #(Σ d, c ⟶ d) ≤ β) (values : #(Σ d, B.obj d) ≤ ν)
    (closed : ν ^ β ≤ ν) : #(Σ c, Behavior B c) ≤ ν := by
  rw [Cardinal.mk_sigma]
  apply (Cardinal.sum_le_mk_mul_iSup _).trans
  apply (mul_le_mul' worlds ?_).trans (Cardinal.mul_eq_self infinite).le
  exact ciSup_le' fun c => (Behavior.cardinal_le c β ν infinite (arrows c) values).trans closed

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Behavior.Occurrence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.Occurrence

/-- info: 'MinervaOrder.FutureEvidence.Behavior.cardinal_occurrence_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.cardinal_occurrence_le

/-- info: 'MinervaOrder.FutureEvidence.Behavior.cardinal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.cardinal_le

/-- info: 'MinervaOrder.FutureEvidence.cardinal_profiles_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.cardinal_profiles_le
