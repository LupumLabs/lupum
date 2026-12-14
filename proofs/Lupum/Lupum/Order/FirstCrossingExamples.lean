import Lupum.Order.FirstCrossing
import Mathlib.Tactic.FinCases

/-!
# First-crossing examples

An antitone step reading crosses after `1` but not at `1`. Its crossing infimum
is `1`, a bracket `(1, 2]` exists, and no first crossing exists. Antitonicity
and a bracket thus do not give a first crossing.

Two affine guards both have contact at `hi` of one bracket. The least index with
contact crosses second. A family bracket thus resolves the first member only
when one member has contact at `hi`.
-/

namespace Lupum.Order.FirstCrossingExamples

open scoped NNReal

/-- An antitone step reading has a crossing infimum that is not attained. -/
theorem step_no_firstCrossing :
    let g : ℝ≥0 → ℝ := fun t => if t ≤ 1 then 1 else -1
    Antitone g ∧ sInf (CrossingSet id g 0) = 1 ∧ CrossingBracket id g 0 1 2 ∧
      ¬∃ τ, FirstCrossing id g 0 τ := by
  intro g
  have anti : Antitone g := by
    intro a b hab
    by_cases hb : b ≤ 1
    · simp [g, hb, hab.trans hb]
    · by_cases ha : a ≤ 1 <;> simp [g, ha, hb]
  have set : CrossingSet id g 0 = Set.Ioi 1 := by
    ext t
    by_cases ht : t ≤ 1
    · simp [CrossingSet, g, ht, not_lt.mpr ht]
    · simp [CrossingSet, g, ht, not_le.mp ht]
  have inf : sInf (CrossingSet id g 0) = 1 := by rw [set]; exact csInf_Ioi
  refine ⟨anti, inf, ⟨by norm_num, by simp [g], by simp [g]⟩, fun found => ?_⟩
  have mem := (exists_firstCrossing_iff (OrderBot.bddBelow _)).mp found
  rw [inf, set] at mem
  exact lt_irrefl (1 : ℝ≥0) mem

/-- The least index crossed at `hi` need not be the first member to cross. -/
theorem least_index_not_first :
    let g : Fin 2 → ℝ≥0 → ℝ := fun i t => if i = 0 then 9 / 10 - t else 6 / 10 - t
    CrossingBracketAny id g 0 Finset.univ (1 / 2) 1 ∧
      FirstCrossing id (g 0) 0 (9 / 10) ∧ FirstCrossing id (g 1) 0 (6 / 10) ∧
      g 0 (id 1) ≤ 0 ∧ g 1 (id 1) ≤ 0 := by
  intro g
  have g0 : ∀ t, g 0 t = 9 / 10 - t := fun t => by simp [g]
  have g1 : ∀ t, g 1 t = 6 / 10 - t := fun t => by simp [g]
  refine ⟨⟨by norm_num, fun i _ => ?_, ⟨0, by simp, ?_⟩⟩, ⟨?_, fun t lt => ?_⟩,
    ⟨?_, fun t lt => ?_⟩, ?_, ?_⟩
  · fin_cases i
    · simp only [id, Fin.zero_eta, g0, Pi.zero_apply]; norm_num
    · simp only [id, Fin.mk_one, g1, Pi.zero_apply]; norm_num
  all_goals simp only [id, g0, g1, Pi.zero_apply]
  all_goals try norm_num
  · have : (t : ℝ) < 9 / 10 := by exact_mod_cast lt
    linarith
  · have : (t : ℝ) < 6 / 10 := by exact_mod_cast lt
    linarith

end Lupum.Order.FirstCrossingExamples

/-- info: 'Lupum.Order.FirstCrossingExamples.step_no_firstCrossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.FirstCrossingExamples.step_no_firstCrossing

/-- info: 'Lupum.Order.FirstCrossingExamples.least_index_not_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.FirstCrossingExamples.least_index_not_first
