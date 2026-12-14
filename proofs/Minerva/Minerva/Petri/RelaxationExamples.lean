import Minerva.Petri.Relaxation
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Relaxation examples

A ring of unit transfers keeps its total content under firing and under
first-order relaxation. A drain whose rate stops only at an empty input still
leaves the nonnegative orthant. Thus `RelaxedSolution.nonneg` must stop the rate
while the input is negative, not only at zero.
-/

namespace Minerva.Petri.RelaxationExamples

open MinervaOrder.PetriNet

/-- Action `a` moves one token from cell `a` to cell `a + 1`. -/
def ring (cells : ℕ) : Net (Fin (cells + 1)) (Fin (cells + 1)) where
  pre p a := if p = a then 1 else 0
  post p a := if p = a + 1 then 1 else 0
  initial _ := 1

theorem ring_runs_total (cells : ℕ) {m m' : Fin (cells + 1) → ℕ}
    {w : List (Fin (cells + 1))} (run : Runs (ring cells) m w m') :
    ∑ p, m' p = ∑ p, m p := by
  have flow : Semiflow (ring cells) (fun _ => (1 : ℚ)) :=
    total_semiflow _ fun a => by simp [ring]
  have total := flow.runs_invariant run
  simp only [one_mul] at total
  exact_mod_cast total

/-- First-order ring transport keeps the orthant and the total for `0 ≤ t`. -/
theorem ring_flow (cells : ℕ) {k : Fin (cells + 1) → ℝ} (k_nonneg : ∀ a, 0 ≤ k a)
    {t : ℝ} (ht : 0 ≤ t) (initial : Fin (cells + 1) → ℝ) (nonneg : ∀ p, 0 ≤ initial p) :
    (∀ p, 0 ≤ NormedSpace.exp (t • firstOrder (ring cells) k id) initial p) ∧
      ∑ p, NormedSpace.exp (t • firstOrder (ring cells) k id) initial p = ∑ p, initial p := by
  refine ⟨firstOrder_nonneg _ k_nonneg (fun _ _ outside => if_neg outside) ht initial nonneg, ?_⟩
  simpa using firstOrder_semiflow (ring cells) k id initial
    (total_semiflow (R := ℝ) _ fun a => by simp [ring]) t

/-- One input token and no output. -/
def drain : Net Unit Unit where
  pre _ _ := 1
  post _ _ := 0
  initial _ := 0

/-- Rates that stop only at an empty input do not keep the orthant. -/
theorem zero_consistency_insufficient :
    ∃ (rate : Unit → ℝ → ℝ) (n : ℝ → Unit → ℝ),
      RelaxedSolution drain rate n 0 1 ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ a, 0 ≤ rate a t) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ p a, 0 < drain.pre p a → n t p = 0 → rate a t = 0) ∧
      (∀ p, 0 ≤ n 0 p) ∧ n 1 () < 0 := by
  refine ⟨fun _ t => t / 2, fun t _ => -(t ^ 2) / 4, ?_, ?_, ?_, ?_, ?_⟩
  · refine RelaxedSolution.of_hasDerivAt 0 1 fun t _ => ?_
    refine ((hasDerivAt_pow 2 t).neg.div_const 4).congr_deriv ?_
    simp [effect, drain]
    ring
  · intro t ht _
    linarith [ht.1]
  · intro t _ _ _ _ empty
    have square : t ^ 2 = 0 := by linarith
    simp [pow_eq_zero_iff two_ne_zero |>.mp square]
  · intro _
    norm_num
  · norm_num

end Minerva.Petri.RelaxationExamples

/-- info: 'Minerva.Petri.RelaxationExamples.ring_runs_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.RelaxationExamples.ring_runs_total

/-- info: 'Minerva.Petri.RelaxationExamples.ring_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.RelaxationExamples.ring_flow

/-- info: 'Minerva.Petri.RelaxationExamples.zero_consistency_insufficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.RelaxationExamples.zero_consistency_insufficient
