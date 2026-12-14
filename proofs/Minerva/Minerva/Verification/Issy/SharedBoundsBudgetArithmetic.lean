import Mathlib.Data.Nat.Order.Lemmas
import Lean.Elab.Tactic.Omega

/-! Residual-balance witnesses only; no execution or authority is constructed. -/

namespace Minerva.Verification.Issy.SharedBoundsBudgetArithmetic

/-- Retain excess balance for a saturated class; otherwise drain to its exact residual. -/
def remainingFor (credits missing acquired residual : Nat) : Nat :=
  if residual = missing - acquired then credits - acquired else residual

theorem remainingFor_spec (credits missing acquired residual : Nat)
    (capacity : acquired + residual ≤ min credits missing) :
    remainingFor credits missing acquired residual ≤ credits ∧
      acquired ≤ credits - remainingFor credits missing acquired residual ∧
      min (remainingFor credits missing acquired residual) (missing - acquired) = residual ∧
      (residual = missing - acquired →
        remainingFor credits missing acquired residual = credits - acquired) ∧
      (residual < missing - acquired →
        remainingFor credits missing acquired residual = residual) := by
  have creditCapacity : acquired + residual ≤ credits :=
    capacity.trans (Nat.min_le_left credits missing)
  have missingCapacity : acquired + residual ≤ missing :=
    capacity.trans (Nat.min_le_right credits missing)
  have bounded : residual ≤ missing - acquired := by omega
  by_cases saturated : residual = missing - acquired
  · simp only [remainingFor, if_pos saturated]
    have enough : missing - acquired ≤ credits - acquired := by omega
    refine ⟨by omega, by omega, ?_, fun _ => True.intro, ?_⟩
    · exact (Nat.min_eq_right enough).trans saturated.symm
    · intro impossible
      omega
  · simp only [remainingFor, if_neg saturated]
    exact ⟨by omega, by omega, Nat.min_eq_left bounded,
      fun impossible => False.elim (saturated impossible), fun _ => True.intro⟩

/-- Acquisitions precede any identity debits; the total never exceeds the original grant. -/
theorem debit_decomposition (credits missing acquired residual : Nat)
    (capacity : acquired + residual ≤ min credits missing) :
    credits - remainingFor credits missing acquired residual =
      acquired + (credits - acquired - remainingFor credits missing acquired residual) ∧
      credits - remainingFor credits missing acquired residual ≤ credits ∧
      remainingFor credits missing acquired residual +
        (credits - remainingFor credits missing acquired residual) = credits := by
  obtain ⟨retained, acquisitions, _⟩ :=
    remainingFor_spec credits missing acquired residual capacity
  constructor
  · omega
  · constructor <;> omega

end Minerva.Verification.Issy.SharedBoundsBudgetArithmetic

/-- info: 'Minerva.Verification.Issy.SharedBoundsBudgetArithmetic.remainingFor' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsBudgetArithmetic.remainingFor

/-- info: 'Minerva.Verification.Issy.SharedBoundsBudgetArithmetic.remainingFor_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsBudgetArithmetic.remainingFor_spec

/-- info: 'Minerva.Verification.Issy.SharedBoundsBudgetArithmetic.debit_decomposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsBudgetArithmetic.debit_decomposition
