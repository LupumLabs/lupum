import Mathlib.Data.Nat.Order.Lemmas
import Lean.Elab.Tactic.Omega

/-! The numerical forward condition for a membership-preserving budget transition. -/

namespace Minerva.Verification.Issy.SharedBoundsBudgetForward

theorem capped_capacity (credits nextCredits missing acquired : Nat)
    (acquisitions : acquired ≤ missing)
    (debit : acquired + nextCredits ≤ credits) :
    acquired + min nextCredits (missing - acquired) ≤ min credits missing := by
  have creditBound := Nat.min_le_left nextCredits (missing - acquired)
  have missingBound := Nat.min_le_right nextCredits (missing - acquired)
  exact le_min (by omega) (by omega)

end Minerva.Verification.Issy.SharedBoundsBudgetForward

/-- info: 'Minerva.Verification.Issy.SharedBoundsBudgetForward.capped_capacity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsBudgetForward.capped_capacity
