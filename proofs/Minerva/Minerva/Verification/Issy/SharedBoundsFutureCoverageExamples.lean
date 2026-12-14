import Minerva.Verification.Issy.SharedBoundsFutureCoverage
import Minerva.Verification.Issy.SharedBoundsFutureControls

/-! Implication observes shared future capacity; non-forcing is not persistent knowledge. -/

namespace Minerva.Verification.Issy.SharedBoundsFutureCoverageExamples

open Aeneas Aeneas.Std
open SharedBoundsFutureCore SharedBoundsFutureControls SharedBoundsFutureForward
open SharedBoundsFutureCoverage

theorem two_credits_not_forcing_implication :
    ¬actualModel.Forces ⟨emptyPair (2#u32)⟩ SharedBoundsFrame.PImpliesNotQ := by
  intro forced
  have yes := (finite_evaluation_exact _ _).mpr forced
  have no : SharedBoundsFrame.finiteModel.evaluate SharedBoundsFrame.PImpliesNotQ
      (classify (emptyPair (2#u32))) = false := by decide
  rw [no] at yes
  cases yes

theorem two_credits_not_forcing_negation :
    ¬actualModel.Forces ⟨emptyPair (2#u32)⟩
      (MinervaOrder.Intuitionistic.Formula.neg SharedBoundsFrame.PImpliesNotQ) := by
  intro forced
  let formula : SharedBoundsFrame.IFormula :=
    MinervaOrder.Intuitionistic.Formula.neg SharedBoundsFrame.PImpliesNotQ
  have yes := (finite_evaluation_exact (emptyPair (2#u32)) formula).mpr forced
  have no : SharedBoundsFrame.finiteModel.evaluate
      formula
      (classify (emptyPair (2#u32))) = false := by decide
  rw [no] at yes
  cases yes

theorem identity_changes_non_forcing_answer :
    ¬actualModel.Forces ⟨emptyPair (2#u32)⟩ SharedBoundsFrame.PImpliesNotQ ∧
    actualModel.Forces ⟨afterCall (emptyPair (2#u32)) identityRequest⟩
      SharedBoundsFrame.PImpliesNotQ := by
  refine ⟨two_credits_not_forcing_implication, ?_⟩
  apply one_credit_forces_P_implies_not_Q
  all_goals decide

end Minerva.Verification.Issy.SharedBoundsFutureCoverageExamples

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureCoverageExamples.two_credits_not_forcing_implication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureCoverageExamples.two_credits_not_forcing_implication

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureCoverageExamples.two_credits_not_forcing_negation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureCoverageExamples.two_credits_not_forcing_negation

/-- info: 'Minerva.Verification.Issy.SharedBoundsFutureCoverageExamples.identity_changes_non_forcing_answer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFutureCoverageExamples.identity_changes_non_forcing_answer
