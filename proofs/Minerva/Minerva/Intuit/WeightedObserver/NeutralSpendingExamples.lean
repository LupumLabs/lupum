import Minerva.Intuit.WeightedObserver.NeutralSpending
import Minerva.Intuit.WeightedObserver.Realization

/-! Boundary examples for the complete-return neutral-spending policy. -/

namespace Minerva.Intuit.WeightedObserver.NeutralSpending.Examples

open MinervaOrder.Intuitionistic

theorem budget_zero_refuses_acquisition :
    (invoke (missing 0) .acquire).effect = .refused ∧
    (invoke (missing 0) .acquire).returnedOwner = missing 0 := by
  simp [invoke, missing]

theorem budget_one_acquires :
    (invoke (missing 1) .acquire).effect = .acquire () ∧
    (invoke (missing 1) .acquire).returnedOwner = acquired 0 := by
  simp [invoke, missing]

theorem budget_one_refuses_neutral_spending :
    (invoke (missing 1) .spendTwo).effect = .refused ∧
    (invoke (missing 1) .spendThree).effect = .refused ∧
    (invoke (missing 1) .spendTwo).returnedOwner = missing 1 ∧
    (invoke (missing 1) .spendThree).returnedOwner = missing 1 := by
  simp [invoke, missing]

theorem budget_two_spends_to_zero :
    (invoke (missing 2) .spendTwo).effect = .neutral ∧
    (invoke (missing 2) .spendTwo).returnedOwner = missing 0 := by
  simp [invoke, missing]

theorem budget_one_cannot_reach_zero :
    ¬ execution.calls.Reach (missing 1) (missing 0) := by
  rw [reach_missing_iff]
  unfold BudgetAccess
  decide

theorem budget_two_reaches_zero : execution.calls.Reach (missing 2) (missing 0) := by
  apply (reach_missing_iff 2 0).mpr
  exact Or.inr (by decide)

theorem budget_zero_forces_neg_p : model.Forces ⟨missing 0⟩ p.neg := by
  change model.Forces ⟨missing 0⟩ (phi 1)
  apply (forces_phi_iff 1 (by decide) _).mpr
  exact Or.inr rfl

theorem budget_one_two_separated :
    model.Forces ⟨missing 1⟩ (psi 3) ∧ ¬ model.Forces ⟨missing 2⟩ (psi 3) := by
  constructor
  · exact (separator 1 1).mpr le_rfl
  · intro forcing
    have impossible := (separator 1 2).mp forcing
    omega

/-- The weighted critical-sum classifier merges the states separated above. -/
theorem budget_one_two_same_weighted_class :
    cost.classify (present (missing 1)) 1 = cost.classify (present (missing 2)) 2 := by
  apply WeightedObserver.World.ext cost
  · rfl
  · decide

/-- Coverage and uniform acquisition alone do not supply classified descent. -/
theorem no_predecessor_coverage : ¬ execution.PredecessorCoverage cost := by
  intro predecessor
  have firstFloor : cost.floor (present (missing 1)) 1 = 1 := by decide
  obtain ⟨target, receipts, path, sameMask, previous⟩ := predecessor (missing 1)
    (by change 0 < cost.floor (present (missing 1)) 1; rw [firstFloor]; decide)
  cases target with
  | mk hasP credit =>
    cases hasP with
    | true => simp [execution, present, missing] at sameMask
    | false =>
      have accessible := (reach_missing_iff 1 credit).mp path.reach
      have sameCredit : credit = 1 := by unfold BudgetAccess at accessible; omega
      subst credit
      change cost.floor (present (missing 1)) 1 =
        cost.floor (present (missing 1)) (cost.floor (present (missing 1)) 1 - 1) at previous
      rw [firstFloor, Nat.sub_self, cost.floor_zero] at previous
      omega

theorem acquired_budgets_same_theory (source target : Nat) (formula : Formula Unit) :
    model.Forces ⟨acquired source⟩ formula ↔ model.Forces ⟨acquired target⟩ formula :=
  true_theory_eq _ _ rfl rfl formula

end Minerva.Intuit.WeightedObserver.NeutralSpending.Examples

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.budget_zero_refuses_acquisition' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.budget_zero_refuses_acquisition

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.budget_one_acquires' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.budget_one_acquires

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.budget_one_refuses_neutral_spending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.budget_one_refuses_neutral_spending

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.budget_two_spends_to_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.budget_two_spends_to_zero

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.budget_one_cannot_reach_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.budget_one_cannot_reach_zero

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.budget_two_reaches_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.budget_two_reaches_zero

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.budget_zero_forces_neg_p' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.budget_zero_forces_neg_p

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.budget_one_two_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.budget_one_two_separated

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.budget_one_two_same_weighted_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.budget_one_two_same_weighted_class

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.no_predecessor_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.no_predecessor_coverage

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.acquired_budgets_same_theory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.Examples.acquired_budgets_same_theory
