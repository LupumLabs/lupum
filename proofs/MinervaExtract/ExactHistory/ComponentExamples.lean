import ExactHistory.Components
import ExactHistory.ContextualExamples

/-! Component evidence over validated physical tables preserves the generated comparison budget. -/

namespace ExactHistory.ComponentExamples

open Aeneas Aeneas.Std Result exact_history MinervaOrder CommunicationHistory

private abbrev tables := Contextual.Examples.tables
private abbrev configuration := Physical.configuration tables Contextual.Examples.tables_valid

local instance : NeZero (Physical.space tables).events.val := ⟨by decide⟩

private def left : CompleteRun configuration := ⟨[0, 1, 2], by decide, by decide⟩
private def sameHead : CompleteRun configuration := ⟨[0, 2, 1], by decide, by decide⟩
private def differentHead : CompleteRun configuration := ⟨[1, 0, 2], by decide, by decide⟩

theorem physical_component_membership :
    CompleteRun.SameComponent left sameHead ∧ ¬CompleteRun.SameComponent left differentHead := by
  rw [left.component_iff_respects sameHead (by decide),
    left.component_iff_respects differentHead (by decide)]
  constructor
  · intro first second
    fin_cases first <;> fin_cases second <;> decide
  · intro order
    have inverted := order 0 1 (by decide)
    contradiction

theorem generated_component_budget (budget : Std.Usize) :
    ∃ r, Checked.equal_facts Contextual.Examples.left.raw Contextual.Examples.sameHead.raw budget = ok r ∧
      erase (fun p => (p.1, p.2.val)) r =
        if 112 ≤ budget.val then .ok (true, budget.val - 112) else .error .WorkBudget := by
  have order := (left.component_iff_respects sameHead (by decide)).mp physical_component_membership.1
  have left_record : Communication.Represents (Physical.space tables) configuration
      Contextual.Examples.left.raw left.ledger := by unfold Communication.Represents; decide
  have right_record : Communication.Represents (Physical.space tables) configuration
      Contextual.Examples.sameHead.raw sameHead.ledger := by unfold Communication.Represents; decide
  obtain ⟨r, returned, result⟩ := Communication.component_comparison_accepts (Physical.space tables)
    configuration left sameHead _ _ left_record right_record budget (by decide) order
  have cost : comparisonWork Contextual.Examples.left.raw.facts.val
      Contextual.Examples.sameHead.raw.facts.val = 112 := by decide
  exact ⟨r, returned, by simpa only [cost] using result⟩

theorem generated_keyed_budget (budget : Std.Usize) :
    ∃ r, Checked.equal_facts Contextual.Examples.left.raw Contextual.Examples.differentHead.raw budget = ok r ∧
      erase (fun p => (p.1, p.2.val)) r =
        if 112 ≤ budget.val then .ok (false, budget.val - 112) else .error .WorkBudget := by
  have keys : CompleteRun.SameMissingOrientations left differentHead := by
    unfold CompleteRun.SameMissingOrientations
    decide
  have left_record : Communication.Represents (Physical.space tables) configuration
      Contextual.Examples.left.raw left.ledger := by unfold Communication.Represents; decide
  have right_record : Communication.Represents (Physical.space tables) configuration
      Contextual.Examples.differentHead.raw differentHead.ledger := by unfold Communication.Represents; decide
  obtain ⟨r, returned, result⟩ := Communication.keyed_component_comparison (Physical.space tables)
    configuration left differentHead _ _ left_record right_record budget (by decide) keys
  have cost : comparisonWork Contextual.Examples.left.raw.facts.val
      Contextual.Examples.differentHead.raw.facts.val = 112 := by decide
  have outside := (left.component_iff_respects differentHead (by decide)).not.mp physical_component_membership.2
  exact ⟨r, returned, by simpa only [cost, decide_eq_false outside] using result⟩

end ExactHistory.ComponentExamples

/-- info: 'ExactHistory.ComponentExamples.physical_component_membership' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ComponentExamples.physical_component_membership
/-- info: 'ExactHistory.ComponentExamples.generated_component_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ComponentExamples.generated_component_budget

/-- info: 'ExactHistory.ComponentExamples.generated_keyed_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ComponentExamples.generated_keyed_budget
