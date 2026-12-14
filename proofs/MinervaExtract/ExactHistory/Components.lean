import ExactHistory.Refinement
import MinervaOrder.CommunicationWholeFibers

/-!
Component membership entails acceptance by the generated ledger comparator.
Matching missing-Pair orientations make comparison decide component membership.
Acceptance alone does not establish membership in that component.
-/

namespace ExactHistory.Communication

open Aeneas Aeneas.Std Result exact_history MinervaOrder CommunicationHistory

variable (space : IdentitySpace) {Name : Type*} [DecidableEq Name]
variable (C : Configuration (Fin space.outputs.val) (Fin space.inputs.val) (Fin space.events.val) Name)

theorem component_comparison_accepts (reference other : CompleteRun C) (left right : Checked)
    (left_record : Represents space C left reference.ledger)
    (right_record : Represents space C right other.ledger) (budget : Std.Usize)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i)
    (order : HistoryFibers.Respects reference.componentEdge other.word) :
    ∃ r, Checked.equal_facts left right budget = ok r ∧
      erase (fun p => (p.1, p.2.val)) r =
        if comparisonWork left.facts.val right.facts.val ≤ budget.val then
          .ok (true, budget.val - comparisonWork left.facts.val right.facts.val)
        else .error .WorkBudget := by
  obtain ⟨r, returned, result⟩ := record_equality space C
    ⟨left, reference.ledger, left_record⟩ ⟨right, other.ledger, right_record⟩ budget
  exact ⟨r, returned, by simpa only [reference.component_ledger other channel order, decide_true] using result⟩

theorem keyed_component_comparison (reference other : CompleteRun C) (left right : Checked)
    (left_record : Represents space C left reference.ledger)
    (right_record : Represents space C right other.ledger) (budget : Std.Usize)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i)
    (keys : CompleteRun.SameMissingOrientations reference other) :
    ∃ r, Checked.equal_facts left right budget = ok r ∧
      erase (fun p => (p.1, p.2.val)) r =
        if comparisonWork left.facts.val right.facts.val ≤ budget.val then
          .ok (decide (HistoryFibers.Respects reference.componentEdge other.word),
            budget.val - comparisonWork left.facts.val right.facts.val)
        else .error .WorkBudget := by
  obtain ⟨r, returned, result⟩ := record_equality space C
    ⟨left, reference.ledger, left_record⟩ ⟨right, other.ledger, right_record⟩ budget
  have criterion : reference.ledger = other.ledger ↔
      HistoryFibers.Respects reference.componentEdge other.word := by
    constructor
    · intro same
      exact (reference.component_iff_respects other channel).mp
        ((reference.component_iff_missing_orientations other channel same).mpr keys)
    · exact reference.component_ledger other channel
  exact ⟨r, returned, by simpa only [criterion] using result⟩

theorem all_pairs_component_comparison (reference other : CompleteRun C) (left right : Checked)
    (left_record : Represents space C left reference.ledger)
    (right_record : Represents space C right other.ledger) (budget : Std.Usize)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i)
    (observed : ∀ o i, ∃ stamp, CommunicationHistory.Fact.offer (.pair o i) stamp ∈ reference.ledger) :
    ∃ r, Checked.equal_facts left right budget = ok r ∧
      erase (fun p => (p.1, p.2.val)) r =
        if comparisonWork left.facts.val right.facts.val ≤ budget.val then
          .ok (decide (HistoryFibers.Respects reference.componentEdge other.word),
            budget.val - comparisonWork left.facts.val right.facts.val)
        else .error .WorkBudget := by
  apply keyed_component_comparison space C reference other left right left_record right_record budget channel
  intro o i missing
  obtain ⟨stamp, offered⟩ := observed o i
  exact False.elim (missing stamp offered)

end ExactHistory.Communication

/-- info: 'ExactHistory.Communication.component_comparison_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.component_comparison_accepts

/-- info: 'ExactHistory.Communication.keyed_component_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.keyed_component_comparison

/-- info: 'ExactHistory.Communication.all_pairs_component_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.all_pairs_component_comparison
