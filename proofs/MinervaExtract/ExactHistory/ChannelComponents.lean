import ExactHistory.Channels
import MinervaOrder.CommunicationChannelComponents

/-! Coupled component evidence refines the existing global record comparison. -/

namespace ExactHistory.Communication

open Aeneas Aeneas.Std Result exact_history MinervaOrder CommunicationHistory

variable (space : IdentitySpace) {Name : Type*} [DecidableEq Name]
variable (C : Configuration (Fin space.outputs.val) (Fin space.inputs.val) (Fin space.events.val) Name)

theorem channel_component_comparison_accepts (reference other : CompleteRun C) (left right : Checked)
    (left_record : Represents space C left reference.ledger)
    (right_record : Represents space C right other.ledger) (budget : Std.Usize)
    (order : HistoryFibers.Respects reference.channelComponentEdge other.word) :
    ∃ r, Checked.equal_facts left right budget = ok r ∧
      erase (fun p => (p.1, p.2.val)) r =
        if comparisonWork left.facts.val right.facts.val ≤ budget.val then
          .ok (true, budget.val - comparisonWork left.facts.val right.facts.val)
        else .error .WorkBudget := by
  obtain ⟨r, returned, result⟩ := record_equality space C
    ⟨left, reference.ledger, left_record⟩ ⟨right, other.ledger, right_record⟩ budget
  exact ⟨r, returned, by simpa only [reference.channel_component_ledger other order, decide_true] using result⟩

theorem channel_keyed_comparison (reference other : CompleteRun C) (left right : Checked)
    (left_record : Represents space C left reference.ledger)
    (right_record : Represents space C right other.ledger) (budget : Std.Usize)
    (keys : CompleteRun.SameChannelOrientations reference other) :
    ∃ r answer, Checked.equal_facts left right budget = ok r ∧
      (answer = true ↔ HistoryFibers.Respects reference.channelComponentEdge other.word) ∧
      erase (fun p => (p.1, p.2.val)) r =
        if comparisonWork left.facts.val right.facts.val ≤ budget.val then
          .ok (answer, budget.val - comparisonWork left.facts.val right.facts.val)
        else .error .WorkBudget := by
  obtain ⟨r, returned, result⟩ := record_equality space C
    ⟨left, reference.ledger, left_record⟩ ⟨right, other.ledger, right_record⟩ budget
  refine ⟨r, decide (reference.ledger = other.ledger), returned, ?_, result⟩
  rw [decide_eq_true_eq, ← reference.channel_component_iff_respects other,
    reference.channel_component_iff_ledger_and_orientations other]
  exact ⟨fun same => ⟨same, keys⟩, And.left⟩

end ExactHistory.Communication

/-- info: 'ExactHistory.Communication.channel_component_comparison_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.channel_component_comparison_accepts
/-- info: 'ExactHistory.Communication.channel_keyed_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.channel_keyed_comparison
