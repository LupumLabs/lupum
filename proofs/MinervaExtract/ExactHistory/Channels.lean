import ExactHistory.Refinement
import MinervaOrder.CommunicationChannelProjection

/-!
Channel-local observations feed the generated constructors using original table
indices. The local subtypes do not create a second registry or renumber events.
-/

namespace ExactHistory.Communication

open Aeneas Aeneas.Std Result exact_history MinervaOrder CommunicationHistory

variable (space : IdentitySpace) {Name : Type*} [DecidableEq Name]
variable (C : Configuration (Fin space.outputs.val) (Fin space.inputs.val) (Fin space.events.val) Name)

theorem encoded_channel_fact_injective (subject : Name) :
    Function.Injective (fun fact => encodeFact space C (C.channelFact subject fact)) :=
  (fact_injective space C).comp (C.channelFact_injective subject)

theorem channel_initial (subject : Name) (u : CommunicationHistory.Opportunity (C.onChannel subject)) :
    exact_history.Fact.initial (encodeOpportunity space C (C.channelOpportunity subject u))
      (decide (u ∈ (C.onChannel subject).available ∅)) =
      ok (if .offer u none ∈ (C.onChannel subject).initialLedger then
        some (encodeFact space C (C.channelFact subject (.offer u none))) else none) := by
  have available : u ∈ (C.onChannel subject).available ∅ ↔
      C.channelOpportunity subject u ∈ C.available ∅ := by
    simpa only [Configuration.mem_available] using C.channel_available subject ∅ u
  simp only [available, C.channel_initial_fact, Configuration.channelFact]
  exact initial space C (C.channelOpportunity subject u)

theorem channel_between (subject : Name) (done : Finset (Fin space.events.val)) (event : Fin space.events.val)
    (u : CommunicationHistory.Opportunity (C.onChannel subject)) :
    exact_history.Fact.between (encodeOpportunity space C (C.channelOpportunity subject u)) (index event)
      (decide (u ∈ (C.onChannel subject).available done))
      (decide (u ∈ (C.onChannel subject).available (insert event done)))
      (decide (u ∈ (C.onChannel subject).consumed event)) =
      ok (if .offer u (some event) ∈ (C.onChannel subject).delta done event then
        some (encodeFact space C (C.channelFact subject (.offer u (some event))))
      else if .lost u event ∈ (C.onChannel subject).delta done event then
        some (encodeFact space C (C.channelFact subject (.lost u event))) else none) := by
  have available (cut : Finset (Fin space.events.val)) : u ∈ (C.onChannel subject).available cut ↔
      C.channelOpportunity subject u ∈ C.available cut := by
    simpa only [Configuration.mem_available] using C.channel_available subject cut u
  simp only [available, C.channel_consumed, C.channel_delta_fact, Configuration.channelFact]
  exact between space C done event (C.channelOpportunity subject u)

theorem channel_comparison (reference other : CompleteRun C) (left right : Checked)
    (left_record : Represents space C left reference.ledger)
    (right_record : Represents space C right other.ledger) (budget : Std.Usize) :
    ∃ r, Checked.equal_facts left right budget = ok r ∧
      (erase (fun p => (p.1, p.2.val)) r =
        if comparisonWork left.facts.val right.facts.val ≤ budget.val then
          .ok (decide (reference.ledger = other.ledger),
            budget.val - comparisonWork left.facts.val right.facts.val)
        else .error .WorkBudget) ∧
      (reference.ledger = other.ledger ↔
        ∀ subject, (reference.onChannel subject).ledger = (other.onChannel subject).ledger) := by
  obtain ⟨r, returned, result⟩ := record_equality space C
    ⟨left, reference.ledger, left_record⟩ ⟨right, other.ledger, right_record⟩ budget
  exact ⟨r, returned, result, reference.ledger_eq_iff_channels other⟩

end ExactHistory.Communication

/-- info: 'ExactHistory.Communication.encoded_channel_fact_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.encoded_channel_fact_injective
/-- info: 'ExactHistory.Communication.channel_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.channel_initial
/-- info: 'ExactHistory.Communication.channel_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.channel_between
/-- info: 'ExactHistory.Communication.channel_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.channel_comparison
