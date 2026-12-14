import ExactHistory.PhysicalRefinement
import MinervaOrder.CommunicationExchange

/-!
# Generated observations of exact exchanges

The existing generated constructor separates every boundary delta. Availability
is supplied by the semantic configuration; this is not a Rust ledger producer.
-/

namespace ExactHistory.Communication

open Aeneas Aeneas.Std Result exact_history MinervaOrder CommunicationHistory

variable (space : IdentitySpace) {Name : Type*} [DecidableEq Name]
variable (C : Configuration (Fin space.outputs.val) (Fin space.inputs.val) (Fin space.events.val) Name)

def boundaryFact (done : Finset (Fin space.events.val)) (event : Fin space.events.val)
    (opportunity : CommunicationHistory.Opportunity C) : Result (Option exact_history.Fact) :=
  exact_history.Fact.between (encodeOpportunity space C opportunity) (index event)
    (decide (opportunity ∈ C.available done))
    (decide (opportunity ∈ C.available (insert event done)))
    (decide (opportunity ∈ C.consumed event))

private theorem boundaryFact_offer (done : Finset (Fin space.events.val))
    (event : Fin space.events.val) (u : CommunicationHistory.Opportunity C) :
    boundaryFact space C done event u = ok (some (encodeFact space C (.offer u (some event)))) ↔
      .offer u (some event) ∈ C.delta done event := by
  rw [boundaryFact, between]
  by_cases offered : Fact.offer u (some event) ∈ C.delta done event
  · simp [offered]
  · by_cases lost : Fact.lost u event ∈ C.delta done event <;> simp [offered, lost, encodeFact]

private theorem boundaryFact_loss (done : Finset (Fin space.events.val))
    (event : Fin space.events.val) (u : CommunicationHistory.Opportunity C) :
    boundaryFact space C done event u = ok (some (encodeFact space C (.lost u event))) ↔
      .lost u event ∈ C.delta done event := by
  rw [boundaryFact, between]
  by_cases offered : Fact.offer u (some event) ∈ C.delta done event
  · have absent : Fact.lost u event ∉ C.delta done event := by
      intro lost
      exact ((C.mem_delta_offer _ _ _ _).mp offered).2.2
        ((C.mem_delta_loss _ _ _ _).mp lost).2.1
    simp [offered, absent, encodeFact]
  · by_cases lost : Fact.lost u event ∈ C.delta done event <;> simp [offered, lost]

theorem boundaryFact_equal_iff (left right : Finset (Fin space.events.val)) (event : Fin space.events.val) :
    (∀ u, boundaryFact space C left event u = boundaryFact space C right event u) ↔
      C.delta left event = C.delta right event := by
  constructor
  · intro equal
    ext fact
    cases fact with
    | offer u stamp =>
        by_cases same : stamp = some event
        · subst stamp
          rw [← boundaryFact_offer, ← boundaryFact_offer, equal u]
        · simp [C.mem_delta_offer, same]
    | lost u stamp =>
        by_cases same : stamp = event
        · subst stamp
          rw [← boundaryFact_loss, ← boundaryFact_loss, equal u]
        · simp [C.mem_delta_loss, same]
  · intro equal u
    simp only [boundaryFact, between, equal]

theorem generated_commutation_iff (done : Finset (Fin space.events.val))
    {first second : Fin space.events.val} (distinct : first ≠ second) :
    ((∀ u, boundaryFact space C done first u = boundaryFact space C (insert second done) first u) ∧
      (∀ u, boundaryFact space C (insert first done) second u = boundaryFact space C done second u)) ↔
      C.LedgerCommutes done first second := by
  rw [boundaryFact_equal_iff, boundaryFact_equal_iff, C.ledgerCommutes_iff done distinct]

theorem generated_replay_exchange_iff {pre suffix : List (Fin space.events.val)}
    {first second : Fin space.events.val} (distinct : first ≠ second)
    {leftState rightState : Finset (Fin space.events.val) × CommunicationHistory.Ledger C}
    (left : C.replay (pre ++ first :: second :: suffix) C.initial = some leftState)
    (right : C.replay (pre ++ second :: first :: suffix) C.initial = some rightState) :
    leftState.2 = rightState.2 ↔
      ((∀ u, boundaryFact space C pre.toFinset first u =
        boundaryFact space C (insert second pre.toFinset) first u) ∧
      (∀ u, boundaryFact space C (insert first pre.toFinset) second u =
        boundaryFact space C pre.toFinset second u)) := by
  rw [C.replay_exchange_iff left right, generated_commutation_iff space C _ distinct]

theorem exchange_comparison (left right : Record space C) (budget : Std.Usize)
    {pre suffix : List (Fin space.events.val)} {first second : Fin space.events.val}
    {leftDone rightDone : Finset (Fin space.events.val)}
    (left_replay : C.replay (pre ++ first :: second :: suffix) C.initial = some (leftDone, left.ledger))
    (right_replay : C.replay (pre ++ second :: first :: suffix) C.initial = some (rightDone, right.ledger)) :
    ∃ r, Checked.equal_facts left.raw right.raw budget = ok r ∧
      erase (fun p => (p.1, p.2.val)) r =
        if comparisonWork left.raw.facts.val right.raw.facts.val ≤ budget.val then
          .ok (decide (C.LedgerCommutes pre.toFinset first second),
            budget.val - comparisonWork left.raw.facts.val right.raw.facts.val)
        else .error .WorkBudget := by
  obtain ⟨r, returned, result⟩ := record_equality space C left right budget
  refine ⟨r, returned, ?_⟩
  have equal : left.ledger = right.ledger ↔ C.LedgerCommutes pre.toFinset first second :=
    C.replay_exchange_iff left_replay right_replay
  simpa only [equal] using result

end ExactHistory.Communication

/-- info: 'ExactHistory.Communication.boundaryFact_equal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.boundaryFact_equal_iff

/-- info: 'ExactHistory.Communication.generated_commutation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.generated_commutation_iff

/-- info: 'ExactHistory.Communication.generated_replay_exchange_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.generated_replay_exchange_iff

/-- info: 'ExactHistory.Communication.exchange_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.exchange_comparison
