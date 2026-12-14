import ExactHistory.Exchange
import MinervaOrder.CommunicationExchangeKinds

/-! The single-channel rule refines the existing generated record comparator. -/

namespace ExactHistory.Communication

open Aeneas Aeneas.Std Result exact_history MinervaOrder CommunicationHistory

variable (space : IdentitySpace) {Name : Type*} [DecidableEq Name]
variable (C : Configuration (Fin space.outputs.val) (Fin space.inputs.val) (Fin space.events.val) Name)

theorem classified_exchange_comparison (left right : Record space C) (budget : Std.Usize)
    {pre suffix : List (Fin space.events.val)} {first second : Fin space.events.val}
    {leftDone rightDone : Finset (Fin space.events.val)}
    (left_replay : C.replay (pre ++ first :: second :: suffix) C.initial = some (leftDone, left.ledger))
    (right_replay : C.replay (pre ++ second :: first :: suffix) C.initial = some (rightDone, right.ledger))
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i) :
    ∃ r, Checked.equal_facts left.raw right.raw budget = ok r ∧
      erase (fun p => (p.1, p.2.val)) r =
        if comparisonWork left.raw.facts.val right.raw.facts.val ≤ budget.val then
          .ok (decide (C.SingleChannelExchangeRule pre.toFinset first second),
            budget.val - comparisonWork left.raw.facts.val right.raw.facts.val)
        else .error .WorkBudget := by
  obtain ⟨r, returned, result⟩ := exchange_comparison space C left right budget left_replay right_replay
  refine ⟨r, returned, ?_⟩
  have criterion : C.LedgerCommutes pre.toFinset first second ↔
      C.SingleChannelExchangeRule pre.toFinset first second :=
    (C.replay_exchange_iff left_replay right_replay).symm.trans
      (C.replay_single_channel_exchange_iff left_replay right_replay channel)
  simpa only [criterion] using result

end ExactHistory.Communication

/-- info: 'ExactHistory.Communication.classified_exchange_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Communication.classified_exchange_comparison
