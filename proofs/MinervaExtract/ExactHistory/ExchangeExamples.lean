import ExactHistory.Exchange
import ExactHistory.CausalityExamples
import MinervaOrder.CommunicationFiberExamples

/-! Exact generated facts distinguish physical diamonds and first support. -/

namespace ExactHistory.ExchangeExamples

open Aeneas Aeneas.Std Result exact_history MinervaOrder CommunicationHistory

private abbrev model := Physical.Examples.model

local instance : NeZero (Physical.space Physical.Examples.tables).events.val := ⟨by decide⟩
local instance : NeZero (Physical.space Physical.Examples.tables).outputs.val := ⟨by decide⟩
local instance : NeZero (Physical.space Physical.Examples.tables).inputs.val := ⟨by decide⟩

theorem communications_rigid : ¬model.LedgerCommutes ∅ 0 1 :=
  model.communications_do_not_commute (by decide) (by decide) (by decide) rfl rfl rfl

theorem selected_consumption_not_loss :
    Communication.boundaryFact (Physical.space Physical.Examples.tables) model ∅ 0 (.pair 0 0) = ok none ∧
      Communication.boundaryFact (Physical.space Physical.Examples.tables) model ∅ 0 (.site (.inl 0)) = ok none := by
  constructor <;> rfl

theorem competing_pair_loss :
    Communication.boundaryFact (Physical.space Physical.Examples.tables) model ∅ 0 (.pair 0 1) =
      ok (some (.Lost (.Pair 0#usize 1#usize) 0#usize)) ∧
      Communication.boundaryFact (Physical.space Physical.Examples.tables) model {1} 0 (.pair 0 1) = ok none := by
  constructor <;> rfl

private abbrev activationTables := Contextual.Examples.tables
private abbrev activations := Physical.configuration activationTables Contextual.Examples.tables_valid

local instance : NeZero (Physical.space activationTables).events.val := ⟨by decide⟩
local instance : NeZero (Physical.space activationTables).outputs.val := ⟨by decide⟩
local instance : NeZero (Physical.space activationTables).inputs.val := ⟨by decide⟩

theorem first_support_guard :
    ¬activations.LedgerCommutes ∅ 0 1 ∧ activations.LedgerCommutes {0} 1 2 := by
  constructor <;> decide

theorem generated_first_support :
    Communication.boundaryFact (Physical.space activationTables) activations ∅ 0 (.site (.inr 0)) =
      ok (some (.Offer (.InputSite 0#usize) (.Event 0#usize))) ∧
      Communication.boundaryFact (Physical.space activationTables) activations {1} 0 (.site (.inr 0)) = ok none := by
  constructor <;> rfl

theorem neutral_exchange : FirstArrivalExamples.assembly.LedgerCommutes ∅ 2 0 := by
  apply FirstArrivalExamples.assembly.neutral_commutes
  decide

end ExactHistory.ExchangeExamples

/-- info: 'ExactHistory.ExchangeExamples.communications_rigid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ExchangeExamples.communications_rigid

/-- info: 'ExactHistory.ExchangeExamples.selected_consumption_not_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ExchangeExamples.selected_consumption_not_loss

/-- info: 'ExactHistory.ExchangeExamples.competing_pair_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ExchangeExamples.competing_pair_loss

/-- info: 'ExactHistory.ExchangeExamples.first_support_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ExchangeExamples.first_support_guard

/-- info: 'ExactHistory.ExchangeExamples.generated_first_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ExchangeExamples.generated_first_support

/-- info: 'ExactHistory.ExchangeExamples.neutral_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ExchangeExamples.neutral_exchange
