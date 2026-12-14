import ExactHistory.ExchangeClassification
import ExactHistory.ExchangeExamples

/-! Both support guards and the mixed-birth barriers retain exact boundary identities. -/

namespace ExactHistory.ExchangeClassificationExamples

open Aeneas Aeneas.Std Result exact_history physical MinervaOrder CommunicationHistory

private abbrev outputTables := Contextual.Examples.tables
private abbrev outputs := Physical.configuration outputTables Contextual.Examples.tables_valid

local instance : NeZero (Physical.space outputTables).events.val := ⟨by decide⟩

private def inputTables : Tables :=
  { outputTables with outputs := outputTables.inputs, inputs := outputTables.outputs }

private theorem inputTables_valid : Physical.Valid inputTables := by
  simp [Physical.Valid, inputTables, outputTables, Contextual.Examples.tables,
    Physical.BirthValid, Physical.SelectionValid, Physical.Distinct, Physical.EdgeValid]
  intro a b
  fin_cases a <;> fin_cases b <;> simp

private abbrev inputs := Physical.configuration inputTables inputTables_valid

local instance : NeZero (Physical.space inputTables).events.val := ⟨by decide⟩
local instance : NeZero (Physical.space inputTables).outputs.val := ⟨by decide⟩

theorem output_support_guard :
    ¬outputs.LedgerCommutes ∅ 0 1 ∧ outputs.LedgerCommutes {0} 1 2 := by
  constructor
  · rw [outputs.output_activations_commute_iff (word := []) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [outputs.output_activations_commute_iff (word := [0])
      (ledger := outputs.update ∅ outputs.initialLedger 0) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide

theorem input_support_guard :
    ¬inputs.LedgerCommutes ∅ 0 1 ∧ inputs.LedgerCommutes {0} 1 2 := by
  constructor
  · rw [inputs.input_activations_commute_iff (word := []) rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [inputs.input_activations_commute_iff (word := [0])
      (ledger := inputs.update ∅ inputs.initialLedger 0) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    decide

theorem generated_input_support :
    Communication.boundaryFact (Physical.space inputTables) inputs ∅ 0 (.site (.inl 0)) =
      ok (some (.Offer (.OutputSite 0#usize) (.Event 0#usize))) ∧
      Communication.boundaryFact (Physical.space inputTables) inputs {1} 0 (.site (.inl 0)) = ok none := by
  constructor <;> rfl

open FiberExamples FiberExamples.Boundary

theorem mixed_activation_barrier : ¬blocks.LedgerCommutes ∅ a b :=
  blocks.opposite_births_do_not_commute (word := []) rfl
    (by decide) (by decide) (by decide) rfl rfl (o := false) (i := true) rfl rfl rfl

theorem birth_consumption_barrier : ¬blocks.LedgerCommutes {a} b x :=
  blocks.silent_birth_consumption_do_not_commute (word := [a])
    (ledger := blocks.update ∅ blocks.initialLedger a) (by decide)
    (by decide) (by decide) (by decide) rfl
    (newborn := .inl true) (consumed := .inr false) rfl rfl (by decide)

end ExactHistory.ExchangeClassificationExamples

/-- info: 'ExactHistory.ExchangeClassificationExamples.output_support_guard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ExchangeClassificationExamples.output_support_guard

/-- info: 'ExactHistory.ExchangeClassificationExamples.input_support_guard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ExchangeClassificationExamples.input_support_guard

/-- info: 'ExactHistory.ExchangeClassificationExamples.generated_input_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ExchangeClassificationExamples.generated_input_support

/-- info: 'ExactHistory.ExchangeClassificationExamples.mixed_activation_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ExchangeClassificationExamples.mixed_activation_barrier

/-- info: 'ExactHistory.ExchangeClassificationExamples.birth_consumption_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ExchangeClassificationExamples.birth_consumption_barrier
