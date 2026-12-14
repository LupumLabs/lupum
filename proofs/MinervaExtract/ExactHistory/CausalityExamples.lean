import ExactHistory.Causality
import ExactHistory.ContextualExamples

namespace ExactHistory.Physical.Examples

open Aeneas Aeneas.Std Result exact_history physical MinervaOrder
open CommunicationHistory

def tables : Tables where
  outputs := ⟨[⟨0#usize, .Seed⟩, ⟨0#usize, .Seed⟩], by scalar_tac⟩
  inputs := ⟨[⟨0#usize, .Seed⟩, ⟨0#usize, .Seed⟩], by scalar_tac⟩
  events := ⟨[.Pair 0#usize 0#usize, .Pair 1#usize 1#usize], by scalar_tac⟩
  prerequisites := ⟨[], by simp⟩

theorem valid : Valid tables := by
  simp [Valid, tables, BirthValid, SelectionValid, Distinct, EdgeValid]

abbrev model := configuration tables valid

local instance : NeZero (space tables).events.val := ⟨by decide⟩

def cube := frontier tables valid ∅

theorem accepted :
    ∃ raw remaining, Tables.check tables 7#usize = ok (.Ok (raw, remaining)) :=
  (check_accepts_iff tables 7#usize).mpr ⟨valid, by decide⟩

theorem four_opportunities_two_steps :
    (Finset.univ.filter fun p : Fin 2 × Fin 2 => model.pairAvailable ∅ p.1 p.2).card = 4 ∧
      cube.events.card = 2 := by decide

theorem four_physical_cuts : Fintype.card cube.Cut = 4 := by decide

def competing : Tables :=
  { tables with events := ⟨[.Pair 0#usize 0#usize, .Pair 0#usize 1#usize], by scalar_tac⟩ }

theorem competing_selections_refused : ¬Valid competing := by
  intro checked
  have distinct := checked.2.2.2.1 (0 : Fin 2) (1 : Fin 2) (by decide)
  exact distinct.1 rfl

theorem physical_diamond :
    model.Enabled {0} 1 ∧ model.Enabled {1} 0 ∧
      (insert (1 : Fin 2) {0} : Finset (Fin 2)) = insert (0 : Fin 2) {1} :=
  model.enabled_diamond (done := ∅) (b := 0) (c := 1) (by decide) (by decide) (by decide)

def facts (first : Std.Usize) : Slice exact_history.Fact :=
  ⟨[.Offer (.Pair 0#usize 0#usize) .Seed,
    .Offer (.Pair 0#usize 1#usize) .Seed,
    .Offer (.Pair 1#usize 0#usize) .Seed,
    .Offer (.Pair 1#usize 1#usize) .Seed,
    .Offer (.OutputSite 0#usize) .Seed, .Offer (.OutputSite 1#usize) .Seed,
    .Offer (.InputSite 0#usize) .Seed, .Offer (.InputSite 1#usize) .Seed,
    .Lost (.Pair 0#usize 1#usize) first, .Lost (.Pair 1#usize 0#usize) first], by scalar_tac⟩

def ledger (first : Fin (space tables).events.val) : Ledger model :=
  model.update {first} (model.update ∅ model.initialLedger first) (if first.val = 0 then 1 else 0)

theorem both_orders :
    model.replay [0, 1] model.initial = some (Finset.univ, ledger 0) ∧
      model.replay [1, 0] model.initial = some (Finset.univ, ledger 1) := by decide

theorem records_exact (first : Fin (space tables).events.val) :
    Communication.Represents (space tables) model
      ⟨facts (Communication.index (n := (space tables).events) first)⟩ (ledger first) := by
  unfold Communication.Represents
  fin_cases first <;> decide

theorem distinct_ledgers : ledger 0 ≠ ledger 1 := by decide

theorem generated_distinction :
    exact_history.Checked.equal_facts ⟨facts 0#usize⟩ ⟨facts 1#usize⟩ 220#usize =
      ok (.Ok (false, 0#usize)) := by
  obtain ⟨r, hr, hp⟩ := Communication.record_equality (space tables) model
    ⟨⟨facts 0#usize⟩, ledger 0, records_exact 0⟩
    ⟨⟨facts 1#usize⟩, ledger 1, records_exact 1⟩ 220#usize
  have cost : comparisonWork (facts 0#usize).val (facts 1#usize).val = 220 := by decide
  have budget : (220#usize).val = 220 := rfl
  simp only [cost, budget, le_refl, ite_true,
    Nat.sub_self] at hp
  cases r with
  | Err error => cases hp
  | Ok pair =>
      have same : pair.1 = false ∧ pair.2.val = 0 := by
        simpa only [erase, Except.ok.injEq, Prod.mk.injEq, distinct_ledgers, decide_false] using hp
      have rest : pair.2 = 0#usize := UScalar.eq_of_val_eq same.2
      have pairEq : pair = (false, 0#usize) := Prod.ext same.1 rest
      simpa only [pairEq] using hr

namespace Activations

abbrev model := configuration Contextual.Examples.tables Contextual.Examples.tables_valid
def cube := frontier Contextual.Examples.tables Contextual.Examples.tables_valid ∅

theorem full_batch : cube.events = Finset.univ := by decide

theorem eight_physical_cuts : Fintype.card cube.Cut = 8 := by decide

theorem every_order (word : List (Fin (space Contextual.Examples.tables).events.val)) (unique : word.Nodup) (support : word.toFinset = Finset.univ) :
    ∃ result, model.replay word model.initial = some (Finset.univ, result) := by
  simpa [Batch.state, Batch.finish, full_batch, CommunicationHistory.Configuration.initial] using
    cube.complete_replay word unique (support.trans full_batch.symm) model.initialLedger

theorem diagnostic_merging_and_separation :
    exact_history.Checked.equal_facts Contextual.Examples.left.raw Contextual.Examples.sameHead.raw
        112#usize = ok (.Ok (true, 0#usize)) ∧
      exact_history.Checked.equal_facts Contextual.Examples.left.raw Contextual.Examples.differentHead.raw
        112#usize = ok (.Ok (false, 0#usize)) :=
  ⟨Contextual.Examples.generated_same_head, Contextual.Examples.generated_different_head⟩

end Activations
end ExactHistory.Physical.Examples

/-- info: 'ExactHistory.Physical.Examples.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.valid

/-- info: 'ExactHistory.Physical.Examples.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.accepted

/-- info: 'ExactHistory.Physical.Examples.four_opportunities_two_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.four_opportunities_two_steps

/-- info: 'ExactHistory.Physical.Examples.four_physical_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.four_physical_cuts

/-- info: 'ExactHistory.Physical.Examples.competing_selections_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.competing_selections_refused

/-- info: 'ExactHistory.Physical.Examples.physical_diamond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.physical_diamond

/-- info: 'ExactHistory.Physical.Examples.both_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.both_orders

/-- info: 'ExactHistory.Physical.Examples.records_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.records_exact

/-- info: 'ExactHistory.Physical.Examples.distinct_ledgers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.distinct_ledgers

/-- info: 'ExactHistory.Physical.Examples.generated_distinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.generated_distinction

/-- info: 'ExactHistory.Physical.Examples.Activations.full_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.Activations.full_batch

/-- info: 'ExactHistory.Physical.Examples.Activations.eight_physical_cuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.Activations.eight_physical_cuts

/-- info: 'ExactHistory.Physical.Examples.Activations.every_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.Activations.every_order

/-- info: 'ExactHistory.Physical.Examples.Activations.diagnostic_merging_and_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.Activations.diagnostic_merging_and_separation
