import ExactHistory.ChannelComponents
import ExactHistory.PhysicalRefinement

/-! Shared activation boundaries retain exact positive, negative, and exhausted-budget results. -/

namespace ExactHistory.ChannelComponentExamples

open Aeneas Aeneas.Std Result exact_history physical MinervaOrder CommunicationHistory

def tables : Tables where
  outputs := ⟨[⟨7#usize, .Event 0#usize⟩, ⟨7#usize, .Event 1#usize⟩,
    ⟨9#usize, .Event 1#usize⟩, ⟨9#usize, .Event 2#usize⟩], by scalar_tac⟩
  inputs := ⟨[⟨7#usize, .Seed⟩, ⟨9#usize, .Seed⟩], by scalar_tac⟩
  events := ⟨List.replicate 4 .Silent, by scalar_tac⟩
  prerequisites := ⟨[], by simp⟩

theorem valid : Physical.Valid tables := by
  simp [Physical.Valid, tables, Physical.BirthValid, Physical.SelectionValid,
    Physical.Distinct, Physical.EdgeValid]
  intro a b
  fin_cases a <;> fin_cases b <;> simp

private abbrev model := Physical.configuration tables valid
private abbrev space := Physical.space tables

local instance : NeZero space.outputs.val := ⟨by decide⟩
local instance : NeZero space.inputs.val := ⟨by decide⟩
local instance : NeZero space.events.val := ⟨by decide⟩

private def reference : CompleteRun model := ⟨[0, 1, 2, 3], by decide, by decide⟩
private def other (changed : Bool) : CompleteRun model where
  word := if changed then [0, 2, 1, 3] else [0, 1, 3, 2]
  support := by cases changed <;> decide
  legal := by cases changed <;> decide

private def facts (changed : Bool) : Slice exact_history.Fact :=
  ⟨[.Offer (.Pair 0#usize 0#usize) (.Event 0#usize),
    .Offer (.Pair 1#usize 0#usize) (.Event 1#usize),
    .Offer (.Pair 2#usize 1#usize) (.Event 1#usize),
    .Offer (.Pair 3#usize 1#usize) (.Event 2#usize),
    .Offer (.OutputSite 0#usize) (.Event 0#usize),
    .Offer (.OutputSite 1#usize) (.Event 1#usize),
    .Offer (.OutputSite 2#usize) (.Event 1#usize),
    .Offer (.OutputSite 3#usize) (.Event 2#usize),
    .Offer (.InputSite 0#usize) (.Event 0#usize),
    .Offer (.InputSite 1#usize) (.Event (if changed then 2#usize else 1#usize))], by scalar_tac⟩

private theorem represented (changed : Bool) :
    Communication.Represents space model ⟨facts false⟩ reference.ledger ∧
    Communication.Represents space model ⟨facts changed⟩ (other changed).ledger := by
  unfold Communication.Represents
  cases changed <;> decide

private theorem keys (changed : Bool) : CompleteRun.SameChannelOrientations reference (other changed) := by
  have observed : ∀ o i, model.outputSubject o = model.inputSubject i →
      ∃ stamp, CommunicationHistory.Fact.offer (.pair o i) stamp ∈ reference.ledger := by decide
  intro subject o i missing
  obtain ⟨stamp, offered⟩ := observed o.val i.val (o.property.trans i.property.symm)
  exact False.elim (missing stamp ((reference.channel_ledger_fact subject (.offer (.pair o i) stamp)).mpr offered))

theorem coupled_membership (changed : Bool) :
    HistoryFibers.Respects reference.channelComponentEdge (other changed).word ↔ changed = false := by
  rw [← reference.channel_component_iff_respects, reference.channel_component_iff_ledger_and_orientations]
  have equal : reference.ledger = (other changed).ledger ↔ changed = false := by cases changed <;> decide
  rw [equal]
  exact ⟨And.left, fun unchanged => ⟨unchanged, keys changed⟩⟩

theorem generated_keyed_budget (changed : Bool) (budget : Std.Usize) :
    ∃ r, Checked.equal_facts ⟨facts false⟩ ⟨facts changed⟩ budget = ok r ∧
      erase (fun p => (p.1, p.2.val)) r =
        if 220 ≤ budget.val then .ok (!changed, budget.val - 220) else .error .WorkBudget := by
  obtain ⟨r, answer, returned, criterion, result⟩ := Communication.channel_keyed_comparison space model
    reference (other changed) _ _ (represented changed).1 (represented changed).2 budget (keys changed)
  have same : answer = !changed := by
    rw [coupled_membership] at criterion
    cases answer <;> cases changed <;> simp_all
  have cost : comparisonWork (facts false).val (facts changed).val = 220 := by cases changed <;> decide
  exact ⟨r, returned, by simpa only [same, cost] using result⟩

end ExactHistory.ChannelComponentExamples

/-- info: 'ExactHistory.ChannelComponentExamples.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ChannelComponentExamples.valid
/-- info: 'ExactHistory.ChannelComponentExamples.coupled_membership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ChannelComponentExamples.coupled_membership
/-- info: 'ExactHistory.ChannelComponentExamples.generated_keyed_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ChannelComponentExamples.generated_keyed_budget
