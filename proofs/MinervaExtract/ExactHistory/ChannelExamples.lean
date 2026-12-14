import ExactHistory.Channels
import ExactHistory.CausalityExamples

/-! Channel-local observations retain original addresses in a validated physical table. -/

namespace ExactHistory.ChannelExamples

open Aeneas Aeneas.Std Result exact_history physical MinervaOrder CommunicationHistory

def tables : Tables where
  outputs := ⟨[⟨0#usize, .Seed⟩, ⟨9#usize, .Event 0#usize⟩], by scalar_tac⟩
  inputs := ⟨[⟨0#usize, .Seed⟩, ⟨9#usize, .Event 0#usize⟩], by scalar_tac⟩
  events := ⟨[.Pair 0#usize 0#usize, .Pair 1#usize 1#usize, .Silent], by scalar_tac⟩
  prerequisites := ⟨[⟨0#usize, 2#usize⟩], by scalar_tac⟩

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

private def secondSubject : Std.Usize := 9#usize

private def localPair : Opportunity (model.onChannel secondSubject) := .pair ⟨1, rfl⟩ ⟨1, rfl⟩
private def run : CompleteRun model := ⟨[0, 1, 2], by decide, by decide⟩

theorem cross_channel_generated_offer :
    (model.onChannel secondSubject).selected 0 = none ∧
    exact_history.Fact.between
      (Communication.encodeOpportunity space model (model.channelOpportunity secondSubject localPair)) 0#usize
      (decide (localPair ∈ (model.onChannel secondSubject).available ∅))
      (decide (localPair ∈ (model.onChannel secondSubject).available {0}))
      (decide (localPair ∈ (model.onChannel secondSubject).consumed 0)) =
        ok (some (.Offer (.Pair 1#usize 1#usize) (.Event 0#usize))) := by
  constructor
  · rfl
  · have boundary := Communication.channel_between space model secondSubject ∅ 0 localPair
    have offered : .offer localPair (some 0) ∈ (model.onChannel secondSubject).delta ∅ 0 := by decide
    rw [if_pos offered] at boundary
    exact boundary

theorem original_fact_address :
    Communication.encodeFact space model (model.channelFact secondSubject (.offer localPair (some 0))) =
      .Offer (.Pair 1#usize 1#usize) (.Event 0#usize) ∧
    .offer localPair (some 0) ∈ (run.onChannel secondSubject).ledger := by
  constructor <;> decide

theorem projected_prefix :
    ((model.onChannel secondSubject).replay [0] (model.onChannel secondSubject).initial).isSome ∧
    (model.onChannel 42#usize).predecessors 2 = {0} := by
  exact ⟨model.channel_replay_isSome secondSubject [0] (by decide), by decide⟩

namespace Competing

private abbrev model := Physical.Examples.model
private abbrev space := Physical.space Physical.Examples.tables
private def subject : Std.Usize := 0#usize

local instance : NeZero space.outputs.val := ⟨by decide⟩
local instance : NeZero space.inputs.val := ⟨by decide⟩
local instance : NeZero space.events.val := ⟨by decide⟩

private def pair : Opportunity (model.onChannel subject) := .pair ⟨0, rfl⟩ ⟨1, rfl⟩

theorem local_loss_is_generated :
    .lost pair 0 ∈ (model.onChannel subject).delta ∅ 0 ∧
    exact_history.Fact.between
      (Communication.encodeOpportunity space model (model.channelOpportunity subject pair)) 0#usize
      (decide (pair ∈ (model.onChannel subject).available ∅))
      (decide (pair ∈ (model.onChannel subject).available {0}))
      (decide (pair ∈ (model.onChannel subject).consumed 0)) =
        ok (some (.Lost (.Pair 0#usize 1#usize) 0#usize)) := by
  have lost : .lost pair 0 ∈ (model.onChannel subject).delta ∅ 0 := by decide
  refine ⟨lost, ?_⟩
  have boundary := Communication.channel_between space model subject ∅ 0 pair
  have absent : .offer pair (some 0) ∉ (model.onChannel subject).delta ∅ 0 := by decide
  rw [if_neg absent, if_pos lost] at boundary
  exact boundary

end Competing

end ExactHistory.ChannelExamples

/-- info: 'ExactHistory.ChannelExamples.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ChannelExamples.valid
/-- info: 'ExactHistory.ChannelExamples.cross_channel_generated_offer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ChannelExamples.cross_channel_generated_offer
/-- info: 'ExactHistory.ChannelExamples.original_fact_address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ChannelExamples.original_fact_address
/-- info: 'ExactHistory.ChannelExamples.projected_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ChannelExamples.projected_prefix

/-- info: 'ExactHistory.ChannelExamples.Competing.local_loss_is_generated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.ChannelExamples.Competing.local_loss_is_generated
