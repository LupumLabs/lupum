import Ranked.Completion

namespace Ranked.CompletionExamples

open Aeneas Aeneas.Std Result
open minerva.metis.ranked

private def singleton (height root value stale : Std.U64) : execution.RankedExecution where
  program := ⟨{
    numeric := ⟨[.Constant root], by scalar_tac⟩
    guards := ⟨[.Constant true], by scalar_tac⟩
    rows := ⟨[⟨height, 0#u64, 0#usize, 0#usize, 0#usize, 0#usize⟩], by scalar_tac⟩
    blockers := Slice.new Std.Usize }⟩
  values := ⟨[value], by scalar_tac⟩
  numeric := ⟨[18446744073709551615#u64], by scalar_tac⟩
  guards := ⟨[false], by scalar_tac⟩
  demand := ⟨[stale], by scalar_tac⟩

/-- Arbitrary stale scratch cannot alter the clamped comparison or the retained fields. -/
theorem singleton_completion (height root value stale : Std.U64) :
    ∃ result next,
      execution.RankedExecution.completion (singleton height root value stale) = ok (result, next) ∧
      next.program = (singleton height root value stale).program ∧
      next.values.val = [value] ∧ next.guards.val = [false] ∧
      next.numeric.val.map (·.val) = [root.val] ∧
      next.demand.val.map (·.val) = [min height.val root.val] ∧
      (result = execution.RankedCompletion.Complete ↔ min height.val root.val ≤ value.val) := by
  obtain ⟨result, next, hr, hp, hs, hg, hn, hd, hiff⟩ :=
    completion (singleton height root value stale) [root.val] rfl rfl rfl rfl
      (by simp [singleton])
  exact ⟨result, next, hr, hp, congrArg (·.val) hs, congrArg (·.val) hg,
    hn, by simpa [singleton, demandValue] using hd,
    by simpa [singleton, demandValue] using hiff⟩

/-- A stale zero cannot discharge a newly observed deficit. -/
theorem stale_zero_unconfirmed : ∃ next,
    execution.RankedExecution.completion (singleton 1#u64 1#u64 0#u64 0#u64) =
      ok (execution.RankedCompletion.Unconfirmed, next) ∧ next.values.val = [0#u64] := by
  obtain ⟨result, next, hr, _, hs, _, _, _, hiff⟩ :=
    singleton_completion 1#u64 1#u64 0#u64 0#u64
  cases result with
  | Unconfirmed => exact ⟨next, hr, hs⟩
  | Complete => simp at hiff

/-- A maximum-width root is capped before the completion comparison. -/
theorem capped_complete : ∃ next,
    execution.RankedExecution.completion
      (singleton 1#u64 18446744073709551615#u64 1#u64 18446744073709551615#u64) =
      ok (execution.RankedCompletion.Complete, next) ∧ next.values.val = [1#u64] := by
  obtain ⟨result, next, hr, _, hs, _, _, _, hiff⟩ :=
    singleton_completion 1#u64 18446744073709551615#u64 1#u64 18446744073709551615#u64
  have he : result = execution.RankedCompletion.Complete := hiff.mpr (by decide)
  exact ⟨next, he ▸ hr, hs⟩

/-- Completion requires no equality with demand when the seed is already above it. -/
theorem above_demand_complete : ∃ next,
    execution.RankedExecution.completion (singleton 2#u64 1#u64 2#u64 2#u64) =
      ok (execution.RankedCompletion.Complete, next) ∧ next.values.val = [2#u64] := by
  obtain ⟨result, next, hr, _, hs, _, _, _, hiff⟩ :=
    singleton_completion 2#u64 1#u64 2#u64 2#u64
  have he : result = execution.RankedCompletion.Complete := hiff.mpr (by decide)
  exact ⟨next, he ▸ hr, hs⟩

/-- A met prefix cannot conceal a deficit at the final coordinate. -/
theorem last_deficit_unconfirmed :
    execution.RankedExecution.completion_loop
      ⟨[1#u64, 0#u64], by scalar_tac⟩ ⟨[1#u64, 1#u64], by scalar_tac⟩ 0#usize =
      ok execution.RankedCompletion.Unconfirmed := by
  obtain ⟨result, hr, hiff⟩ := completion_loop
    ⟨[1#u64, 0#u64], by scalar_tac⟩ ⟨[1#u64, 1#u64], by scalar_tac⟩ rfl
  cases result with
  | Unconfirmed => exact hr
  | Complete => simp at hiff

private def empty : execution.RankedExecution where
  program := ⟨⟨Slice.new RankedNumeric, Slice.new RankedGuard,
    Slice.new RankedRow, Slice.new Std.Usize⟩⟩
  values := ⟨[], by scalar_tac⟩
  numeric := ⟨[], by scalar_tac⟩
  guards := ⟨[], by scalar_tac⟩
  demand := ⟨[], by scalar_tac⟩

/-- The empty domain completes without indexing any table. -/
theorem empty_complete : ∃ next,
    execution.RankedExecution.completion empty = ok (execution.RankedCompletion.Complete, next) ∧
      next.program = empty.program ∧ next.values = empty.values ∧ next.guards = empty.guards ∧
      next.numeric.val = [] ∧ next.demand.val = [] := by
  obtain ⟨result, next, hr, hp, hs, hg, hn, hd, hiff⟩ :=
    completion empty [] rfl rfl rfl rfl (by simp [empty, Slice.new])
  have he : result = execution.RankedCompletion.Complete := hiff.mpr .nil
  exact ⟨next, he ▸ hr, hp, hs, hg, List.map_eq_nil_iff.mp hn,
    List.map_eq_nil_iff.mp hd⟩

end Ranked.CompletionExamples

/-- info: 'Ranked.CompletionExamples.last_deficit_unconfirmed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.CompletionExamples.last_deficit_unconfirmed

/-- info: 'Ranked.CompletionExamples.singleton_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.CompletionExamples.singleton_completion

/-- info: 'Ranked.CompletionExamples.stale_zero_unconfirmed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.CompletionExamples.stale_zero_unconfirmed

/-- info: 'Ranked.CompletionExamples.capped_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.CompletionExamples.capped_complete

/-- info: 'Ranked.CompletionExamples.above_demand_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.CompletionExamples.above_demand_complete

/-- info: 'Ranked.CompletionExamples.empty_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.CompletionExamples.empty_complete
