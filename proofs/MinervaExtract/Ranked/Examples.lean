import Ranked.Forest

namespace Ranked.Examples

open Aeneas Aeneas.Std Result
open minerva.metis.ranked
open MinervaOrder.RankedForest

private def numbers : Slice Numeric := ⟨[
  .Constant 18446744073709551615#u64, .Constant 1#u64,
  .SaturatedAdd 0#usize 1#usize 7#u64, .Coordinate 0#usize,
  .Max 2#usize 3#usize, .Min 4#usize 1#usize], by scalar_tac⟩
private def seed : Slice Std.U64 := ⟨[9#u64], by scalar_tac⟩
private def scratch : Slice Std.U64 := ⟨List.replicate 6 42#u64, by scalar_tac⟩

/-- Full-width overflow, capping, state reads, and both lattice operations share one scan. -/
theorem numeric_snapshot : ∃ table,
    execution.evaluate_numeric_forest numbers seed scratch = ok table ∧
    values table = [18446744073709551615, 1, 7, 9, 9, 1] := by
  apply numeric_forest numbers seed scratch (by rfl)
  decide

private def guards : Slice Ranked.Guard := ⟨[
  .Le 0#usize 1#usize, .Eq 1#usize 2#usize, .Not 0#usize,
  .And 1#usize 2#usize, .Or 0#usize 3#usize, .Constant false], by scalar_tac⟩
private def numeric : Slice Std.U64 := ⟨[7#u64, 9#u64, 9#u64], by scalar_tac⟩
private def guardScratch : Slice Bool := ⟨List.replicate 6 true, by scalar_tac⟩

/-- Every Boolean constructor uses the supplied numeric snapshot and freshly written guards. -/
theorem guard_snapshot : ∃ table,
    execution.evaluate_guard_forest guards numeric guardScratch = ok table ∧
    table.val = [true, true, false, false, true, false] := by
  apply guard_forest guards numeric guardScratch (by rfl)
  decide

/-- An empty forest does not need a coordinate or a scratch entry. -/
theorem empty_snapshot : ∃ table,
    execution.evaluate_numeric_forest (Slice.new Numeric) (Slice.new Std.U64)
      (Slice.new Std.U64) = ok table ∧ values table = [] := by
  apply numeric_forest _ _ _ rfl
  rfl

end Ranked.Examples

/-- info: 'Ranked.Examples.numeric_snapshot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.Examples.numeric_snapshot

/-- info: 'Ranked.Examples.guard_snapshot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.Examples.guard_snapshot

/-- info: 'Ranked.Examples.empty_snapshot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.Examples.empty_snapshot
