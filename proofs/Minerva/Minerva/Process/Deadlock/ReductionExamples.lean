import Minerva.Process.Deadlock.Reduction
import Minerva.Process.Deadlock.Bound
import Minerva.Process.Deadlock.LockExamples

/-!
# Reduction exhibits

Pins for `Deadlock.Reduction`, all with k = 2 slots except the last. The triangle has
no independent pair, so its scripts are deadlock free. The path on three vertices has
the independent pair {v₀, v₂}, and an explicit schedule of 24 steps reaches a stuck
state. One isolated vertex has no independent pair: its marker makes the scripts
deadlock free, decided over all 24 reachable states by `Covers`. Without the marker the
two scripts would be the AB/BA pair of `LockExamples.abba`, which deadlocks. Two
isolated vertices have an independent pair, and a schedule of 10 steps reaches a
stuck state. A triangle with one isolated vertex and k = 3 is the instance on which
the edge-guard construction without markers fails; with markers
it is deadlock free.

The triangle verdicts come from `deadlockFree_iff_no_independentSet` and a decided
graph check. Its scripts reach 500 states, too many for a kernel `Covers` check.
These are semantic witnesses, not claims about a Rust source program.
-/

namespace Minerva.Process.Deadlock.ReductionExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Reduction

/-- The triangle on three vertices. -/
abbrev triangle : Graph := ⟨3, [(0, 1), (1, 2), (0, 2)]⟩

/-- The path v₀ – v₁ – v₂. -/
abbrev path : Graph := ⟨3, [(0, 1), (1, 2)]⟩

/-- One isolated vertex. -/
abbrev single : Graph := ⟨1, []⟩

/-- Two isolated vertices. -/
abbrev pair : Graph := ⟨2, []⟩

/-- A triangle and one isolated vertex. -/
abbrev triangleIsolated : Graph := ⟨4, [(0, 1), (1, 2), (0, 2)]⟩

/-- The triangle has no independent pair, so its scripts are deadlock free. -/
theorem triangle_deadlockFree :
    ¬triangle.HasIndependentSet 2 ∧ DeadlockFree system Final (root (scripts triangle 2)) := by
  have h : ¬triangle.HasIndependentSet 2 := by decide
  exact ⟨h, (deadlockFree_iff_no_independentSet le_rfl).mpr h⟩

/-- The path has the independent pair {v₀, v₂}. Thread `1` runs its blocks for v₀ and
v₁, then each thread takes the guards of its vertex and its own ring lock. The state is
stuck with a wait-for cycle of length two. -/
theorem path_stuck :
    path.HasIndependentSet 2 ∧
      ∃ s, system.Path ((List.replicate 18 1) ++ [0, 0, 0, 1, 1, 1]) (root (scripts path 2)) s ∧
        Stuck system Final s ∧ WaitsFor s 0 1 ∧ WaitsFor s 1 0 := by
  refine ⟨by decide, _, run_path (w := (List.replicate 18 1) ++ [0, 0, 0, 1, 1, 1]) rfl,
    ⟨?_, ?_⟩, ⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-- One schedule for each reachable state of the scripts of `single`. -/
abbrev singleSchedules : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [1, 1], [0, 0, 0], [1, 1, 1], [0, 0, 0, 0], [1, 1, 1, 1],
    [0, 0, 0, 0, 0], [1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 1], [1, 1, 1, 1, 1, 1, 0], [0, 0, 0, 0, 0, 0, 1, 1],
    [1, 1, 1, 1, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 1], [1, 1, 1, 1, 1, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1]]

/-- One isolated vertex: the marker serializes the two blocks. All 24 reachable states
are covered and none is stuck. -/
theorem single_deadlockFree :
    ¬single.HasIndependentSet 2 ∧ DeadlockFree system Final (root (scripts single 2)) ∧
      {s : State (Lock single.n single.edges.length 2) (Fin 2) |
        system.Reach (root (scripts single 2)) s}.ncard = 24 := by
  have hW : Covers (scripts single 2) singleSchedules := by decide
  refine ⟨by decide, deadlockFree_of_covers hW (by decide), ?_⟩
  rw [reachable_ncard_eq hW]
  decide

/-- Two isolated vertices: thread `1` runs its block for v₀, then each thread takes the
marker of its vertex and its own ring lock. -/
theorem pair_stuck :
    pair.HasIndependentSet 2 ∧
      ∃ s, system.Path ((List.replicate 6 1) ++ [0, 0, 1, 1]) (root (scripts pair 2)) s ∧
        Stuck system Final s ∧ WaitsFor s 0 1 ∧ WaitsFor s 1 0 := by
  refine ⟨by decide, _, run_path (w := (List.replicate 6 1) ++ [0, 0, 1, 1]) rfl,
    ⟨?_, ?_⟩, ⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-- A triangle and one isolated vertex with k = 3: no independent triple, so the scripts
with markers are deadlock free. Commentary, not pinned here: without markers all three
slots could choose the isolated vertex. -/
theorem triangleIsolated_deadlockFree :
    ¬triangleIsolated.HasIndependentSet 3 ∧
      DeadlockFree system Final (root (scripts triangleIsolated 3)) := by
  have h : ¬triangleIsolated.HasIndependentSet 3 := by decide
  exact ⟨h, (deadlockFree_iff_no_independentSet (by omega)).mpr h⟩

end Minerva.Process.Deadlock.ReductionExamples

/-- info: 'Minerva.Process.Deadlock.ReductionExamples.triangle_deadlockFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReductionExamples.triangle_deadlockFree

/-- info: 'Minerva.Process.Deadlock.ReductionExamples.path_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReductionExamples.path_stuck

/-- info: 'Minerva.Process.Deadlock.ReductionExamples.single_deadlockFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReductionExamples.single_deadlockFree

/-- info: 'Minerva.Process.Deadlock.ReductionExamples.pair_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReductionExamples.pair_stuck

/-- info: 'Minerva.Process.Deadlock.ReductionExamples.triangleIsolated_deadlockFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReductionExamples.triangleIsolated_deadlockFree
