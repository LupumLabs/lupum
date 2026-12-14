import Minerva.Process.Deadlock.Depth2
import Minerva.Process.Deadlock.LockExamples

/-!
# Depth-two exhibits

Pins for `Deadlock.Depth2`. Locks and threads are `Fin` indices.

* `triangle`: three threads, three locks, the edges 0 → 1, 1 → 2, 2 → 0 with three
  colours. The checker finds the rainbow cycle, and the schedule `[0, 1, 2]` reaches
  a stuck state with a wait-for cycle through all three threads.
* `twoColour`: the same triangle, with the edges 0 → 1 and 1 → 2 both of colour `0`.
  Thread `0` owns two consecutive blocks. The checker finds no rainbow cycle, so
  `ofGraph twoColour` is deadlock free.
* `depth3`: thread `0` nests three locks, thread `1` takes 2 then 0. Its lock graph is
  the graph of `twoColour`, with no rainbow cycle, but the schedule `[0, 0, 1]` is
  stuck: thread `0` waits while it holds two locks. The equivalence fails at depth
  three, so the program is not `Depth2`.

Remark, prose only: the checker table has |V| · 2ⁿ states; a bound by the treewidth of
the lock graph is not treated. These are semantic witnesses, not claims about a Rust
source program.
-/

namespace Minerva.Process.Deadlock.Depth2Examples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.DepthTwo

/-- A rainbow triangle: one colour per edge. -/
abbrev triangle : CGraph (Fin 3) 3 := ⟨[(0, 1, 0), (1, 2, 1), (2, 0, 2)]⟩

/-- The triangle with two edges of colour `0`. -/
abbrev twoColour : CGraph (Fin 3) 2 := ⟨[(0, 1, 0), (1, 2, 0), (2, 0, 1)]⟩

/-- Thread `0` nests 0, 1, 2; thread `1` nests 2, 0. -/
abbrev depth3 : Fin 2 → List (Op (Fin 3))
  | 0 => [.acquire 0, .acquire 1, .acquire 2, .release 2, .release 1, .release 0]
  | 1 => [.acquire 2, .acquire 0, .release 0, .release 2]

/-- The rainbow triangle is stuck reachable, by the theorem and by a schedule. -/
theorem triangle_stuck :
    RainbowCycle triangle.Adj ∧ system.closure (Stuck system Final) (root (ofGraph triangle)) ∧
      ∃ s, system.Path [0, 1, 2] (root (ofGraph triangle)) s ∧ Stuck system Final s ∧
        WaitsFor s 0 1 ∧ WaitsFor s 1 2 ∧ WaitsFor s 2 0 := by
  have hc : rainbowCheck triangle = true := by decide
  refine ⟨(rainbowCheck_iff _).mp hc, (stuck_reachable_iff_rainbowCheck (by decide)).mpr hc, ?_⟩
  refine ⟨_, run_path (w := [0, 1, 2]) rfl, ⟨?_, ?_⟩, ⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩,
    ⟨_, _, rfl, rfl⟩⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-- Two edges of one colour: no rainbow cycle, and `ofGraph twoColour` is deadlock
free. -/
theorem twoColour_deadlockFree :
    ¬RainbowCycle twoColour.Adj ∧ DeadlockFree system Final (root (ofGraph twoColour)) := by
  have hc : rainbowCheck twoColour = false := by decide
  have hn : ¬RainbowCycle twoColour.Adj := by
    rw [← rainbowCheck_iff, hc]
    decide
  refine ⟨hn, ?_⟩
  rw [deadlockFree_iff_no_rainbowCycle (depth2_ofGraph (by decide)), lockGraph_ofGraph]
  exact hn

/-- The depth-three boundary: the lock graph has no rainbow cycle, yet a stuck state is
reachable in which thread `0` holds two locks. So `depth3` is not `Depth2`. -/
theorem depth3_boundary :
    lockGraph depth3 = twoColour.Adj ∧ ¬RainbowCycle (lockGraph depth3) ∧
      (∃ s, system.Path [0, 0, 1] (root depth3) s ∧ Stuck system Final s ∧
        s.holder 0 = some 0 ∧ s.holder 1 = some 0 ∧ WaitsFor s 0 1 ∧ WaitsFor s 1 0) ∧
      ¬Depth2 depth3 := by
  have hg : lockGraph depth3 = twoColour.Adj := by
    funext a b t
    apply propext
    revert a b t
    unfold lockGraph CGraph.Adj
    decide
  have hn : ¬RainbowCycle (lockGraph depth3) := hg ▸ (twoColour_deadlockFree).1
  have hs : ∃ s, system.Path [0, 0, 1] (root depth3) s ∧ Stuck system Final s ∧
      s.holder 0 = some 0 ∧ s.holder 1 = some 0 ∧ WaitsFor s 0 1 ∧ WaitsFor s 1 0 := by
    refine ⟨_, run_path (w := [0, 0, 1]) rfl, ⟨?_, ?_⟩, rfl, rfl, ⟨_, _, rfl, rfl⟩,
      ⟨_, _, rfl, rfl⟩⟩
    · rw [terminal_iff]
      decide
    · unfold Final
      decide
  refine ⟨hg, hn, hs, fun hd => hn ((stuck_reachable_iff_rainbowCycle hd).mp ?_)⟩
  obtain ⟨s, hp, hst, -⟩ := hs
  exact ⟨s, hp.reach, hst⟩

end Minerva.Process.Deadlock.Depth2Examples

/-- info: 'Minerva.Process.Deadlock.Depth2Examples.triangle_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Depth2Examples.triangle_stuck

/-- info: 'Minerva.Process.Deadlock.Depth2Examples.twoColour_deadlockFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Depth2Examples.twoColour_deadlockFree

/-- info: 'Minerva.Process.Deadlock.Depth2Examples.depth3_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Depth2Examples.depth3_boundary
