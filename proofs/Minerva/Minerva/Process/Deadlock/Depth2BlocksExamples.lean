import Minerva.Process.Deadlock.Depth2Blocks
import Minerva.Process.Deadlock.Depth2Examples

/-!
# General depth-two exhibits

Pins for `Deadlock.Depth2Blocks`. Locks and threads are `Fin` indices.

* `miss`: the smallest miss of the adjacent-acquire graph. Locks `a, b, c` are
  `0, 1, 2`. Thread `0` runs `+c +b -b -c`; thread `1` runs `+b +a -a +c -c -b`. The
  program is `Depth2Blocks` but not `Depth2`. `lockGraph` has no rainbow cycle;
  `heldBefore` has the rainbow cycle `c → b → c`. The schedule `[1, 1, 1, 0]` is stuck.
* `three`: one block with three inner pairs, `+0 (+1 -1) (+2 -2) (+3 -3) -0`, beside
  `+3 +0 -0 -3`. Stuck reachable by the checker, and `lockGraph` has no rainbow cycle:
  a second miss of the adjacent-acquire graph. With `+1 +2 -2 -1` as the second
  thread (`threeFree`), the checker finds no rainbow cycle: deadlock free.
* `triangle`: the rainbow triangle of `Depth2Examples`. `Depth2` gives `Depth2Blocks`,
  the recognizer accepts it, and its held-before graph is the triangle.

Finite verdicts use `decide`: the kernel reduces `scan` and `rainbowCheck`, as in
`Depth2Examples`. These are semantic witnesses, not claims about a Rust source program.
-/

namespace Minerva.Process.Deadlock.Depth2BlocksExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.DepthTwo
open Minerva.Process.Deadlock.DepthTwoBlocks
open Minerva.Process.Deadlock.Depth2Examples

/-- Thread `0`: `+c +b -b -c`; thread `1`: `+b +a -a +c -c -b`. -/
abbrev miss : Fin 2 → List (Op (Fin 3))
  | 0 => [.acquire 2, .acquire 1, .release 1, .release 2]
  | 1 => [.acquire 1, .acquire 0, .release 0, .acquire 2, .release 2, .release 1]

/-- One block with three inner pairs, beside a thread that takes 3 then 0. -/
abbrev three : Fin 2 → List (Op (Fin 4))
  | 0 => gblock (0, [1, 2, 3])
  | 1 => [.acquire 3, .acquire 0, .release 0, .release 3]

/-- The same block, beside a thread that takes 1 then 2. -/
abbrev threeFree : Fin 2 → List (Op (Fin 4))
  | 0 => gblock (0, [1, 2, 3])
  | 1 => [.acquire 1, .acquire 2, .release 2, .release 1]

/-- The smallest miss: stuck reachable, no rainbow cycle in `lockGraph`, a rainbow cycle
in `heldBefore`, and not `Depth2`. -/
theorem miss_pin :
    Depth2Blocks miss ∧ ¬RainbowCycle (lockGraph miss) ∧ RainbowCycle (heldBefore miss) ∧
      system.closure (Stuck system Final) (root miss) ∧
      (∃ s, system.Path [1, 1, 1, 0] (root miss) s ∧ Stuck system Final s ∧
        WaitsFor s 0 1 ∧ WaitsFor s 1 0) ∧ ¬Depth2 miss := by
  have hd : Depth2Blocks miss := (isDepth2Blocks_iff miss).mp (by decide)
  have hc : rainbowCheck (toCGraph' miss) = true := by decide
  have hl : rainbowCheck (toCGraph miss) = false := by decide
  have hn : ¬RainbowCycle (lockGraph miss) := by
    rw [lockGraph_toCGraph, ← rainbowCheck_iff, hl]
    decide
  have hr : RainbowCycle (heldBefore miss) := by
    rw [heldBefore_toCGraph']
    exact (rainbowCheck_iff _).mp hc
  refine ⟨hd, hn, hr, (stuck_iff_check' hd).mpr hc, ?_,
    fun h2 => hn ((stuck_reachable_iff_rainbowCycle h2).mp ((stuck_iff_check' hd).mpr hc))⟩
  refine ⟨_, run_path (w := [1, 1, 1, 0]) rfl, ⟨?_, ?_⟩, ⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-- A block with three inner pairs: stuck reachable beside `+3 +0 -0 -3`, with no rainbow
cycle in `lockGraph`; deadlock free beside `+1 +2 -2 -1`. -/
theorem three_pin :
    Depth2Blocks three ∧ system.closure (Stuck system Final) (root three) ∧
      ¬RainbowCycle (lockGraph three) ∧
      Depth2Blocks threeFree ∧ DeadlockFree system Final (root threeFree) := by
  have hd : Depth2Blocks three := (isDepth2Blocks_iff three).mp (by decide)
  have hd' : Depth2Blocks threeFree := (isDepth2Blocks_iff threeFree).mp (by decide)
  have hc : rainbowCheck (toCGraph' three) = true := by decide
  have hc' : rainbowCheck (toCGraph' threeFree) = false := by decide
  have hl : rainbowCheck (toCGraph three) = false := by decide
  have hn : ¬RainbowCycle (lockGraph three) := by
    rw [lockGraph_toCGraph, ← rainbowCheck_iff, hl]
    decide
  refine ⟨hd, (stuck_iff_check' hd).mpr hc, hn, hd', ?_⟩
  rw [deadlockFree_iff_not_closure_stuck, stuck_iff_check' hd', hc']
  decide

/-- `Depth2` gives `Depth2Blocks` on the rainbow triangle; its held-before graph is the
triangle. -/
theorem triangle_pin :
    Depth2Blocks (ofGraph triangle) ∧ isDepth2Blocks (ofGraph triangle) = true ∧
      heldBefore (ofGraph triangle) = triangle.Adj := by
  have h2 : Depth2 (ofGraph triangle) := depth2_ofGraph (by decide)
  have hd := depth2Blocks_of_depth2 h2
  exact ⟨hd, (isDepth2Blocks_iff _).mpr hd,
    (heldBefore_eq_lockGraph h2).trans (lockGraph_ofGraph triangle)⟩

end Minerva.Process.Deadlock.Depth2BlocksExamples

/-- info: 'Minerva.Process.Deadlock.Depth2BlocksExamples.miss_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Depth2BlocksExamples.miss_pin

/-- info: 'Minerva.Process.Deadlock.Depth2BlocksExamples.three_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Depth2BlocksExamples.three_pin

/-- info: 'Minerva.Process.Deadlock.Depth2BlocksExamples.triangle_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Depth2BlocksExamples.triangle_pin
