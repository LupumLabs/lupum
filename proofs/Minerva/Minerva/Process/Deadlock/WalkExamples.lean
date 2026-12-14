import Minerva.Process.Deadlock.Walk
import Minerva.Process.Deadlock.GridExamples

/-!
# Walk exhibits

Pins for `Deadlock.Walk`. Threads are `Fin 2`, thread `0` moves east and thread `1` north, and
the walk is east-first (`Walk.eastFirst`). Locks are `Fin` indices with `0` for `A`, `1` for `B`
and `2` for `C`; a vector is written `![p, q]`.

* `pin_root_basin`, `pin_exit`, `pin_stuck`: for the 17-state pair of `GridExamples`, the walk
  from the origin runs thread `0` to its end and then thread `1`, so the origin is in the basin.
  The move north from the origin leaves the basin: from (0, 1) the walk ends at the sink (1, 1).
  `Walk.stuck_iff_basin_two` reads the stuck state off that move.
* `pin_basin_count`: 23 of the 25 vectors are in the basin; (0, 1) and (1, 1) are not.
* `leak_root`: `+A` beside `+A`. The walk from the origin stops at (1, 0), where thread `1` waits
  for the lock that thread `0` kept; the origin is outside the basin.
* `deep_root`, `deep_inside`, `deep_exit`, `deep_stuck`: `+C -C +A +B -B -A` beside
  `+C -C +B +A -A -B`. Both moves from the origin stay in the basin; the path (0, 0), (0, 1),
  (0, 2) lies in the basin, and the move from (0, 2) to (0, 3) leaves it.
* `guarded_covers`, `guarded_exit`: `+C +A +B -B -A -C` beside `+C +B +A -A -B -C` is deadlock
  free, yet the move from (2, 1) to (2, 2) leaves the basin. (2, 1) is not reached: the exit
  must be reached inside the basin.

Basin facts are decided by the bounded walk (`Walk.basin_iff_walk`). Reachability verdicts are
decided as in `GridExamples`: `decide +kernel` checks a breadth-first schedule family by `Covers`.
These are semantic witnesses, not claims about a Rust source program.
-/

namespace Minerva.Process.Deadlock.WalkExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Grid
open Minerva.Process.Deadlock.Walk
open Minerva.Process.Deadlock.GridExamples (pin)
open Minerva.Process.Deadlock.ProjectionExamples (explore)

/-! ## The 17-state pair -/

/-- The walk from the origin passes (4, 0): the origin is in the basin. -/
theorem pin_root_basin :
    walk pin eastFirst 4 (fun _ => 0) = ![4, 0] ∧ Basin pin eastFirst (fun _ => 0) := by
  decide

/-- The move north from the origin leaves the basin: from (0, 1) the walk ends at the sink
(1, 1). -/
theorem pin_exit :
    Step pin (fun _ => 0) ![0, 1] ∧ ¬Basin pin eastFirst ![0, 1] ∧
      walk pin eastFirst 8 ![0, 1] = ![1, 1] := by
  decide

/-- The stuck state of the pair, read off the move that leaves the basin at the origin. -/
theorem pin_stuck : system.closure (Stuck system Final) (root pin) :=
  (stuck_iff_basin_two pin).mpr
    (Or.inr ⟨_, _, pin_exit.1, pin_root_basin.2, pin_exit.2.1, .refl⟩)

/-- 23 of the 25 vectors are in the basin. -/
theorem pin_basin_count :
    ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
      fun p => Basin pin eastFirst ![p.1, p.2]).card = 23 := by
  decide +kernel

/-! ## The walk from the origin stops -/

/-- `+A` beside `+A`. -/
def leak : Fin 2 → List (Op (Fin 1))
  | 0 => [.acquire 0]
  | 1 => [.acquire 0]

/-- The walk from the origin stops at (1, 0), so the origin is outside the basin, and the
stuck state is read off the first disjunct. -/
theorem leak_root :
    walk leak eastFirst 2 (fun _ => 0) = ![1, 0] ∧ ¬Basin leak eastFirst (fun _ => 0) ∧
      system.closure (Stuck system Final) (root leak) := by
  have h : ¬Basin leak eastFirst (fun _ => 0) := by decide
  exact ⟨by decide, h, (stuck_iff_basin_two leak).mpr (Or.inl h)⟩

/-! ## An exit away from the origin -/

/-- `+C -C +A +B -B -A` beside `+C -C +B +A -A -B`. -/
def deep : Fin 2 → List (Op (Fin 3))
  | 0 => [.acquire 2, .release 2, .acquire 0, .acquire 1, .release 1, .release 0]
  | 1 => [.acquire 2, .release 2, .acquire 1, .acquire 0, .release 0, .release 1]

/-- The origin and both of its successors are in the basin. -/
theorem deep_root :
    Basin deep eastFirst (fun _ => 0) ∧
      ∀ i, Basin deep eastFirst (Function.update (fun _ => 0) i 1) := by
  decide

/-- The path (0, 0), (0, 1), (0, 2) lies in the basin. -/
theorem deep_inside : Inside deep eastFirst (fun _ => 0) ![0, 2] :=
  .head (b := ![0, 1]) ⟨by decide, by decide, by decide⟩
    (.single ⟨by decide, by decide, by decide⟩)

/-- The move from (0, 2) to (0, 3) leaves the basin. -/
theorem deep_exit :
    Step deep ![0, 2] ![0, 3] ∧ Basin deep eastFirst ![0, 2] ∧
      ¬Basin deep eastFirst ![0, 3] := by
  decide

/-- The stuck state of the pair, read off the exit at (0, 2). -/
theorem deep_stuck : system.closure (Stuck system Final) (root deep) :=
  (stuck_iff_basin_two deep).mpr
    (Or.inr ⟨_, _, deep_exit.1, deep_exit.2.1, deep_exit.2.2, deep_inside⟩)

/-! ## An exit that is not reached -/

/-- `+C +A +B -B -A -C` beside `+C +B +A -A -B -C`. -/
def guarded : Fin 2 → List (Op (Fin 3))
  | 0 => [.acquire 2, .acquire 0, .acquire 1, .release 1, .release 0, .release 2]
  | 1 => [.acquire 2, .acquire 1, .acquire 0, .release 0, .release 1, .release 2]

/-- A breadth-first schedule family of the guarded pair is closed. -/
theorem guarded_covers : Covers guarded (explore guarded 13) := by decide +kernel

/-- The guarded pair is deadlock free, yet the move from (2, 1) to (2, 2) leaves the basin;
(2, 1) is not reached. -/
theorem guarded_exit :
    ¬system.closure (Stuck system Final) (root guarded) ∧ Step guarded ![2, 1] ![2, 2] ∧
      Basin guarded eastFirst ![2, 1] ∧ ¬Basin guarded eastFirst ![2, 2] ∧
      ¬GReach guarded ![2, 1] := by
  refine ⟨deadlockFree_iff_not_closure_stuck.mp
    (deadlockFree_of_covers guarded_covers (by decide +kernel)), by decide, by decide,
    by decide, ?_⟩
  rw [gReach_iff_of_covers guarded_covers (by decide)]
  decide +kernel

end Minerva.Process.Deadlock.WalkExamples

/-- info: 'Minerva.Process.Deadlock.WalkExamples.pin_root_basin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.WalkExamples.pin_root_basin

/-- info: 'Minerva.Process.Deadlock.WalkExamples.pin_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.WalkExamples.pin_exit

/-- info: 'Minerva.Process.Deadlock.WalkExamples.pin_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.WalkExamples.pin_stuck

/-- info: 'Minerva.Process.Deadlock.WalkExamples.pin_basin_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.WalkExamples.pin_basin_count

/-- info: 'Minerva.Process.Deadlock.WalkExamples.leak_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.WalkExamples.leak_root

/-- info: 'Minerva.Process.Deadlock.WalkExamples.deep_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.WalkExamples.deep_root

/-- info: 'Minerva.Process.Deadlock.WalkExamples.deep_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.WalkExamples.deep_inside

/-- info: 'Minerva.Process.Deadlock.WalkExamples.deep_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.WalkExamples.deep_exit

/-- info: 'Minerva.Process.Deadlock.WalkExamples.deep_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.WalkExamples.deep_stuck

/-- info: 'Minerva.Process.Deadlock.WalkExamples.guarded_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.WalkExamples.guarded_covers

/-- info: 'Minerva.Process.Deadlock.WalkExamples.guarded_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.WalkExamples.guarded_exit
