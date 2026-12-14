import Minerva.Process.Deadlock.Clock.CoverComplete
import Minerva.Process.Deadlock.Clock.Realize
import Minerva.Process.Deadlock.Clock.Main

/-!
# A clock and one thread per counter, with few locks: the theorem

## The question

`Main` reduces a counter machine with `k` counters to reaching a vector of `k + 1` lock threads,
with a number of locks that grows with the machine. Is the problem still hard when the number of
locks is bounded with the number of threads?

## What the module owns

* `gReachP_goal_iff`: the lock words `(tableP n cs).realize`, over the lock type
  `Fin (k + 1) × Fin (k + 1) × Fin 35`, reach the block boundaries of `goal n cs` iff the machine
  accepts.
* `card_locks`: that lock type has `35 (k + 1)²` elements. By `PMaze.lock_mem_word` a lock that
  occurs is named by two threads in order, so at most `35 k (k + 1) / 2` occur.

So reaching a supplied position vector of `K` straight-line lock threads over at most `35 K²`
locks is at least as hard as Accepting NNCCM with `K - 1` counters: the problem parameterized by
threads plus locks is XNLP-hard, given BGNS24 Theorem 14 (cited) and a hand argument that the map
is computable in parameterized logspace.

## Non-claims

* The words re-acquire locks after release; they are well formed and balanced
  (`PMaze.wf_realize`, `PMaze.balanced_realize`), not acquire-once.
* Nothing about stuck states. Deadlock reachability in threads plus locks stays open (Q410,
  Q411); this is the reachability half only.
* 35 is what the cover of `Cover` uses, not a minimum.
-/

namespace Minerva.Process.Deadlock.Clock

open Minerva.Process.Deadlock.Exclusion
open Minerva.Process.Deadlock

variable {k : ℕ} (n : ℕ) (cs : List (Check k))

/-- The lock words over `35 (k + 1)²` locks reach the block boundaries of the goal iff the
machine accepts. -/
theorem gReachP_goal_iff :
    Grid.GReach (tableP n cs).realize (fun i => (tableP n cs).boundary i (goal n cs i)) ↔
      Accepts n cs :=
  ((tableP n cs).cReach_iff_gReach_boundary (goal_le n cs)).symm.trans cReachP_goal_iff

/-- The lock type has `35 (k + 1)²` elements. -/
theorem card_locks (k : ℕ) :
    Fintype.card (Fin (k + 1) × Fin (k + 1) × Fin 35) = 35 * (k + 1) ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

end Minerva.Process.Deadlock.Clock

/-- info: 'Minerva.Process.Deadlock.Clock.gReachP_goal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.gReachP_goal_iff

/-- info: 'Minerva.Process.Deadlock.Clock.card_locks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.card_locks
