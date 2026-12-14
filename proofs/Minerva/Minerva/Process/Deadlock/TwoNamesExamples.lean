import Minerva.Process.Deadlock.TwoNames
import Minerva.Process.Deadlock.PatternExamples

/-!
# Two-name exhibits

Pins for `Deadlock.TwoNames`. Locks are `Fin 3` or `Fin 4`; write A, B, C, D (or G, A,
B) for 0, 1, 2, 3.

* The 17-state pair, in the class: T0 = `+B +A -B -A`, T1 = `+A +B -A -B`
  (`HistoryExamples.pair17`) is `TwoNames`, `WF`, `NoReacquire` and `Balanced`. At
  (3, 3) T0 holds A after it releases B, and T1 holds B after it releases A. This is a
  strong two-cycle, so E2 rejects the tuple, which passes the AH test. The tuple at
  (3, 3) is not a potential cycle: the next operation of T0 there is a release. At
  (1, 1) no prefix is strong, so E2 reaches it. That tuple is a potential cycle, and
  the state there is stuck.
* `pair17_no_cycle_at_33`: no witness at (3, 3), in either thread order; the witness at
  (1, 1).
* Both branches of `descends_twoNames`. `strongSame` (`+A +B -B +B -B -A` beside
  `+B +A -A +A -A -B`) keeps the orientation; `strongRev` (`+B +A -B +B -B -A` beside
  `+A +B -A +A -A -B`) reverses it. Each is in the class and has a potential cycle at
  (3, 3) whose tuple is unreachable. Each has a reachable potential cycle at (1, 1).
* Three excluded shapes. Each pair is `WF`, `NoReacquire` and `Balanced`, not
  `TwoNames`. The name count of each word is proved. Each has a potential cycle, and
  all its reachable states are covered and none is stuck. So PATTERN fails off the
  class.
  - The FIFO pin (`R:441-456`): T0 = `+G +A +B -G -A +A -B -A`, T1 =
    `+G +B +A -G -B +B -A -B`; 3 names each; 42 states; cycle at (5, 5).
  - The minimum pin: `+A +B -A +C -B -C` beside `+A +B +C -B +B -A -B -C`; 3 names
    each; 36 states; cycle at (3, 4). It is the least false positive only in a finite
    check (pairs of words over 3 locks, length at most 8).
  - The acquire-once pin: `+A +B -A +C +D -B -C -D` beside `+A +B -B +D +C -A -C -D`;
    4 names each; 48 states; cycle at (4, 4). Both words acquire each lock once.
  The second word of the minimum pin acquires B again after it releases B. It stays
  `NoReacquire`, which forbids only an acquire of a held lock; it is not acquire-once.
* Premise witnesses for the forward half of P2. `-A` alone is `NoReacquire`, `Balanced`
  and `TwoNames`, not `WF`. `+A +A -A` is `WF`, `Balanced` and `TwoNames`, not
  `NoReacquire`. Each is stuck at a single thread and has no potential cycle. The
  leaked guard (`PatternExamples.leak_excluded`) is the `Balanced` witness; it is `WF`
  and `TwoNames` (`leak_twoNames_wf`).
* Premise witnesses for E2 sufficiency: `e2_needs_wf` (`-A`), `e2_needs_noReacquire`
  (`+A +A -A`), `e2_needs_twoNames` (the 38-state pair at (5, 5), a prefix with more
  than two names). Each tuple passes the test and is unreachable.
* Premise witnesses for `descends_twoNames`. `badRel` (`-B +A +B -A -B` beside
  `+B +A -A -B`) is not `WF`. `selfLock` (`+A +A +B -B -A` beside `+B +A -A -B`) is not
  `NoReacquire`. Each meets the other premises and has a potential cycle, yet no
  potential cycle has a reachable tuple.
* `crossFree_inClass`: `+A +B -A -B` twice is in the class and not `Nested`. It has no
  potential cycle, so it is deadlock free by P2.
* `illTail_local`: T0 = `+A -A -B`, T1 = `+B -B`, cut at (2, 0). The program is not
  `WF`, but the prefix program is. So `reaches_iff_strong` does not apply, and
  `reaches_iff_strong_local` gives the verdict: the tuple is reachable.

The pins are decided by `decide` in the kernel, and the checker searches by
`decide +kernel`; no pin uses `native_decide`. These are semantic witnesses, not claims
about a Rust source program.
-/

namespace Minerva.Process.Deadlock.TwoNamesExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Reduction
open Minerva.Process.Deadlock.History
open Minerva.Process.Deadlock.Pattern
open Minerva.Process.Deadlock.HistoryExamples (pair17)

/-! ## The 17-state pair: in the class -/

/-- The pair is in the class. At (3, 3) its strong two-cycle rejects the tuple, which is
not a potential cycle. At (1, 1) it has no strong prefix and is reachable; it is stuck. -/
theorem pair17_inClass :
    TwoNames pair17 ∧ WF pair17 ∧ NoReacquire pair17 ∧ Balanced pair17 ∧
      Strong (fun i => (pair17 i).take (![3, 3] i)) 0 1 ∧
      Strong (fun i => (pair17 i).take (![3, 3] i)) 1 0 ∧
      ¬JointlyReachable pair17 ![3, 3] ∧ JointlyReachable pair17 ![1, 1] ∧
      PotentialCycle pair17 ∧ system.closure (Stuck system Final) (root pair17) := by
  have h2 : TwoNames pair17 := by decide
  have wf : WF pair17 := (wf_iff _).mpr (by decide)
  have hr : NoReacquire pair17 := by decide
  have bal : Balanced pair17 := by decide
  have hab : Strong (fun i => (pair17 i).take (![3, 3] i)) 0 1 := by decide
  have hba : Strong (fun i => (pair17 i).take (![3, 3] i)) 1 0 := by decide
  have hnone : ∀ a b, ¬Strong (fun i => (pair17 i).take (![1, 1] i)) a b := by decide
  have hpc : PotentialCycle pair17 := by decide +kernel
  refine ⟨h2, wf, hr, bal, hab, hba, fun h => strongAcyclic_of_reaches h 0 (.tail (.single hab) hba),
    (jointlyReachable_iff_strong wf hr h2 _).mpr ⟨by decide, fun a ha => ?_⟩, hpc,
    (stuck_reachable_iff_potentialCycle_twoNames wf hr bal h2).mpr hpc⟩
  obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.mp ha
  exact hnone a b hb

/-- The 17-state pair has no potential cycle at (3, 3): T0's next operation there is a
release. Its potential cycle is at (1, 1). -/
theorem pair17_no_cycle_at_33 :
    ¬Witness pair17 0 id ![3, 3] ∧ ¬Witness pair17 0 ![1, 0] ![3, 3] ∧
      Witness pair17 0 id ![1, 1] := by
  decide

/-! ## Both branches of `descends_twoNames` -/

/-- Same orientation. T0 = `+A +B -B +B -B -A`, T1 = `+B +A -A +A -A -B`. -/
abbrev strongSame : Fin 2 → List (Op (Fin 3))
  | 0 => [.acquire 0, .acquire 1, .release 1, .acquire 1, .release 1, .release 0]
  | 1 => [.acquire 1, .acquire 0, .release 0, .acquire 0, .release 0, .release 1]

/-- Reversed orientation. T0 = `+B +A -B +B -B -A`, T1 = `+A +B -A +A -A -B`. -/
abbrev strongRev : Fin 2 → List (Op (Fin 3))
  | 0 => [.acquire 1, .acquire 0, .release 1, .acquire 1, .release 1, .release 0]
  | 1 => [.acquire 0, .acquire 1, .release 0, .acquire 0, .release 0, .release 1]

/-- The same-orientation branch of `descends_twoNames`: both endpoints at (3, 3) are
strong, and that tuple is unreachable. The first waits at (1, 1) keep the orientation and
are reachable. -/
theorem strongSame_descent :
    TwoNames strongSame ∧ WF strongSame ∧ NoReacquire strongSame ∧ Balanced strongSame ∧
      Witness strongSame 0 id ![3, 3] ∧ ¬JointlyReachable strongSame ![3, 3] ∧
      Witness strongSame 0 id ![1, 1] ∧ JointlyReachable strongSame ![1, 1] := by
  have h2 : TwoNames strongSame := by decide
  have wf : WF strongSame := (wf_iff _).mpr (by decide)
  have hr : NoReacquire strongSame := by decide
  have hab : Strong (fun i => (strongSame i).take (![3, 3] i)) 0 1 := by decide
  have hba : Strong (fun i => (strongSame i).take (![3, 3] i)) 1 0 := by decide
  have hnone : ∀ a b, ¬Strong (fun i => (strongSame i).take (![1, 1] i)) a b := by decide
  refine ⟨h2, wf, hr, by decide, by decide,
    fun h => strongAcyclic_of_reaches h 0 (.tail (.single hab) hba), by decide,
    (jointlyReachable_iff_strong wf hr h2 _).mpr ⟨by decide, fun a ha => ?_⟩⟩
  obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.mp ha
  exact hnone a b hb

/-- The reversed branch of `descends_twoNames`: both endpoints at (3, 3) are strong, and
that tuple is unreachable. The first waits at (1, 1) reverse the orientation and are
reachable. -/
theorem strongRev_descent :
    TwoNames strongRev ∧ WF strongRev ∧ NoReacquire strongRev ∧ Balanced strongRev ∧
      Witness strongRev 0 id ![3, 3] ∧ ¬JointlyReachable strongRev ![3, 3] ∧
      Witness strongRev 0 id ![1, 1] ∧ JointlyReachable strongRev ![1, 1] := by
  have h2 : TwoNames strongRev := by decide
  have wf : WF strongRev := (wf_iff _).mpr (by decide)
  have hr : NoReacquire strongRev := by decide
  have hab : Strong (fun i => (strongRev i).take (![3, 3] i)) 0 1 := by decide
  have hba : Strong (fun i => (strongRev i).take (![3, 3] i)) 1 0 := by decide
  have hnone : ∀ a b, ¬Strong (fun i => (strongRev i).take (![1, 1] i)) a b := by decide
  refine ⟨h2, wf, hr, by decide, by decide,
    fun h => strongAcyclic_of_reaches h 0 (.tail (.single hab) hba), by decide,
    (jointlyReachable_iff_strong wf hr h2 _).mpr ⟨by decide, fun a ha => ?_⟩⟩
  obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.mp ha
  exact hnone a b hb

/-! ## The FIFO pin: an excluded shape -/

/-- T0 = `+G +A +B -G -A +A -B -A`, T1 = `+G +B +A -G -B +B -A -B`. -/
abbrev fifo42 : Fin 2 → List (Op (Fin 3))
  | 0 => [.acquire 0, .acquire 1, .acquire 2, .release 0, .release 1, .acquire 1, .release 2,
      .release 1]
  | 1 => [.acquire 0, .acquire 2, .acquire 1, .release 0, .release 2, .acquire 2, .release 1,
      .release 2]

/-- One schedule for each reachable state of `fifo42`. -/
abbrev fifo42Schedules : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [1, 1], [0, 0, 0], [1, 1, 1], [0, 0, 0, 0], [1, 1, 1, 1],
    [0, 0, 0, 0, 0], [0, 0, 0, 0, 1], [1, 1, 1, 1, 0], [1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1], [1, 1, 1, 1, 0, 1], [1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1], [1, 1, 1, 1, 0, 1, 1], [1, 1, 1, 1, 1, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1], [1, 1, 1, 1, 0, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1, 1],
    [1, 1, 1, 1, 0, 1, 1, 1, 0], [1, 1, 1, 1, 0, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    [1, 1, 1, 1, 0, 1, 1, 1, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
    [1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
    [1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]]

/-- The FIFO pair is `WF`, `NoReacquire` and `Balanced`, not `TwoNames`. It has a
potential cycle, and it is deadlock free over all 42 reachable states. -/
theorem fifo42_excluded :
    ¬TwoNames fifo42 ∧ (names (fifo42 0)).card = 3 ∧ (names (fifo42 1)).card = 3 ∧
      WF fifo42 ∧ NoReacquire fifo42 ∧ Balanced fifo42 ∧
      PotentialCycle fifo42 ∧ DeadlockFree system Final (root fifo42) ∧
      {s : State (Fin 3) (Fin 2) | system.Reach (root fifo42) s}.ncard = 42 := by
  have hW : Covers fifo42 fifo42Schedules := by decide
  refine ⟨by decide, by decide, by decide, (wf_iff _).mpr (by decide), by decide, by decide,
    by decide +kernel, deadlockFree_of_covers hW (by decide), ?_⟩
  rw [reachable_ncard_eq hW]
  decide

/-- The potential cycle of `fifo42` at (5, 5): T0 holds B and requests A, T1 holds A and
requests B. -/
theorem fifo42_witness : Witness fifo42 0 id ![5, 5] := by decide

/-! ## The minimum pin: an excluded shape -/

/-- T0 = `+A +B -A +C -B -C`, T1 = `+A +B +C -B +B -A -B -C`. -/
abbrev min36 : Fin 2 → List (Op (Fin 3))
  | 0 => [.acquire 0, .acquire 1, .release 0, .acquire 2, .release 1, .release 2]
  | 1 => [.acquire 0, .acquire 1, .acquire 2, .release 1, .acquire 1, .release 0, .release 1,
      .release 2]

/-- One schedule for each reachable state of `min36`. -/
abbrev min36Schedules : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [1, 1], [0, 0, 0], [1, 1, 1], [0, 0, 0, 0], [0, 0, 0, 1],
    [1, 1, 1, 1], [0, 0, 0, 0, 0], [0, 0, 0, 0, 1], [1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1], [1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 1],
    [1, 1, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1],
    [1, 1, 1, 1, 1, 1, 0, 1], [1, 1, 1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 0, 1, 0], [1, 1, 1, 1, 1, 1, 0, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 0, 1, 0, 0], [1, 1, 1, 1, 1, 1, 0, 1, 0, 1],
    [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]]

/-- The minimum pair is `WF`, `NoReacquire` and `Balanced`, not `TwoNames`. It has a
potential cycle, and it is deadlock free over all 36 reachable states. -/
theorem min36_excluded :
    ¬TwoNames min36 ∧ (names (min36 0)).card = 3 ∧ (names (min36 1)).card = 3 ∧
      WF min36 ∧ NoReacquire min36 ∧ Balanced min36 ∧
      PotentialCycle min36 ∧ DeadlockFree system Final (root min36) ∧
      {s : State (Fin 3) (Fin 2) | system.Reach (root min36) s}.ncard = 36 := by
  have hW : Covers min36 min36Schedules := by decide
  refine ⟨by decide, by decide, by decide, (wf_iff _).mpr (by decide), by decide, by decide,
    by decide +kernel, deadlockFree_of_covers hW (by decide), ?_⟩
  rw [reachable_ncard_eq hW]
  decide

/-- The potential cycle of `min36` at (3, 4): T0 holds B and requests C, T1 holds A and
C and requests B. -/
theorem min36_witness : Witness min36 0 id ![3, 4] := by decide

/-! ## The acquire-once pin: an excluded shape -/

/-- T0 = `+A +B -A +C +D -B -C -D`, T1 = `+A +B -B +D +C -A -C -D`. -/
abbrev once48 : Fin 2 → List (Op (Fin 4))
  | 0 => [.acquire 0, .acquire 1, .release 0, .acquire 2, .acquire 3, .release 1, .release 2,
      .release 3]
  | 1 => [.acquire 0, .acquire 1, .release 1, .acquire 3, .acquire 2, .release 0, .release 2,
      .release 3]

/-- One schedule for each reachable state of `once48`. -/
abbrev once48Schedules : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [1, 1], [0, 0, 0], [1, 1, 1], [0, 0, 0, 0], [0, 0, 0, 1],
    [1, 1, 1, 1], [0, 0, 0, 0, 0], [0, 0, 0, 0, 1], [1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1], [1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1],
    [1, 1, 1, 1, 1, 1, 0], [1, 1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 1], [1, 1, 1, 1, 1, 1, 0, 0],
    [1, 1, 1, 1, 1, 1, 0, 1], [1, 1, 1, 1, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1, 1], [1, 1, 1, 1, 1, 1, 0, 0, 0],
    [1, 1, 1, 1, 1, 1, 0, 0, 1], [1, 1, 1, 1, 1, 1, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 1, 1, 1], [1, 1, 1, 1, 1, 1, 0, 0, 0, 1],
    [1, 1, 1, 1, 1, 1, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0], [1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]]

/-- The acquire-once pair is `WF`, `NoReacquire` and `Balanced`, not `TwoNames`. It has
a potential cycle, and it is deadlock free over all 48 reachable states. -/
theorem once48_excluded :
    ¬TwoNames once48 ∧ (names (once48 0)).card = 4 ∧ (names (once48 1)).card = 4 ∧
      WF once48 ∧ NoReacquire once48 ∧ Balanced once48 ∧
      PotentialCycle once48 ∧ DeadlockFree system Final (root once48) ∧
      {s : State (Fin 4) (Fin 2) | system.Reach (root once48) s}.ncard = 48 := by
  have hW : Covers once48 once48Schedules := by decide
  refine ⟨by decide, by decide, by decide, (wf_iff _).mpr (by decide), by decide, by decide,
    by decide +kernel, deadlockFree_of_covers hW (by decide), ?_⟩
  rw [reachable_ncard_eq hW]
  decide

/-- The potential cycle of `once48` at (4, 4): T0 holds B and C and requests D, T1 holds
A and D and requests C. -/
theorem once48_witness : Witness once48 0 id ![4, 4] := by decide

/-! ## Premise witnesses for the forward half -/

/-- `-A`, one thread. -/
abbrev unowned : Fin 1 → List (Op (Fin 3))
  | 0 => [.release 0]

/-- `-A` is `NoReacquire`, `Balanced` and `TwoNames`, not `WF`. It is stuck at the root
and has no potential cycle: the forward half needs `WF`. -/
theorem unowned_excluded :
    ¬WF unowned ∧ NoReacquire unowned ∧ Balanced unowned ∧ TwoNames unowned ∧
      system.closure (Stuck system Final) (root unowned) ∧ ¬PotentialCycle unowned := by
  refine ⟨fun h => ?_, by decide, by decide, by decide, ⟨_, .refl _ _, ?_, ?_⟩,
    by decide +kernel⟩
  · have := (wf_iff _).mp h
    revert this
    decide
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-- `+A +A -A`, one thread. -/
abbrev reacquire : Fin 1 → List (Op (Fin 3))
  | 0 => [.acquire 0, .acquire 0, .release 0]

/-- `+A +A -A` is `WF`, `Balanced` and `TwoNames`, not `NoReacquire`. It is stuck after
one step and has no potential cycle: the forward half needs `NoReacquire`. -/
theorem reacquire_excluded :
    WF reacquire ∧ ¬NoReacquire reacquire ∧ Balanced reacquire ∧ TwoNames reacquire ∧
      system.closure (Stuck system Final) (root reacquire) ∧ ¬PotentialCycle reacquire := by
  refine ⟨(wf_iff _).mpr (by decide), by decide, by decide, by decide,
    ⟨_, (run_path (w := [0]) rfl).reach, ?_, ?_⟩, by decide +kernel⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-! ## Premise witnesses for E2 -/

/-- E2 sufficiency needs `WF`: `-A` meets every other premise, and its end tuple is
unreachable. -/
theorem e2_needs_wf :
    ¬WF unowned ∧ NoReacquire unowned ∧ (∀ i, (names (unowned i)).card ≤ 2) ∧
      HeldDisjoint unowned ∧ StrongAcyclic unowned ∧ ¬Reaches unowned unowned := by
  have hW : Covers unowned [[]] := by decide
  have hnone : ∀ a b, ¬Strong unowned a b := by decide
  refine ⟨fun h => ?_, by decide, by decide, by decide, fun a ha => ?_, ?_⟩
  · have := (wf_iff _).mp h
    revert this
    decide
  · obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.mp ha
    exact hnone a b hb
  · rintro ⟨s, hs, hp⟩
    have hv : remaining s ∈ remaining '' {s | system.Reach (root unowned) s} := ⟨s, hs, rfl⟩
    rw [remaining_image_eq hW] at hv
    have hrem : remaining s = fun _ => 0 := by
      funext i
      have := congrArg List.length (hp i)
      simp only [List.length_append] at this
      simp only [remaining]
      fin_cases i
      simp at this ⊢
      omega
    rw [hrem] at hv
    revert hv
    decide

/-- E2 sufficiency needs `NoReacquire`: the end tuple of `+A +A -A`. -/
theorem e2_needs_noReacquire :
    WF HistoryExamples.reacquire ∧ ¬NoReacquire HistoryExamples.reacquire ∧
      (∀ i, (names (HistoryExamples.reacquire i)).card ≤ 2) ∧
      HeldDisjoint HistoryExamples.reacquire ∧ StrongAcyclic HistoryExamples.reacquire ∧
      ¬Reaches HistoryExamples.reacquire HistoryExamples.reacquire := by
  have hnone : ∀ a b, ¬Strong HistoryExamples.reacquire a b := by decide
  obtain ⟨-, hwf, hnr, hd, -, hnot⟩ := HistoryExamples.reacquire_excluded
  refine ⟨hwf, hnr, by decide, hd, fun a ha => ?_, hnot⟩
  obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.mp ha
  exact hnone a b hb

/-- E2 sufficiency needs two names per prefix: `PatternExamples.gate38` at (5, 5). -/
theorem e2_needs_twoNames :
    WF PatternExamples.gate38 ∧ NoReacquire PatternExamples.gate38 ∧
      ¬(∀ i, (names ((PatternExamples.gate38 i).take (![5, 5] i))).card ≤ 2) ∧
      HeldDisjoint (fun i => (PatternExamples.gate38 i).take (![5, 5] i)) ∧
      StrongAcyclic (fun i => (PatternExamples.gate38 i).take (![5, 5] i)) ∧
      ¬JointlyReachable PatternExamples.gate38 ![5, 5] := by
  have hW : Covers PatternExamples.gate38 PatternExamples.gate38Schedules := by decide
  have hR : ∀ a b, Strong (fun i => (PatternExamples.gate38 i).take (![5, 5] i)) a b → b = 0 ∧ a ≠ 0 := by
    decide
  refine ⟨(wf_iff _).mpr (by decide), by decide, by decide, by decide, fun a ha => ?_, ?_⟩
  · obtain ⟨b, hab, -⟩ := Relation.TransGen.head'_iff.mp ha
    obtain ⟨c, -, hca⟩ := Relation.TransGen.tail'_iff.mp ha
    exact (hR a b hab).2 (hR c a hca).1
  · rintro ⟨s, hs, hp⟩
    have hv : remaining s ∈ remaining '' {s | system.Reach (root PatternExamples.gate38) s} := ⟨s, hs, rfl⟩
    rw [remaining_image_eq hW] at hv
    have hrem : remaining s = fun _ => 3 := by
      funext i
      have := congrArg List.length (hp i)
      simp only [List.length_append, List.length_take] at this
      simp only [remaining]
      fin_cases i <;> simp at this ⊢ <;> omega
    rw [hrem] at hv
    revert hv
    decide

/-! ## Premise witnesses for `descends_twoNames` -/

/-- Every potential cycle over two threads contains thread `0`. -/
theorem cycle_thread_zero {L : Type*} [DecidableEq L] {P : Fin 2 → List (Op L)} (c : Cycle P) :
    ∃ k, c.thread k = 0 := by
  have hne : (0 : Fin (c.len + 2)) ≠ 1 := fun h => by
    have := congrArg Fin.val h
    simp at this
  have hd := c.inj.ne hne
  have key : ∀ x y : Fin 2, x ≠ y → x ≠ 0 → y = 0 := by decide
  by_cases h : c.thread 0 = 0
  · exact ⟨0, h⟩
  · exact ⟨1, key _ _ hd h⟩

/-! ## `Descends` without `WF` -/

/-- T0 = `-B +A +B -A -B`, T1 = `+B +A -A -B`. -/
abbrev badRel : Fin 2 → List (Op (Fin 3))
  | 0 => [.release 1, .acquire 0, .acquire 1, .release 0, .release 1]
  | 1 => [.acquire 1, .acquire 0, .release 0, .release 1]

/-- Thread `0` never moves. -/
theorem badRel_frozen : ∀ s, system.Reach (root badRel) s → s.program 0 = badRel 0 := by
  intro s hs
  induction hs with
  | refl => rfl
  | @tail s t hs hm ih =>
    obtain ⟨j, hj⟩ := hm
    have hj' : fire s j = some t := hj
    obtain ⟨u, hu, hH⟩ := tracks_of_reach hs 0
    have hu0 : u = [] := by
      rw [ih] at hu
      have := congrArg List.length hu
      simp only [List.length_append] at this
      exact List.length_eq_zero_iff.mp (by omega)
    rcases fire_eq_some_iff.mp hj' with ⟨l, rest, hk, -, rfl⟩ | ⟨l, rest, hk, hh, rfl⟩
    · by_cases h0 : j = 0
      · subst h0
        rw [ih] at hk
        simp at hk
      · simp [Function.update_of_ne (Ne.symm h0), ih]
    · by_cases h0 : j = 0
      · subst h0
        rw [ih] at hk
        simp only [List.cons.injEq, Op.release.injEq] at hk
        obtain ⟨rfl, -⟩ := hk
        have := (hH _).mp hh
        rw [hu0] at this
        simp [held] at this
      · simp [Function.update_of_ne (Ne.symm h0), ih]

/-- Off `WF`, `Descends` fails: `badRel` is `NoReacquire`, `Balanced` and
`TwoNames`, has a potential cycle, and no potential cycle has a reachable tuple. -/
theorem descends_needs_wf :
    ¬WF badRel ∧ NoReacquire badRel ∧ Balanced badRel ∧ TwoNames badRel ∧
      PotentialCycle badRel ∧ ¬Descends badRel ∧
      system.closure (Stuck system Final) (root badRel) := by
  have hpc : PotentialCycle badRel := by decide +kernel
  refine ⟨fun h => ?_, by decide, by decide, by decide, hpc, fun hd => ?_,
    ⟨_, (run_path (w := [1, 1, 1, 1]) rfl).reach, ?_, ?_⟩⟩
  · have := (wf_iff _).mp h
    revert this
    decide
  · obtain ⟨c⟩ := hpc
    obtain ⟨c', s, hs, hu⟩ := hd c
    have h0 := hu 0
    rw [badRel_frozen s hs] at h0
    have hnil : c'.tuple 0 = [] := by
      have := congrArg List.length h0
      simp only [List.length_append] at this
      exact List.length_eq_zero_iff.mp (by omega)
    obtain ⟨k, hk⟩ := cycle_thread_zero c'
    have hm := c'.next (k - 1)
    rw [show k - 1 + 1 = k by abel, ← c'.tuple_thread, hk, hnil] at hm
    simp [held] at hm
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-! ## `Descends` without `NoReacquire` -/

/-- T0 = `+A +A +B -B -A`, T1 = `+B +A -A -B`. -/
abbrev selfLock : Fin 2 → List (Op (Fin 3))
  | 0 => [.acquire 0, .acquire 0, .acquire 1, .release 1, .release 0]
  | 1 => [.acquire 1, .acquire 0, .release 0, .release 1]

/-- Thread `0` moves at most once. -/
theorem selfLock_frozen : ∀ s, system.Reach (root selfLock) s →
    s.program 0 = selfLock 0 ∨ s.program 0 = (selfLock 0).tail := by
  intro s hs
  induction hs with
  | refl => exact Or.inl rfl
  | @tail s t hs hm ih =>
    obtain ⟨j, hj⟩ := hm
    have hj' : fire s j = some t := hj
    obtain ⟨u, hu, hH⟩ := tracks_of_reach hs 0
    by_cases h0 : j = 0
    · subst h0
      rcases ih with ih | ih
      · rcases fire_eq_some_iff.mp hj' with ⟨l, rest, hk, -, rfl⟩ | ⟨l, rest, hk, -, rfl⟩
        · rw [ih] at hk
          simp only [List.cons.injEq] at hk
          obtain ⟨-, rfl⟩ := hk
          right
          simp
        · rw [ih] at hk
          simp at hk
      · have hu1 : u = [.acquire 0] := by
          rw [ih] at hu
          exact List.append_cancel_right (hu.symm.trans rfl)
        rcases fire_eq_some_iff.mp hj' with ⟨l, rest, hk, hf, rfl⟩ | ⟨l, rest, hk, -, rfl⟩
        · rw [ih] at hk
          simp only [List.tail_cons, List.cons.injEq, Op.acquire.injEq] at hk
          obtain ⟨rfl, -⟩ := hk
          have : s.holder 0 = some 0 := (hH 0).mpr (by rw [hu1]; decide)
          rw [this] at hf
          cases hf
        · rw [ih] at hk
          simp at hk
    · rcases fire_eq_some_iff.mp hj' with ⟨l, rest, hk, -, rfl⟩ | ⟨l, rest, hk, -, rfl⟩ <;>
        simpa [Function.update_of_ne (Ne.symm h0)] using ih

/-- Off `NoReacquire`, `Descends` fails: `selfLock` is `WF`, `Balanced` and
`TwoNames`, has a potential cycle, and no potential cycle has a reachable tuple. -/
theorem descends_needs_noReacquire :
    WF selfLock ∧ ¬NoReacquire selfLock ∧ Balanced selfLock ∧ TwoNames selfLock ∧
      PotentialCycle selfLock ∧ ¬Descends selfLock := by
  have hpc : PotentialCycle selfLock := by decide +kernel
  refine ⟨(wf_iff _).mpr (by decide), by decide, by decide, by decide, hpc, fun hd => ?_⟩
  obtain ⟨c⟩ := hpc
  obtain ⟨c', s, hs, hu⟩ := hd c
  obtain ⟨k, hk⟩ := cycle_thread_zero c'
  have hprev := c'.next (k - 1)
  rw [show k - 1 + 1 = k by abel] at hprev
  have h0 := hu 0
  rw [← hk, c'.tuple_thread] at h0
  rcases selfLock_frozen s hs with h | h <;> rw [hk, h] at h0
  · have hnil : c'.pre k = [] := by
      have := congrArg List.length h0
      simp only [List.length_append] at this
      exact List.length_eq_zero_iff.mp (by omega)
    rw [hnil] at hprev
    simp [held] at hprev
  · have hone : c'.pre k = [.acquire 0] := List.append_cancel_right (h0.symm.trans rfl)
    obtain ⟨z, hz⟩ := c'.wait k
    rw [hk, hone] at hz
    simp only [selfLock, List.singleton_append, List.cons.injEq, Op.acquire.injEq] at hz
    have hreq : c'.req k = 0 := hz.2.1.symm
    have hkk : k ≠ k + 1 := fun h => by
      have := congrArg (fun x => (x - k).val) h
      simp at this
    have hnext := c'.next k
    have hheld : c'.req k ∈ held (c'.pre k) := by rw [hone, hreq]; decide
    exact Finset.disjoint_left.mp (c'.disjoint k (k + 1) hkk) hheld hnext

/-! ## In the class, both sides false -/

/-- T0 = T1 = `+A +B -A -B`: not `Nested`, in the class, no potential cycle. -/
abbrev crossFree : Fin 2 → List (Op (Fin 3))
  | 0 => [.acquire 0, .acquire 1, .release 0, .release 1]
  | 1 => [.acquire 0, .acquire 1, .release 0, .release 1]

/-- `crossFree` is in the class and not `Nested`. It has no potential cycle, so it is
deadlock free by P2. -/
theorem crossFree_inClass :
    ¬Nested crossFree ∧ TwoNames crossFree ∧ WF crossFree ∧ NoReacquire crossFree ∧
      Balanced crossFree ∧ ¬PotentialCycle crossFree ∧
      DeadlockFree system Final (root crossFree) := by
  have h2 : TwoNames crossFree := by decide
  have wf : WF crossFree := (wf_iff _).mpr (by decide)
  have hr : NoReacquire crossFree := by decide
  have bal : Balanced crossFree := by decide
  have hpc : ¬PotentialCycle crossFree := by decide +kernel
  exact ⟨by decide, h2, wf, hr, bal, hpc,
    (deadlockFree_iff_no_potentialCycle_twoNames wf hr bal h2).mpr hpc⟩

/-! ## The `Balanced` witness is in the class otherwise -/

/-- The `Balanced` witness `+A` beside `+A` is `WF` and `TwoNames`. -/
theorem leak_twoNames_wf :
    TwoNames PatternExamples.leak ∧ WF PatternExamples.leak := by
  exact ⟨by decide, (wf_iff _).mpr (by decide)⟩

/-! ## The local E2 at a prefix of an ill-formed word -/

/-- T0 = `+A -A -B`, T1 = `+B -B`. -/
abbrev illTail : Fin 2 → List (Op (Fin 3))
  | 0 => [.acquire 0, .release 0, .release 1]
  | 1 => [.acquire 1, .release 1]

/-- The program is not `WF`: T0 releases B, which it does not hold. So `reaches_iff_strong`
does not apply. The prefix program at (2, 0) is `WF`, `NoReacquire` and two-name, so
`reaches_iff_strong_local` applies. Its held sets are disjoint and it has no strong edge,
so the tuple is reachable. The schedule [0, 0] reaches it too. -/
theorem illTail_local :
    ¬WF illTail ∧ WF (fun i => (illTail i).take (![2, 0] i)) ∧
      NoReacquire (fun i => (illTail i).take (![2, 0] i)) ∧
      (∀ i, (names ((illTail i).take (![2, 0] i))).card ≤ 2) ∧
      HeldDisjoint (fun i => (illTail i).take (![2, 0] i)) ∧
      StrongAcyclic (fun i => (illTail i).take (![2, 0] i)) ∧
      JointlyReachable illTail ![2, 0] ∧
      ∃ s, system.Path [0, 0] (root illTail) s ∧
        ∀ i, illTail i = (illTail i).take (![2, 0] i) ++ s.program i := by
  have wf : WF (fun i => (illTail i).take (![2, 0] i)) := (wf_iff _).mpr (by decide)
  have hr : NoReacquire (fun i => (illTail i).take (![2, 0] i)) := by decide
  have h2 : ∀ i, (names ((illTail i).take (![2, 0] i))).card ≤ 2 := by decide
  have hd : HeldDisjoint (fun i => (illTail i).take (![2, 0] i)) := by decide
  have hnone : ∀ a b, ¬Strong (fun i => (illTail i).take (![2, 0] i)) a b := by decide
  have hac : StrongAcyclic (fun i => (illTail i).take (![2, 0] i)) := fun a ha => by
    obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.mp ha
    exact hnone a b hb
  refine ⟨fun h => ?_, wf, hr, h2, hd, hac,
    (reaches_iff_strong_local wf hr (fun i => ⟨_, (List.take_append_drop _ _).symm⟩) h2).mpr
      ⟨hd, hac⟩, _, run_path (w := [0, 0]) rfl, by decide⟩
  have := (wf_iff _).mp h
  revert this
  decide

end Minerva.Process.Deadlock.TwoNamesExamples

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.pair17_inClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.pair17_inClass

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.fifo42_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.fifo42_excluded

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.fifo42_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.fifo42_witness

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.min36_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.min36_excluded

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.min36_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.min36_witness

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.once48_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.once48_excluded

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.once48_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.once48_witness

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.unowned_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.unowned_excluded

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.reacquire_excluded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.reacquire_excluded

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.pair17_no_cycle_at_33' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.pair17_no_cycle_at_33

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.strongSame_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.strongSame_descent

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.strongRev_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.strongRev_descent

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.e2_needs_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.e2_needs_wf

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.e2_needs_noReacquire' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.e2_needs_noReacquire

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.e2_needs_twoNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.e2_needs_twoNames

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.descends_needs_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.descends_needs_wf

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.descends_needs_noReacquire' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.descends_needs_noReacquire

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.crossFree_inClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.crossFree_inClass

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.leak_twoNames_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.leak_twoNames_wf

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.cycle_thread_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.cycle_thread_zero

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.badRel_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.badRel_frozen

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.selfLock_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.selfLock_frozen

/-- info: 'Minerva.Process.Deadlock.TwoNamesExamples.illTail_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TwoNamesExamples.illTail_local
