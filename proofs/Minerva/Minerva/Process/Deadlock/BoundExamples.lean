import Minerva.Process.Deadlock.Bound
import Minerva.Process.Deadlock.LockExamples

/-!
# Bound exhibits

Pins for `Deadlock.Bound`. AB/BA reaches 19 of the 25 position vectors that
`reachable_card_le_grid` allows. Two threads on disjoint locks reach all 9, so the
bound is tight there. The full AB/AB schedule has length N = 8, so the schedule bound
is tight too. Each count is `reachable_ncard_eq` on a decided `Covers` family. These
are semantic witnesses, not claims about a Rust source program.
-/

namespace Minerva.Process.Deadlock.BoundExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.LockExamples

/-- One schedule for each reachable state of AB/BA. -/
abbrev abbaSchedules : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 1], [0, 0, 0], [1, 1, 1], [0, 0, 0, 0], [0, 0, 0, 1],
    [1, 1, 1, 0], [1, 1, 1, 1], [0, 0, 0, 0, 1], [1, 1, 1, 0, 1], [0, 0, 0, 0, 1, 1],
    [1, 1, 1, 0, 1, 0], [0, 0, 0, 0, 1, 1, 1], [1, 1, 1, 0, 1, 0, 0], [0, 0, 0, 0, 1, 1, 1, 1]]

/-- AB/BA reaches exactly 19 states, below the grid bound 25. -/
theorem abba_reachable_card :
    {s : State (Fin 2) (Fin 2) | system.Reach (root abba) s}.ncard = 19 ∧
      ((abba 0).length + 1) * ((abba 1).length + 1) = 25 := by
  refine ⟨?_, rfl⟩
  rw [reachable_ncard_eq (W := abbaSchedules) (by decide)]
  decide

/-- Thread `0` takes and returns `a`; thread `1` takes and returns `b`. -/
abbrev disjoint : Fin 2 → List (Op (Fin 2))
  | 0 => [.acquire 0, .release 0]
  | 1 => [.acquire 1, .release 1]

/-- One schedule for each reachable state of `disjoint`. -/
abbrev disjointSchedules : List (List (Fin 2)) :=
  [[], [0], [1], [0, 0], [0, 1], [1, 1], [0, 0, 1], [0, 1, 1], [0, 0, 1, 1]]

/-- Disjoint locks reach every position vector: the grid bound is tight. -/
theorem disjoint_reachable_card :
    {s : State (Fin 2) (Fin 2) | system.Reach (root disjoint) s}.ncard =
      ((disjoint 0).length + 1) * ((disjoint 1).length + 1) := by
  rw [reachable_ncard_eq (W := disjointSchedules) (by decide)]
  decide

/-- The full AB/AB schedule has length N = 8: the schedule bound is tight. -/
theorem abab_full_schedule :
    ∃ s, system.Path [0, 0, 0, 0, 1, 1, 1, 1] (root abab) s ∧ Final s ∧
      [0, 0, 0, 0, 1, 1, 1, 1].length = ∑ i, (abab i).length := by
  refine ⟨_, run_path (w := [0, 0, 0, 0, 1, 1, 1, 1]) rfl, ?_, by decide⟩
  unfold Final
  decide

/-- The AB/BA deadlock schedule stops at rank 6, two steps below N = 8. -/
theorem abba_deadlock_schedule :
    ∃ s, system.Path [0, 1] (root abba) s ∧ system.Terminal s ∧ rank s = 6 ∧
      [0, 1].length ≤ ∑ i, (abba i).length := by
  refine ⟨_, run_path (w := [0, 1]) rfl, ?_, by decide,
    scheduleLength_le_root (P := abba) (run_path (w := ([0, 1] : List (Fin 2))) rfl)⟩
  rw [terminal_iff]
  decide

end Minerva.Process.Deadlock.BoundExamples

/-- info: 'Minerva.Process.Deadlock.BoundExamples.abba_reachable_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.BoundExamples.abba_reachable_card

/-- info: 'Minerva.Process.Deadlock.BoundExamples.disjoint_reachable_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.BoundExamples.disjoint_reachable_card

/-- info: 'Minerva.Process.Deadlock.BoundExamples.abab_full_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.BoundExamples.abab_full_schedule

/-- info: 'Minerva.Process.Deadlock.BoundExamples.abba_deadlock_schedule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.BoundExamples.abba_deadlock_schedule
