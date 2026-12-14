import Minerva.Process.Deadlock.Grid
import Minerva.Process.Deadlock.ProjectionExamples

/-!
# Grid exhibits

Pins for `Deadlock.Grid`. Locks and threads are `Fin` indices; a vector is written
`![p, q]`.

* `pin_sink`: for `+B +A -B -A` beside `+A +B -A -B` the grid reaches (1, 1), where no
  thread is enabled: each thread is at an acquire of a lock that the other holds
  (`Grid.sink_iff_cross`).
* `pin_source`: (3, 3) is legal and not reached, and both of its grid predecessors
  (2, 3) and (3, 2) are illegal. A legal vector need not be a state, and the origin
  is not the only vertex with no predecessor.
* `pin_legal_count`: 18 of the 25 vectors are legal; 17 are reached
  (`pin_reached_count`).
* `reacquire_edge`: the empty word beside `+A +A`. At (0, 1) the second thread is not
  enabled, yet its successor (0, 2) is legal: the edge lemma needs `NoReacquire`. The
  exact rule reads the stuck state (`Grid.stuck_iff`).
* `repeat_legal_count`: `+A -A +A -A` twice. Exactly four of the 25 vectors are
  illegal: one for each pair of holding intervals of the one lock.

The reachability verdicts are decided: `decide +kernel` checks a breadth-first
schedule family (`ProjectionExamples.explore`) by `Covers`, and
`Grid.gReach_iff_of_covers` reads it. These are semantic witnesses, not claims about a
Rust source program.
-/

namespace Minerva.Process.Deadlock.GridExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Grid
open Minerva.Process.Deadlock.ProjectionExamples (explore)

/-- `+B +A -B -A` beside `+A +B -A -B`. -/
def pin : Fin 2 → List (Op (Fin 2))
  | 0 => [.acquire 1, .acquire 0, .release 1, .release 0]
  | 1 => [.acquire 0, .acquire 1, .release 0, .release 1]

theorem pin_covers : Covers pin (explore pin 9) := by decide +kernel

theorem pin_wf : WF pin := (wf_iff pin).mpr (by decide)

theorem pin_noReacquire : Reduction.NoReacquire pin := (noReacquire_iff pin).mpr (by decide)

theorem pin_balanced : Balanced pin := by unfold Balanced; decide

/-- The grid reaches (1, 1), and no thread is enabled there: each thread is at an
acquire of a lock that the other holds. -/
theorem pin_sink :
    GReach pin ![1, 1] ∧ (∀ i, ¬Enabled pin ![1, 1] i) ∧
      system.closure (Stuck system Final) (root pin) := by
  have hreach : GReach pin ![1, 1] :=
    (gReach_iff_of_covers pin_covers (by decide)).mpr (by decide +kernel)
  have hsink : ∀ i, ¬Enabled pin ![1, 1] i :=
    (sink_iff_cross pin_wf pin_noReacquire pin_balanced ⟨0, by decide⟩).mpr
      ⟨0, 1, rfl, rfl, by decide, by decide⟩
  exact ⟨hreach, hsink, stuck_iff.mpr ⟨_, hreach, ⟨0, by decide⟩, hsink⟩⟩

/-- (3, 3) is legal and not reached; its two grid predecessors are illegal. -/
theorem pin_source :
    Legal pin ![3, 3] ∧ ¬GReach pin ![3, 3] ∧ ¬Legal pin ![2, 3] ∧ ¬Legal pin ![3, 2] := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  rw [gReach_iff_of_covers pin_covers (by decide)]
  decide +kernel

/-- 18 of the 25 vectors are legal. -/
theorem pin_legal_count :
    ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => Legal pin ![p.1, p.2]).card = 18 := by
  decide +kernel

/-- 17 states are reached. -/
theorem pin_reached_count :
    {s : State (Fin 2) (Fin 2) | system.Reach (root pin) s}.ncard = 17 := by
  rw [reachable_ncard_eq pin_covers]
  decide +kernel

/-! ## The edge lemma needs `NoReacquire` -/

/-- The empty word beside `+A +A`. -/
def twice : Fin 2 → List (Op (Fin 1))
  | 0 => []
  | 1 => [.acquire 0, .acquire 0]

theorem reacquire_edge :
    WF twice ∧ ¬Reduction.NoReacquire twice ∧ Legal twice ![0, 1] ∧ ¬Enabled twice ![0, 1] 1 ∧
      Legal twice ![0, 2] ∧ system.closure (Stuck system Final) (root twice) := by
  have hreach : GReach twice ![0, 1] :=
    (gReach_iff_of_covers (W := explore twice 3) (by decide +kernel) (by decide)).mpr
      (by decide +kernel)
  refine ⟨(wf_iff twice).mpr (by decide), fun h => absurd ((noReacquire_iff twice).mp h) (by decide),
    by decide, by decide, by decide, stuck_iff.mpr ⟨_, hreach, ⟨1, by decide⟩, by decide⟩⟩

/-! ## Repeated holding intervals -/

/-- `+A -A +A -A` twice. -/
abbrev again : Fin 2 → List (Op (Fin 1)) :=
  fun _ => [.acquire 0, .release 0, .acquire 0, .release 0]

/-- Exactly four of the 25 vectors are illegal: one for each pair of holding
intervals. -/
theorem repeat_legal_count :
    ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => Legal again ![p.1, p.2]).card = 21 := by
  decide +kernel

end Minerva.Process.Deadlock.GridExamples

/-- info: 'Minerva.Process.Deadlock.GridExamples.pin_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GridExamples.pin_covers

/-- info: 'Minerva.Process.Deadlock.GridExamples.pin_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GridExamples.pin_wf

/-- info: 'Minerva.Process.Deadlock.GridExamples.pin_noReacquire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GridExamples.pin_noReacquire

/-- info: 'Minerva.Process.Deadlock.GridExamples.pin_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GridExamples.pin_balanced

/-- info: 'Minerva.Process.Deadlock.GridExamples.pin_sink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GridExamples.pin_sink

/-- info: 'Minerva.Process.Deadlock.GridExamples.pin_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GridExamples.pin_source

/-- info: 'Minerva.Process.Deadlock.GridExamples.pin_legal_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GridExamples.pin_legal_count

/-- info: 'Minerva.Process.Deadlock.GridExamples.pin_reached_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GridExamples.pin_reached_count

/-- info: 'Minerva.Process.Deadlock.GridExamples.reacquire_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GridExamples.reacquire_edge

/-- info: 'Minerva.Process.Deadlock.GridExamples.repeat_legal_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GridExamples.repeat_legal_count
