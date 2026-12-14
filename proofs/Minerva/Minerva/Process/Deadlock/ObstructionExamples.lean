import Minerva.Process.Deadlock.Obstruction
import Minerva.Process.Deadlock.LockExamples

/-!
# Obstruction exhibits

Pins for `Deadlock.Obstruction`. The lock programs come from `LockExamples`:
an AB/BA cycle of exactly two threads, a leaked guard with a waiter, a balanced
free program with neither obstruction, and an unowned release that shows `WF`
cannot be dropped. Two join families are new: two joins on one target, and a
static join cycle in a `JoinLinear` family. Every maximal execution of each
join family is stuck. These are semantic witnesses, not claims about a Rust
source program.
-/

namespace Minerva.Process.Deadlock.ObstructionExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Obstruction

open Minerva.Process.Deadlock.LockExamples

section Locks

open Minerva.Process.Deadlock.Locks

/-- The AB/BA state after both first acquires. -/
abbrev abbaWait : State (Fin 2) (Fin 2) :=
  (run (root abba) [0, 1]).getD (root abba)

/-- AB/BA: a wait-for cycle of exactly two threads, no leak-wait, and no final state
after it. -/
theorem abba_two_cycle :
    system.Reach (root abba) abbaWait ∧ Stuck system Final abbaWait ∧
      WaitsFor abbaWait 0 1 ∧ WaitsFor abbaWait 1 0 ∧
      ¬WaitsFor abbaWait 0 0 ∧ ¬WaitsFor abbaWait 1 1 ∧ ¬LeakWait abbaWait ∧
      system.interior (fun t => ¬Final t) abbaWait := by
  have hc : WaitCycle abbaWait := ⟨0, .tail (.single ⟨1, _, rfl, rfl⟩) ⟨0, _, rfl, rfl⟩⟩
  refine ⟨(run_path (w := [0, 1]) rfl).reach, ⟨?_, ?_⟩, ⟨1, _, rfl, rfl⟩, ⟨0, _, rfl, rfl⟩,
    by decide, by decide, by decide, hc.never_final⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-- The leaked-guard state: thread `0` has finished with `a`; thread `1` waits on `a`. -/
abbrev leakedWait : State (Fin 1) (Fin 2) :=
  (run (root leaked) [0]).getD (root leaked)

/-- A leaked guard with a waiter: a stuck leak-wait with no wait-for cycle. Balance
fails, so `deadlockFree_iff_no_waitCycle` does not apply; the leak half decides. -/
theorem leaked_leakWait :
    WF leaked ∧ ¬Balanced leaked ∧ system.Reach (root leaked) leakedWait ∧
      LeakWait leakedWait ∧ Stuck system Final leakedWait ∧ ¬WaitCycle leakedWait ∧
      ¬DeadlockFree system Final (root leaked) := by
  have hreach : system.Reach (root leaked) leakedWait := (run_path (w := [0]) rfl).reach
  have hw : LeakWait leakedWait := ⟨1, 0, ⟨0, _, rfl, rfl⟩, rfl⟩
  refine ⟨(wf_iff leaked).mpr (by decide), by unfold Balanced; decide, hreach, hw,
    ⟨?_, hw.not_final⟩, ?_, fun h => no_leakWait_of_deadlockFree h hreach hw⟩
  · rw [terminal_iff]
    decide
  · rintro ⟨j, hj⟩
    obtain ⟨k, -, l, r, -, hl⟩ := Relation.TransGen.tail'_iff.mp hj
    obtain ⟨z, ⟨l', r', hprog, -⟩, -⟩ := Relation.TransGen.head'_iff.mp hj
    have hj0 : j = 0 := by
      fin_cases l
      exact (Option.some.inj hl).symm
    subst hj0
    cases hprog

/-- AB/AB is balanced and deadlock free, so no reachable state has either obstruction. -/
theorem abab_no_obstruction :
    system.interior (fun t => ¬WaitCycle t ∧ ¬LeakWait t) (root abab) :=
  (deadlockFree_iff_no_obstruction ((wf_iff abab).mpr (by decide))).mp abab_deadlockFree

/-- `WF` cannot be dropped: an unowned release is stuck at the root with neither
obstruction. -/
theorem unowned_needs_wf :
    ¬WF unowned ∧ Stuck system Final (root unowned) ∧ ¬WaitCycle (root unowned) ∧
      ¬LeakWait (root unowned) := by
  obtain ⟨hwf, -, -, hstuck, hc⟩ := unowned_release
  exact ⟨hwf, hstuck, hc, by decide⟩

end Locks

section Joins

open Minerva.Process.Deadlock.Join

/-- Threads `0` and `1` both join thread `2`, which has no work. -/
abbrev sharedTarget : Fin 3 → List (Op (Fin 1) (Fin 3))
  | 0 => [.join 2]
  | 1 => [.join 2]
  | 2 => []

/-- Threads `0` and `1` join each other. -/
abbrev joinLoop : Fin 2 → List (Op (Fin 1) (Fin 2))
  | 0 => [.join 1]
  | 1 => [.join 0]

/-- A shared target: every maximal execution is stuck, and the first join already
reaches a stuck state. -/
theorem sharedTarget_stuck :
    ¬JoinLinear sharedTarget ∧ MaximalStuck system Final (root sharedTarget) ∧
      ∃ s, system.Reach (root sharedTarget) s ∧ Stuck system Final s := by
  have hlin : ¬JoinLinear sharedTarget := by decide
  refine ⟨hlin, shared_target_stuck hlin, _, (run_path (w := [0]) rfl).reach, ⟨?_, ?_⟩⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-- A static join cycle in a `JoinLinear` family: every maximal execution is stuck, and
the root is already stuck. -/
theorem joinLoop_stuck :
    JoinLinear joinLoop ∧ JoinCycle joinLoop ∧ MaximalStuck system Final (root joinLoop) ∧
      Stuck system Final (root joinLoop) := by
  have hcyc : JoinCycle joinLoop :=
    ⟨0, Relation.TransGen.tail (b := 1) (.single (by simp [JoinEdge])) (by simp [JoinEdge])⟩
  refine ⟨by decide, hcyc, static_join_cycle_stuck hcyc, ⟨?_, ?_⟩⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

end Joins

end Minerva.Process.Deadlock.ObstructionExamples

/-- info: 'Minerva.Process.Deadlock.ObstructionExamples.abba_two_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ObstructionExamples.abba_two_cycle

/-- info: 'Minerva.Process.Deadlock.ObstructionExamples.leaked_leakWait' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ObstructionExamples.leaked_leakWait

/-- info: 'Minerva.Process.Deadlock.ObstructionExamples.abab_no_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ObstructionExamples.abab_no_obstruction

/-- info: 'Minerva.Process.Deadlock.ObstructionExamples.unowned_needs_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ObstructionExamples.unowned_needs_wf

/-- info: 'Minerva.Process.Deadlock.ObstructionExamples.sharedTarget_stuck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ObstructionExamples.sharedTarget_stuck

/-- info: 'Minerva.Process.Deadlock.ObstructionExamples.joinLoop_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ObstructionExamples.joinLoop_stuck
