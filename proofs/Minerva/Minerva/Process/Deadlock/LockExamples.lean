import Minerva.Process.Deadlock.Locks

/-!
# Lock system exhibits

Small systems for each case of `Deadlock.Locks`. Locks and threads are `Fin`
indices; lock `0` is `a` and lock `1` is `b`. Each state is the result of an
explicit schedule. These are semantic witnesses, not claims about a Rust source
program.
-/

namespace Minerva.Process.Deadlock.LockExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks

/-- Thread `0` takes `a` then `b`; thread `1` takes `b` then `a`. -/
abbrev abba : Fin 2 → List (Op (Fin 2))
  | 0 => [.acquire 0, .acquire 1, .release 1, .release 0]
  | 1 => [.acquire 1, .acquire 0, .release 0, .release 1]

/-- Both threads take `a` then `b`. -/
abbrev abab : Fin 2 → List (Op (Fin 2)) :=
  fun _ => [.acquire 0, .acquire 1, .release 1, .release 0]

/-- One thread takes `a` twice. -/
abbrev reacquire : Fin 1 → List (Op (Fin 1)) :=
  fun _ => [.acquire 0, .acquire 0, .release 0]

/-- Thread `0` ends while it holds `a`; thread `1` takes and returns `a`. -/
abbrev leaked : Fin 2 → List (Op (Fin 1))
  | 0 => [.acquire 0]
  | 1 => [.acquire 0, .release 0]

/-- A thread returns a lock that it does not hold. -/
abbrev unowned : Fin 1 → List (Op (Fin 1)) :=
  fun _ => [.release 0]

/-- The AB/BA pair and a third thread on its own lock `2`. -/
abbrev bystander : Fin 3 → List (Op (Fin 3))
  | 0 => [.acquire 0, .acquire 1, .release 1, .release 0]
  | 1 => [.acquire 1, .acquire 0, .release 0, .release 1]
  | 2 => [.acquire 2, .release 2]

/-- AB/BA reaches a stuck state with a wait-for cycle of length two. -/
theorem abba_deadlocks :
    WF abba ∧ Balanced abba ∧
      ∃ s, system.Reach (root abba) s ∧ Stuck system Final s ∧
        WaitsFor s 0 1 ∧ WaitsFor s 1 0 := by
  refine ⟨(wf_iff abba).mpr (by decide), by unfold Balanced; decide, ?_⟩
  refine ⟨_, (run_path (w := [0, 1]) rfl).reach, ⟨?_, ?_⟩, ⟨1, _, rfl, rfl⟩, ⟨0, _, rfl, rfl⟩⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-- AB/AB is deadlock free by the lock order law. -/
theorem abab_deadlockFree : DeadlockFree system Final (root abab) :=
  deadlockFree_of_ordered (· < ·) ((wf_iff abab).mpr (by decide))
    (by unfold Balanced; decide) ((ordered_iff _ abab).mpr (by decide))

/-- A re-acquire of a held lock is a wait-for cycle of length one. -/
theorem reacquire_self_cycle :
    WF reacquire ∧ Balanced reacquire ∧
      ∃ s, system.Reach (root reacquire) s ∧ Stuck system Final s ∧ WaitsFor s 0 0 := by
  refine ⟨(wf_iff reacquire).mpr (by decide), by unfold Balanced; decide, ?_⟩
  refine ⟨_, (run_path (w := [0]) rfl).reach, ⟨?_, ?_⟩, ⟨0, _, rfl, rfl⟩⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-- A leaked guard: `WF` and `Ordered` programs, not `Balanced`, reach a stuck state with
no wait-for cycle. -/
theorem leaked_guard :
    WF leaked ∧ Ordered (· < ·) leaked ∧ ¬Balanced leaked ∧
      ∃ s, system.Reach (root leaked) s ∧ Stuck system Final s ∧ ¬WaitCycle s := by
  refine ⟨(wf_iff leaked).mpr (by decide), (ordered_iff _ leaked).mpr (by decide),
    by unfold Balanced; decide, ?_⟩
  refine ⟨_, (run_path (w := [0]) rfl).reach, ⟨?_, ?_⟩, ?_⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide
  · rintro ⟨j, hj⟩
    obtain ⟨k, -, l, r, -, hl⟩ := Relation.TransGen.tail'_iff.mp hj
    obtain ⟨z, ⟨l', r', hprog, -⟩, -⟩ := Relation.TransGen.head'_iff.mp hj
    have hj0 : j = 0 := by
      fin_cases l
      exact (Option.some.inj hl).symm
    subst hj0
    cases hprog

/-- An unowned release: `Balanced` and `Ordered` programs, not `WF`, are stuck at the root
with no wait-for cycle. -/
theorem unowned_release :
    ¬WF unowned ∧ Balanced unowned ∧ Ordered (· < ·) unowned ∧
      Stuck system Final (root unowned) ∧ ¬WaitCycle (root unowned) := by
  refine ⟨fun h => absurd ((wf_iff unowned).mp h 0) (by decide), by unfold Balanced; decide,
    (ordered_iff _ unowned).mpr (by decide), ⟨?_, ?_⟩, ?_⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide
  · rintro ⟨j, hj⟩
    obtain ⟨z, ⟨l, r, hprog, -⟩, -⟩ := Relation.TransGen.head'_iff.mp hj
    cases hprog

/-- A partial deadlock: threads `0` and `1` form a wait-for cycle, thread `2` can still
step, and no reachable state is final. -/
theorem bystander_partial_deadlock :
    WF bystander ∧ Balanced bystander ∧
      ∃ s, system.Reach (root bystander) s ∧ WaitCycle s ∧ ¬system.Terminal s ∧
        system.interior (fun t => ¬Final t) s := by
  refine ⟨(wf_iff bystander).mpr (by decide), by unfold Balanced; decide, ?_⟩
  have hc : ∀ s, run (root bystander) [0, 1] = some s → WaitCycle s := by
    intro s hs
    cases hs
    exact ⟨0, .tail (.single ⟨1, _, rfl, rfl⟩) ⟨0, _, rfl, rfl⟩⟩
  refine ⟨_, (run_path (w := [0, 1]) rfl).reach, hc _ rfl, ?_, (hc _ rfl).never_final⟩
  rw [terminal_iff]
  decide

end Minerva.Process.Deadlock.LockExamples

/-- info: 'Minerva.Process.Deadlock.LockExamples.abba_deadlocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.LockExamples.abba_deadlocks

/-- info: 'Minerva.Process.Deadlock.LockExamples.abab_deadlockFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.LockExamples.abab_deadlockFree

/-- info: 'Minerva.Process.Deadlock.LockExamples.reacquire_self_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.LockExamples.reacquire_self_cycle

/-- info: 'Minerva.Process.Deadlock.LockExamples.leaked_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.LockExamples.leaked_guard

/-- info: 'Minerva.Process.Deadlock.LockExamples.unowned_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.LockExamples.unowned_release

/-- info: 'Minerva.Process.Deadlock.LockExamples.bystander_partial_deadlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.LockExamples.bystander_partial_deadlock
