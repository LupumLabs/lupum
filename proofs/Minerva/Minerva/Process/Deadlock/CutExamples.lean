import Minerva.Process.Deadlock.Cut

/-!
# Cut law exhibits

THEOREM. The rows of the golden lock skeleton that the adapter tests use, decided under
`Deadlock.Cut`.

Setting. `golden` is the thread table of `minerva/tests/fixtures/static_locks.skeleton.json`,
in its order. Lock `0` is `A`, lock `1` is `B`, lock `2` is `C`. Each scenario selects
threads as the adapter test `scenario` does (`minerva/src/kripke_fixtures/locks/tests.rs`).
Each state is the result of an explicit schedule. The pins are decided by kernel
`decide`.

This module owns:
* `golden_cut`: only `reenter` is cut, after its second acquire of `A`, and the cut
  drops two operations.
* `ab_ba_stuck`: no cut, and a stuck state with the two-thread cycle.
* `ab_ab_free`: no cut, and the cut program is deadlock free.
* `reenter_cut`: the original program is not `WF`, its cut is `WF`, and the stuck state
  after one step has the thread at its cut point, in a cycle of length one.
* `forget_early_leak`: the balance premise of `stuck_waitCycle_cut` is necessary.
* `bystander_stuck`: the bystander finishes, and the cycle remains after four steps.
* `cutThread_waits_elsewhere`: a cut thread stuck before its cut point waits for
  another thread and not for itself.

Non-claims. These are semantic witnesses about the lock model. They make no claim about
horatio, the skeleton reader, or a Rust source program.

Placement. Pins for `Minerva.Process.Deadlock.Cut`.
-/

namespace Minerva.Process.Deadlock.CutExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Cut

/-- The eight threads of the golden skeleton: `ab`, `ba`, `c_only`, `reenter`,
`forget_a`, `early`, `through_local`, `moved`. -/
abbrev golden : Fin 8 → List (Op (Fin 3))
  | 0 => [.acquire 0, .acquire 1, .release 1, .release 0]
  | 1 => [.acquire 1, .acquire 0, .release 0, .release 1]
  | 2 => [.acquire 2, .release 2]
  | 3 => [.acquire 0, .acquire 0, .release 0, .release 0]
  | 4 => [.acquire 0]
  | 5 => [.acquire 0, .release 0]
  | 6 => [.acquire 1, .release 1]
  | 7 => [.acquire 2, .release 2]

/-- Only `reenter` is cut. Its cut keeps two operations and drops two. -/
theorem golden_cut :
    (∀ i, i ≠ 3 → cut golden i = golden i) ∧ cut golden 3 = [.acquire 0, .acquire 0] ∧
      (golden 3).length - (cut golden 3).length = 2 := by
  decide

/-- The scenario `ab`, `ba`. -/
abbrev abba : Fin 2 → List (Op (Fin 3))
  | 0 => golden 0
  | 1 => golden 1

/-- The scenario `ab`, `ab`. -/
abbrev abab : Fin 2 → List (Op (Fin 3)) :=
  fun _ => golden 0

/-- The scenario `reenter`. -/
abbrev reenter : Fin 1 → List (Op (Fin 3)) :=
  fun _ => golden 3

/-- The scenario `forget_a`, `early`. -/
abbrev forgetEarly : Fin 2 → List (Op (Fin 3))
  | 0 => golden 4
  | 1 => golden 5

/-- The scenario `ab`, `ba`, `c_only`. -/
abbrev bystander : Fin 3 → List (Op (Fin 3))
  | 0 => golden 0
  | 1 => golden 1
  | 2 => golden 2

/-- `ab`, `ba`: no cut; after `ab` takes `A` and `ba` takes `B`, a stuck state with the
two-thread cycle. The cut program is not deadlock free. -/
theorem ab_ba_stuck :
    cut abba = abba ∧ WF (cut abba) ∧
      (∃ s, system.Reach (root abba) s ∧ Stuck system Final s ∧
        WaitsFor s 0 1 ∧ WaitsFor s 1 0) ∧
      ¬DeadlockFree system Final (root (cut abba)) := by
  refine ⟨by decide, (wf_iff _).mpr (by decide),
    ⟨_, (run_path (w := [0, 1]) rfl).reach, ⟨?_, ?_⟩, ⟨1, _, rfl, rfl⟩, ⟨0, _, rfl, rfl⟩⟩,
    fun h => ?_⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide
  · have := deadlockFree_cut_iff.mpr h (run_path (s := root abba) (w := [0, 1]) rfl).reach
      ((terminal_iff _).mpr (by decide))
    revert this
    unfold Final
    decide

/-- `ab`, `ab`: no cut, and the cut program is deadlock free by the lock order law. -/
theorem ab_ab_free : cut abab = abab ∧ DeadlockFree system Final (root (cut abab)) :=
  ⟨by decide, deadlockFree_cut_iff.mp (deadlockFree_of_ordered (· < ·)
    ((wf_iff abab).mpr (by decide)) (by unfold Balanced; decide)
    ((ordered_iff _ abab).mpr (by decide)))⟩

/-- `reenter`: the program is not `WF` under the set reading, and its cut is. After the
first acquire the thread is at its cut point and waits for itself. -/
theorem reenter_cut :
    ¬WF reenter ∧ WF (cut reenter) ∧ cut reenter 0 = [.acquire 0, .acquire 0] ∧
      ∃ s, system.Reach (root reenter) s ∧ Stuck system Final s ∧
        (trunc s).program 0 = [.acquire 0] ∧ WaitsFor (trunc s) 0 0 ∧ WaitCycle s := by
  have hwf : WF (cut reenter) := (wf_iff _).mpr (by decide)
  have hs := (run_path (s := root reenter) (w := [0]) rfl).reach
  have hstuck : Stuck system Final
      (⟨Function.update (root reenter).program 0 [.acquire 0, .release 0, .release 0],
        Function.update (root reenter).holder 0 (some 0)⟩ : State (Fin 3) (Fin 1)) := by
    refine ⟨(terminal_iff _).mpr (by decide), ?_⟩
    unfold Final
    decide
  refine ⟨by rw [wf_iff]; decide, hwf, by decide, _, hs, hstuck, by decide,
    (cutPoint_selfWait hs (i := 0) (l := 0) (by decide) (by decide)).2.2.1,
    (stuck_waitCycle_cut hwf (by decide) hs hstuck).1⟩

/-- `forget_a`, `early`: no cut and `WF`, but a finished thread keeps `A`. The balance
premise fails, and the stuck state has no wait-for cycle. -/
theorem forget_early_leak :
    cut forgetEarly = forgetEarly ∧ WF (cut forgetEarly) ∧
      ¬(∀ i, cut forgetEarly i = forgetEarly i → held (forgetEarly i) = ∅) ∧
      ∃ s, system.Reach (root forgetEarly) s ∧ Stuck system Final s ∧ ¬WaitCycle s := by
  refine ⟨by decide, (wf_iff _).mpr (by decide), by decide, ?_⟩
  refine ⟨_, (run_path (s := root forgetEarly) (w := [0]) rfl).reach,
    ⟨(terminal_iff _).mpr (by decide), by unfold Final; decide⟩, ?_⟩
  rintro ⟨j, hj⟩
  obtain ⟨k, -, l, r, -, hl⟩ := Relation.TransGen.tail'_iff.mp hj
  obtain ⟨z, ⟨l', r', hprog, -⟩, -⟩ := Relation.TransGen.head'_iff.mp hj
  fin_cases j
  · cases hprog
  · fin_cases l <;> cases hl

/-- `ab`, `ba`, `c_only`: no cut. The bystander runs and finishes, then `ab` and `ba`
close the cycle: a stuck state after four steps. -/
theorem bystander_stuck :
    cut bystander = bystander ∧
      ∃ s, system.Reach (root bystander) s ∧ Stuck system Final s ∧ s.program 2 = [] ∧
        WaitsFor s 0 1 ∧ WaitsFor s 1 0 := by
  refine ⟨by decide, _, (run_path (s := root bystander) (w := [2, 2, 0, 1]) rfl).reach,
    ⟨(terminal_iff _).mpr (by decide), by unfold Final; decide⟩, rfl,
    ⟨1, _, rfl, rfl⟩, ⟨0, _, rfl, rfl⟩⟩

/-- Thread `0` takes `b`, `a`, then `a` again, and its cut drops the last release.
Thread `1` takes `a` then `b`. -/
abbrev early : Fin 2 → List (Op (Fin 2))
  | 0 => [.acquire 1, .acquire 0, .acquire 0, .release 0]
  | 1 => [.acquire 0, .acquire 1]

/-- A cut thread stuck before its cut point: after thread `1` takes `a` and thread `0`
takes `b`, thread `0` waits for thread `1`, not for itself. -/
theorem cutThread_waits_elsewhere :
    cut early 0 ≠ early 0 ∧
      ∃ s, system.Reach (root early) s ∧ Stuck system Final s ∧
        WaitsFor s 0 1 ∧ ¬WaitsFor s 0 0 := by
  refine ⟨by decide, _, (run_path (w := [1, 0]) rfl).reach, ⟨?_, ?_⟩, ⟨0, _, rfl, rfl⟩, ?_⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide
  · rintro ⟨l, r, hp, hl⟩
    cases hp
    exact absurd hl (by decide)

end Minerva.Process.Deadlock.CutExamples

/-- info: 'Minerva.Process.Deadlock.CutExamples.golden_cut' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CutExamples.golden_cut

/-- info: 'Minerva.Process.Deadlock.CutExamples.ab_ba_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CutExamples.ab_ba_stuck

/-- info: 'Minerva.Process.Deadlock.CutExamples.ab_ab_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CutExamples.ab_ab_free

/-- info: 'Minerva.Process.Deadlock.CutExamples.reenter_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CutExamples.reenter_cut

/-- info: 'Minerva.Process.Deadlock.CutExamples.forget_early_leak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CutExamples.forget_early_leak

/-- info: 'Minerva.Process.Deadlock.CutExamples.bystander_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CutExamples.bystander_stuck

/-- info: 'Minerva.Process.Deadlock.CutExamples.cutThread_waits_elsewhere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CutExamples.cutThread_waits_elsewhere
