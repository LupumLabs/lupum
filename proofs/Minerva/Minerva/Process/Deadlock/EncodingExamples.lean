import Minerva.Process.Deadlock.EncodingLaws
import Minerva.Process.Deadlock.LockExamples

/-!
# Encoding exhibits

AB/BA and AB/AB as scoped terms, the failure of finished readiness as the
designation, the failure of the correspondence without `WF`, and a rejected
encoding in which `release` is an output prefix. A leaked guard and a system with
no lock show why `encode_not_deadlockFree_finished` needs `Balanced` and a lock. These are semantic witnesses,
not claims about a Rust source program.
-/

namespace Minerva.Process.Deadlock.EncodingExamples

open MinervaOrder.Spine
open Minerva.Process.Scoped (Closure Environment Origin expose)
open Minerva.Process.Deadlock.Encoding
open Minerva.Process.Deadlock.LockExamples (abba abab unowned)

/-- The encoded AB/BA system reaches a stuck state. -/
theorem abba_encoded_stuck :
    Scoped.system.closure (Stuck Scoped.system TokensOnly) (expose (encode abba) Fin.elim0) := by
  obtain ⟨wf, -, s, hs, hstuck, -⟩ := LockExamples.abba_deadlocks
  exact (stuck_encode_iff wf).mp ⟨s, hs, hstuck⟩

/-- The encoded AB/AB system is deadlock free under `TokensOnly` and not under finished
readiness: its final state keeps both tokens. -/
theorem abab_encoded :
    DeadlockFree Scoped.system TokensOnly (expose (encode abab) Fin.elim0) ∧
      ¬DeadlockFree Scoped.system finished (expose (encode abab) Fin.elim0) := by
  have wf : Locks.WF abab := (Locks.wf_iff abab).mpr (by decide)
  have bal : Locks.Balanced abab := by unfold Locks.Balanced; decide
  exact ⟨(deadlockFree_encode_iff wf).mp LockExamples.abab_deadlockFree,
    encode_not_deadlockFree_finished wf bal⟩

/-- Without `WF` the correspondence fails. The roots are related, the lock root is stuck
because the thread does not hold the lock, and the encoded root has a silent release.
No bisimulation relates the roots. -/
theorem unowned_breaks_correspondence :
    Represents lockOrigin unowned (Locks.root unowned) (expose (encode unowned) Fin.elim0) ∧
      Stuck Locks.system Locks.Final (Locks.root unowned) ∧
      ¬Scoped.system.Terminal (expose (encode unowned) Fin.elim0) ∧
      ¬∃ R, Bisimulation (Locks.system.relabel fun _ => ())
        (Scoped.system.relabel fun _ => ()) R ∧
          R (Locks.root unowned) (expose (encode unowned) Fin.elim0) := by
  obtain ⟨-, -, -, hstuck, -⟩ := LockExamples.unowned_release
  have hlive : ¬Scoped.system.Terminal (expose (encode unowned) Fin.elim0) := by
    rw [Scoped.State.terminal_iff]
    decide
  refine ⟨represents_encode unowned, hstuck, hlive, ?_⟩
  rintro ⟨R, hR, hroot⟩
  have := (hR.terminal_iff hroot).mp ((LTS.relabel_terminal_iff _ _ _).mpr hstuck.1)
  exact hlive ((LTS.relabel_terminal_iff _ _ _).mp this)

/-- The rejected encoding: `release l` is an output prefix on `l`. -/
def blockingThread {L : Type*} : {n : ℕ} → (L → Fin n) → List (Locks.Op L) → Scoped.Process n
  | _, _, [] => .zero
  | _, chan, .acquire l :: rest => .input ⟨0⟩ (chan l) (blockingThread (Fin.succ ∘ chan) rest)
  | _, chan, .release l :: rest => .output ⟨1⟩ (chan l) (chan l) (blockingThread chan rest)

/-- One thread takes and returns lock `0` twice. -/
abbrev twice : Fin 1 → List (Locks.Op (Fin 1)) :=
  fun _ => [.acquire 0, .release 0, .acquire 0, .release 0]

/-- `twice` under the rejected encoding. -/
def blockingTwice : Scoped.Process 0 :=
  restrictLocks 1 (.parallel (.output ⟨2⟩ 0 0 .zero) (blockingThread Fin.rev (twice 0)))

/-- The state after the first acquire under the rejected encoding. -/
def blockedAfterAcquire : Scoped.State :=
  ⟨{.output ⟨1⟩ (1 : Fin 2) 1 (blockingThread (Fin.succ ∘ Fin.rev) [.acquire 0, .release 0])
    ((Environment.extend Fin.elim0 ⟨0⟩).extend ⟨0⟩)}, {⟨0⟩}⟩

/-- A release as an output prefix waits for a partner that never comes. `twice` is
deadlock free, and so is its encoding, but the rejected encoding is stuck after one
step. -/
theorem output_release_blocks :
    DeadlockFree Locks.system Locks.Final (Locks.root twice) ∧
      DeadlockFree Scoped.system TokensOnly (expose (encode twice) Fin.elim0) ∧
      Scoped.system.Reach (expose blockingTwice Fin.elim0) blockedAfterAcquire ∧
      Stuck Scoped.system TokensOnly blockedAfterAcquire := by
  have wf : Locks.WF twice := (Locks.wf_iff twice).mpr (by decide)
  have bal : Locks.Balanced twice := by unfold Locks.Balanced; decide
  have ord : Locks.Ordered (· < ·) twice := (Locks.ordered_iff _ twice).mpr (by decide)
  have hdf := Locks.deadlockFree_of_ordered (· < ·) wf bal ord
  refine ⟨hdf, (deadlockFree_encode_iff wf).mp hdf, ?_, ?_⟩
  · refine LTS.Reach.single (a := .communicate ⟨2⟩ ⟨0⟩) ?_
    show Scoped.Step _ _ _
    convert Scoped.Step.communicate ⟨2⟩ ⟨0⟩ (0 : Fin 1) 0 (0 : Fin 1) .zero
      (blockingThread (Fin.succ ∘ Fin.rev) [.release 0, .acquire 0, .release 0])
      (Environment.extend Fin.elim0 ⟨0⟩) (Environment.extend Fin.elim0 ⟨0⟩) ⟨0, {⟨0⟩}⟩ rfl
      using 1
    · simp [blockingTwice, restrictLocks, expose, Scoped.State.merge, Scoped.State.pending,
        blockingThread]
    · simp [blockedAfterAcquire, blockingThread, expose, Scoped.State.merge,
        Scoped.State.pending]
      rfl
  · rw [stuck_iff_blocked]
    refine ⟨by decide, fun h => ?_⟩
    obtain ⟨_, _, _, _, _, heq⟩ := h _ (Multiset.mem_singleton_self _)
    cases heq

/-- One thread takes lock `0` and ends while it holds it: a leaked guard. -/
abbrev leak : Fin 1 → List (Locks.Op (Fin 1)) :=
  fun _ => [.acquire 0]

/-- A leaked guard: the program is `WF` and not `Balanced`. The lock system is deadlock
free, and the encoded system is deadlock free even under finished readiness: the
acquire consumes the only token, so the final state is empty. -/
theorem leaked_guard_reads_finished :
    Locks.WF leak ∧ ¬Locks.Balanced leak ∧
      DeadlockFree Locks.system Locks.Final (Locks.root leak) ∧
      DeadlockFree Scoped.system finished (expose (encode leak) Fin.elim0) := by
  have wf : Locks.WF leak := (Locks.wf_iff leak).mpr (by decide)
  have key : ∀ s, Locks.system.Reach (Locks.root leak) s → Locks.system.Terminal s →
      Locks.Final s ∧ s.holder 0 = some 0 := by
    intro s hs hterm
    obtain ⟨u, hP, hH⟩ := Locks.tracks_of_reach hs 0
    rcases u with _ | ⟨op, u⟩
    · have hprog : s.program 0 = [.acquire 0] := hP.symm
      have hfree : s.holder 0 = none := by
        cases hh : s.holder 0 with
        | none => rfl
        | some j =>
          have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          have := (hH 0).mp hh
          simp [Locks.held] at this
      have hfire := Locks.fire_eq_some_iff.mpr (Or.inl ⟨0, [], hprog, hfree, rfl⟩)
      exact absurd hfire (by rw [(Locks.terminal_iff s).mp hterm 0]; exact nofun)
    · obtain ⟨rfl, hrest⟩ := List.cons.inj hP
      obtain ⟨rfl, hprog⟩ := List.append_eq_nil_iff.mp hrest.symm
      refine ⟨fun i => by rw [Subsingleton.elim i 0]; exact hprog, (hH 0).mpr ?_⟩
      simp [Locks.held, Locks.record]
  refine ⟨wf, by unfold Locks.Balanced; decide, fun s hs hterm => (key s hs hterm).1, ?_⟩
  intro σ hσ hterm
  obtain ⟨s, hs, hr⟩ := (represents_encode leak).reach_back (lockOrigin_injective 1) wf hσ
  have hterm' : Locks.system.Terminal s := by
    have := ((bisimulation (lockOrigin_injective 1) wf).terminal_iff hr).mpr
      ((LTS.relabel_terminal_iff Scoped.system (fun _ => ()) σ).mpr hterm)
    exact (LTS.relabel_terminal_iff Locks.system (fun _ => ()) s).mp this
  obtain ⟨hfinal, hheld⟩ := key s hs hterm'
  refine finished_of_final_held hr hfinal fun l => ?_
  rw [Subsingleton.elim l 0, hheld]
  exact nofun

/-- One thread with an empty program and no lock. -/
abbrev idle : Fin 1 → List (Locks.Op (Fin 0)) :=
  fun _ => []

/-- With no lock, a `WF` and `Balanced` system has an empty final state, and its
encoding is deadlock free under finished readiness. -/
theorem lockless_reads_finished :
    Locks.WF idle ∧ Locks.Balanced idle ∧
      DeadlockFree Scoped.system finished (expose (encode idle) Fin.elim0) := by
  have wf : Locks.WF idle := (Locks.wf_iff idle).mpr (by decide)
  refine ⟨wf, by unfold Locks.Balanced; decide, fun σ hσ _ => ?_⟩
  obtain ⟨s, hs, hr⟩ := (represents_encode idle).reach_back (lockOrigin_injective 0) wf hσ
  obtain ⟨u, hP, -⟩ := Locks.tracks_of_reach hs 0
  have hprog : s.program 0 = [] := (List.append_eq_nil_iff.mp hP.symm).2
  exact finished_of_final_held hr (fun i => by rw [Subsingleton.elim i 0]; exact hprog)
    (fun l => l.elim0)

end Minerva.Process.Deadlock.EncodingExamples

/-- info: 'Minerva.Process.Deadlock.EncodingExamples.abba_encoded_stuck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EncodingExamples.abba_encoded_stuck

/-- info: 'Minerva.Process.Deadlock.EncodingExamples.abab_encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EncodingExamples.abab_encoded

/-- info: 'Minerva.Process.Deadlock.EncodingExamples.unowned_breaks_correspondence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EncodingExamples.unowned_breaks_correspondence

/-- info: 'Minerva.Process.Deadlock.EncodingExamples.output_release_blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EncodingExamples.output_release_blocks

/-- info: 'Minerva.Process.Deadlock.EncodingExamples.leaked_guard_reads_finished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EncodingExamples.leaked_guard_reads_finished

/-- info: 'Minerva.Process.Deadlock.EncodingExamples.lockless_reads_finished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EncodingExamples.lockless_reads_finished
