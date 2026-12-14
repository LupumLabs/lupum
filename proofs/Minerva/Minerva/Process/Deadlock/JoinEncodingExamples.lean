import Minerva.Process.Deadlock.JoinEncodingLaws
import Minerva.Process.Deadlock.JoinExamples

/-!
# Mixed-script encoding exhibits

These model witnesses check completion exposure and consumption, mixed deadlock,
all-path repair, duplicate consumers and the valid-release boundary. They do not
interpret native spawning, join handles, panic or unwinding.
-/

namespace Minerva.Process.Deadlock.JoinEncodingExamples

open MinervaOrder.Spine
open Minerva.Process.Scoped (Closure Environment Origin expose)
open Minerva.Process.Deadlock.Encoding (TokensOnly parallelAll restrictLocks)
open Minerva.Process.Deadlock.JoinEncoding

/-- An initially completed thread and one joining consumer. -/
abbrev oneJoin : Fin 2 → List (Join.Op (Fin 0) (Fin 2))
  | 0 => []
  | 1 => [.join 0]

private def twoNames : Environment 2 :=
  (Environment.extend Fin.elim0 ⟨0⟩).extend ⟨1⟩

/-- The consumer's completion is exposed by the same step that consumes its target. -/
def oneJoinAfter : Scoped.State :=
  ⟨{.output ⟨3 * Nat.pair 1 1 + 2⟩ (1 : Fin 3) 1 .zero (twoNames.extend ⟨0⟩)},
    {⟨0⟩, ⟨1⟩}⟩

theorem one_join_step :
    Scoped.system.step (expose (encode oneJoin) Fin.elim0)
      (.communicate ⟨2⟩ ⟨Nat.pair 1 0⟩) oneJoinAfter := by
  have range : List.finRange 2 = [0, 1] := by decide
  show Scoped.Step _ _ _
  convert Scoped.Step.communicate ⟨2⟩ ⟨Nat.pair 1 0⟩ (1 : Fin 2) 1 (1 : Fin 2) .zero
    (thread (Fin.succ ∘ (channel (k := 0) (m := 2))) (1 : Fin 2) 1 1 [])
    twoNames twoNames ⟨0, {⟨0⟩, ⟨1⟩}⟩ rfl using 1
  · simp [encode, oneJoin, restrictLocks, parallelAll, thread, channel, resourceSlot, range,
      expose, Scoped.State.merge, Scoped.State.pending, twoNames]
    all_goals rfl
  · simp [oneJoinAfter, thread, channel, resourceSlot, expose, Scoped.State.merge,
      Scoped.State.pending]
    rfl

/-- No administration remains: one unspent completion is final and terminal. -/
theorem one_join_completion :
    TokensOnly oneJoinAfter ∧ Scoped.system.Terminal oneJoinAfter ∧
      oneJoinAfter.active.card = 1 ∧ oneJoinAfter.readiness = .blocked := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro c hc
    have heq : c = .output ⟨3 * Nat.pair 1 1 + 2⟩ (1 : Fin 3) 1 .zero
        (twoNames.extend ⟨0⟩) := Multiset.mem_singleton.mp hc
    subst c
    exact ⟨3, _, _, _, _, rfl⟩
  · rw [Scoped.State.terminal_iff]
    decide
  · decide

/-- Empty threads retain their completions alongside the free mutex token. -/
abbrev idle : Fin 2 → List (Join.Op (Fin 1) (Fin 2)) := fun _ => []

theorem idle_inventory :
    (expose (encode idle) Fin.elim0).active.card = 3 ∧
      (expose (encode idle) Fin.elim0).readiness = .blocked := by
  constructor <;> decide

/-- With no threads or mutexes the encoded root is empty. -/
abbrev vacant : Fin 0 → List (Join.Op (Fin 0) (Fin 0)) := Fin.elim0

theorem vacant_finished :
    (expose (encode vacant) Fin.elim0).active = 0 ∧
      (expose (encode vacant) Fin.elim0).readiness = .finished := by
  exact ⟨rfl, rfl⟩

/-- A mutex and thread with the same local index still have different channels. -/
abbrev aliasTrap : Fin 1 → List (Join.Op (Fin 1) (Fin 1)) := fun _ => [.join 0]

theorem mutex_token_cannot_complete_join :
    resourceOrigin (.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) ≠
      resourceOrigin (.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1) ∧
      (expose (encode aliasTrap) Fin.elim0).readiness = .blocked := by
  constructor <;> decide

/-- Two unfinished threads each wait for the other's completion. -/
abbrev mutualJoin : Fin 2 → List (Join.Op (Fin 0) (Fin 2))
  | 0 => [.join 1]
  | 1 => [.join 0]

private def prematureCompletion : Join.State (Fin 0) (Fin 2) :=
  ⟨(fun | 0 => [] | 1 => [.join 0]), Fin.elim0, (fun | 0 => false | 1 => true)⟩

/-- Prefix accounting alone admits a consumed completion for an unfinished target. -/
theorem completion_lifetime_is_independent :
    Join.WF mutualJoin ∧ Join.Balanced mutualJoin ∧ Join.JoinLinear mutualJoin ∧
      Join.Tracks mutualJoin prematureCompletion ∧
      ¬Join.JoinedFinished prematureCompletion := by
  refine ⟨(Join.wf_iff mutualJoin).mpr (by decide), by unfold Join.Balanced; decide,
    by decide, ?_, ?_⟩
  · constructor
    · intro i
      fin_cases i
      · exact ⟨[.join 1], rfl, fun l => l.elim0⟩
      · exact ⟨[], rfl, fun l => l.elim0⟩
    · intro j
      fin_cases j
      · simp only [prematureCompletion, Bool.false_eq_true, false_iff]
        rintro ⟨i, u, hP, hmem⟩
        fin_cases i
        · have hu : u = [.join 1] := by simpa [mutualJoin] using hP.symm
          simp [hu] at hmem
        · have hu : u = [] := by simpa [mutualJoin] using hP.symm
          simp [hu] at hmem
      · exact ⟨fun _ => ⟨0, [.join 1], rfl, by simp⟩, fun _ => rfl⟩
  · intro h
    exact absurd (h 1 rfl) (by decide)

/-- Holding a mutex while joining its blocked acquirer reaches encoded deadlock. -/
theorem held_join_encoded_stuck :
    Scoped.system.closure (Stuck Scoped.system TokensOnly)
      (expose (encode JoinExamples.heldJoin) Fin.elim0) := by
  obtain ⟨wf, -, -, -, s, hs, hstuck, -, -⟩ := JoinExamples.held_join_deadlocks
  exact (stuck_encode_iff wf).mp ⟨s, hs, hstuck⟩

/-- Releasing the guard before joining is safe across every encoded interleaving. -/
theorem released_join_encoded_deadlockFree :
    DeadlockFree Scoped.system TokensOnly
      (expose (encode JoinExamples.releasedJoin) Fin.elim0) := by
  exact (deadlockFree_encode_iff JoinExamples.released_join_valid.1).mp
    JoinExamples.released_join_deadlockFree

/-- Correspondence preserves refusal of a repeated join without join linearity. -/
theorem repeated_join_encoded_refused :
    ¬Join.JoinLinear JoinExamples.reusedJoin ∧
      Scoped.system.closure (Stuck Scoped.system TokensOnly)
        (expose (encode JoinExamples.reusedJoin) Fin.elim0) := by
  obtain ⟨wf, -, hlin, s, hs, -, hstuck, -⟩ := JoinExamples.repeated_join_refused
  exact ⟨hlin, (stuck_encode_iff wf).mp ⟨s, hs, hstuck⟩⟩

/-- Two consumers cannot both spend one completion in the encoded process. -/
theorem shared_join_encoded_refused :
    ¬Join.JoinLinear JoinExamples.sharedJoin ∧
      Scoped.system.closure (Stuck Scoped.system TokensOnly)
        (expose (encode JoinExamples.sharedJoin) Fin.elim0) := by
  obtain ⟨wf, -, hlin, s, hs, -, hstuck, -⟩ := JoinExamples.shared_join_refused
  exact ⟨hlin, (stuck_encode_iff wf).mp ⟨s, hs, hstuck⟩⟩

/-- A release with no preceding acquisition is not behaviorally admitted. -/
abbrev unownedRelease : Fin 1 → List (Join.Op (Fin 1) (Fin 1)) := fun _ => [.release 0]

/-- An invalid release can reduce in the syntax while its model is stuck. -/
theorem unowned_release_breaks_correspondence :
    Represents resourceOrigin unownedRelease (Join.root unownedRelease)
        (expose (encode unownedRelease) Fin.elim0) ∧
      Stuck Join.system Join.Final (Join.root unownedRelease) ∧
      ¬Scoped.system.Terminal (expose (encode unownedRelease) Fin.elim0) ∧
      ¬∃ R, Bisimulation (Join.system.relabel fun _ => ())
        (Scoped.system.relabel fun _ => ()) R ∧
          R (Join.root unownedRelease) (expose (encode unownedRelease) Fin.elim0) := by
  have hstuck : Stuck Join.system Join.Final (Join.root unownedRelease) := by
    refine ⟨?_, ?_⟩
    · rw [Join.terminal_iff]
      decide
    · unfold Join.Final
      decide
  have hlive : ¬Scoped.system.Terminal (expose (encode unownedRelease) Fin.elim0) := by
    rw [Scoped.State.terminal_iff]
    decide
  refine ⟨represents_encode unownedRelease, hstuck, hlive, ?_⟩
  rintro ⟨R, hR, hroot⟩
  have := (hR.terminal_iff hroot).mp ((LTS.relabel_terminal_iff _ _ _).mpr hstuck.1)
  exact hlive ((LTS.relabel_terminal_iff _ _ _).mp this)

end Minerva.Process.Deadlock.JoinEncodingExamples

/-- info: 'Minerva.Process.Deadlock.JoinEncodingExamples.one_join_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncodingExamples.one_join_step

/-- info: 'Minerva.Process.Deadlock.JoinEncodingExamples.one_join_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncodingExamples.one_join_completion

/-- info: 'Minerva.Process.Deadlock.JoinEncodingExamples.idle_inventory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncodingExamples.idle_inventory

/-- info: 'Minerva.Process.Deadlock.JoinEncodingExamples.vacant_finished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncodingExamples.vacant_finished

/-- info: 'Minerva.Process.Deadlock.JoinEncodingExamples.mutex_token_cannot_complete_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncodingExamples.mutex_token_cannot_complete_join

/-- info: 'Minerva.Process.Deadlock.JoinEncodingExamples.completion_lifetime_is_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncodingExamples.completion_lifetime_is_independent

/-- info: 'Minerva.Process.Deadlock.JoinEncodingExamples.held_join_encoded_stuck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncodingExamples.held_join_encoded_stuck

/-- info: 'Minerva.Process.Deadlock.JoinEncodingExamples.released_join_encoded_deadlockFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncodingExamples.released_join_encoded_deadlockFree

/-- info: 'Minerva.Process.Deadlock.JoinEncodingExamples.repeated_join_encoded_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncodingExamples.repeated_join_encoded_refused

/-- info: 'Minerva.Process.Deadlock.JoinEncodingExamples.shared_join_encoded_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncodingExamples.shared_join_encoded_refused

/-- info: 'Minerva.Process.Deadlock.JoinEncodingExamples.unowned_release_breaks_correspondence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinEncodingExamples.unowned_release_breaks_correspondence
