import Minerva.Process.Deadlock.Join

/-!
# Mutex and one-use join exhibits

These finite scripts witness mixed deadlock, release-before-join repair and
the necessity of global join linearity. They do not interpret native spawning,
join handles, errors, panic or Rust source.
-/

namespace Minerva.Process.Deadlock.JoinExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Join

abbrev heldJoin : Fin 2 → List (Op (Fin 1) (Fin 2))
  | 0 => [.acquire 0, .join 1, .release 0]
  | 1 => [.acquire 0, .release 0]

abbrev releasedJoin : Fin 2 → List (Op (Fin 1) (Fin 2))
  | 0 => [.acquire 0, .release 0, .join 1]
  | 1 => [.acquire 0, .release 0]

/-- A single ordered mutex does not prevent joining its blocked acquirer. -/
theorem held_join_deadlocks :
    WF heldJoin ∧ Balanced heldJoin ∧ JoinLinear heldJoin ∧ Ordered (· < ·) heldJoin ∧
      ∃ s, system.Reach (root heldJoin) s ∧ Stuck system Final s ∧
        WaitsFor s 0 1 ∧ WaitsFor s 1 0 := by
  refine ⟨(wf_iff heldJoin).mpr (by decide), by unfold Balanced; decide,
    by decide, (ordered_iff _ heldJoin).mpr (by decide), ?_⟩
  refine ⟨_, (run_path (w := [0]) rfl).reach, ⟨?_, ?_⟩,
    Or.inr ⟨_, rfl, by decide⟩, Or.inl ⟨0, _, rfl, rfl⟩⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-- Consequently the mutex-only ordering premise cannot prove mixed deadlock freedom. -/
theorem ordered_does_not_suffice :
    ¬DeadlockFree system Final (root heldJoin) := by
  obtain ⟨-, -, -, -, s, hs, hstuck, -, -⟩ := held_join_deadlocks
  exact fun h => hstuck.2 (h hs hstuck.1)

private def repairedAfter (schedule : List (Fin 2)) : State (Fin 1) (Fin 2) :=
  (run (root releasedJoin) schedule).getD (root releasedJoin)

/-- Nine checkpoints cover both lock winners and every continuation. -/
private def repairCheckpoint : Fin 9 → State (Fin 1) (Fin 2)
  | 0 => root releasedJoin
  | 1 => repairedAfter [0]
  | 2 => repairedAfter [0, 0]
  | 3 => repairedAfter [1]
  | 4 => repairedAfter [1, 1]
  | 5 => repairedAfter [1, 1, 0]
  | 6 => repairedAfter [1, 1, 0, 0]
  | 7 => repairedAfter [0, 0, 1]
  | 8 => repairedAfter [1, 1, 0, 0, 0]

private theorem finite_state_ext {s t : State (Fin 1) (Fin 2)}
    (hp : ∀ i, s.program i = t.program i) (hh : ∀ l, s.holder l = t.holder l)
    (hj : ∀ i, s.joined i = t.joined i) : s = t := by
  cases s
  cases t
  simp only [State.mk.injEq]
  exact ⟨funext hp, funext hh, funext hj⟩

private theorem checkpoint_step {stage : Fin 9} {i : Fin 2} {t : State (Fin 1) (Fin 2)}
    (h : system.step (repairCheckpoint stage) i t) : ∃ next, t = repairCheckpoint next := by
  fin_cases stage <;> fin_cases i <;>
    simp [system, repairCheckpoint, repairedAfter, run, fire, root, releasedJoin] at h
  all_goals subst t
  all_goals first
    | exact ⟨1, finite_state_ext (by decide) (by decide) (by decide)⟩
    | exact ⟨2, finite_state_ext (by decide) (by decide) (by decide)⟩
    | exact ⟨3, finite_state_ext (by decide) (by decide) (by decide)⟩
    | exact ⟨4, finite_state_ext (by decide) (by decide) (by decide)⟩
    | exact ⟨5, finite_state_ext (by decide) (by decide) (by decide)⟩
    | exact ⟨6, finite_state_ext (by decide) (by decide) (by decide)⟩
    | exact ⟨7, finite_state_ext (by decide) (by decide) (by decide)⟩
    | exact ⟨8, finite_state_ext (by decide) (by decide) (by decide)⟩

private theorem checkpoint_terminal {stage : Fin 9}
    (h : system.Terminal (repairCheckpoint stage)) : Final (repairCheckpoint stage) := by
  rw [terminal_iff] at h
  fin_cases stage
  all_goals first
    | exact absurd (h 0) (by decide)
    | exact absurd (h 1) (by decide)
    | unfold Final; decide

/-- Releasing before join is deadlock free under every admitted interleaving. -/
theorem released_join_deadlockFree : DeadlockFree system Final (root releasedJoin) := by
  intro s hs
  have coverage : ∃ stage, s = repairCheckpoint stage := by
    induction hs with
    | refl => exact ⟨0, rfl⟩
    | tail _ hm ih =>
      obtain ⟨stage, rfl⟩ := ih
      obtain ⟨i, hi⟩ := hm
      exact checkpoint_step hi
  obtain ⟨stage, rfl⟩ := coverage
  exact checkpoint_terminal

theorem released_join_valid :
    WF releasedJoin ∧ Balanced releasedJoin ∧ JoinLinear releasedJoin ∧
      ∃ s, system.Path [0, 0, 1, 1, 0] (root releasedJoin) s ∧
        Final s ∧ s.joined 1 = true ∧ s.holder 0 = none := by
  refine ⟨(wf_iff releasedJoin).mpr (by decide), by unfold Balanced; decide,
    by decide, _, run_path rfl, ?_, rfl, rfl⟩
  unfold Final
  decide

abbrev abba : Fin 2 → List (Op (Fin 2) (Fin 2))
  | 0 => [.acquire 0, .acquire 1, .release 1, .release 0]
  | 1 => [.acquire 1, .acquire 0, .release 0, .release 1]

/-- Mutex-only AB/BA remains a two-thread cycle in the extended language. -/
theorem abba_deadlocks :
    WF abba ∧ Balanced abba ∧ JoinLinear abba ∧
      ∃ s, system.Reach (root abba) s ∧ Stuck system Final s ∧ WaitCycle s := by
  refine ⟨(wf_iff abba).mpr (by decide), by unfold Balanced; decide,
    by decide, ?_⟩
  refine ⟨_, (run_path (w := [0, 1]) rfl).reach, ⟨?_, ?_⟩,
    ⟨0, .tail (.single (Or.inl ⟨1, _, rfl, rfl⟩)) (Or.inl ⟨0, _, rfl, rfl⟩)⟩⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

abbrev reusedJoin : Fin 2 → List (Op (Fin 0) (Fin 2))
  | 0 => []
  | 1 => [.join 0, .join 0]

abbrev sharedJoin : Fin 3 → List (Op (Fin 0) (Fin 3))
  | 0 => []
  | 1 => [.join 0]
  | 2 => [.join 0]

abbrev selfJoin : Fin 1 → List (Op (Fin 0) (Fin 1)) := fun _ => [.join 0]

/-- Self-join waits in this model; no native self-join or panic behavior is asserted. -/
theorem self_join_cycle :
    WF selfJoin ∧ Balanced selfJoin ∧ JoinLinear selfJoin ∧
      Stuck system Final (root selfJoin) ∧ WaitCycle (root selfJoin) := by
  refine ⟨(wf_iff selfJoin).mpr (by decide), by unfold Balanced; decide,
    by decide, ⟨?_, ?_⟩,
    ⟨0, .single (Or.inr ⟨[], rfl, by decide⟩)⟩⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

private theorem no_waits_finished_targets {n : ℕ} (s : State (Fin 0) (Fin n))
    (hdone : ∀ i j rest, s.program i = .join j :: rest → s.program j = []) : ¬WaitCycle s := by
  rintro ⟨i, hi⟩
  obtain ⟨j, hwait, -⟩ := Relation.TransGen.head'_iff.mp hi
  rcases hwait with ⟨l, -⟩ | ⟨rest, hprog, hnot⟩
  · exact Fin.elim0 l
  · exact hnot (hdone i j rest hprog)

/-- Reusing a completion blocks without a wait cycle, so join linearity is necessary. -/
theorem repeated_join_refused :
    WF reusedJoin ∧ Balanced reusedJoin ∧ ¬JoinLinear reusedJoin ∧
      ∃ s, system.Reach (root reusedJoin) s ∧ s.joined 0 = true ∧
        Stuck system Final s ∧ ¬WaitCycle s := by
  refine ⟨(wf_iff reusedJoin).mpr (by decide), by unfold Balanced; decide,
    by decide, ?_⟩
  refine ⟨_, (run_path (w := [1]) rfl).reach, rfl, ⟨?_, ?_⟩, ?_⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide
  · apply no_waits_finished_targets
    intro i j rest h
    fin_cases i <;> fin_cases j <;> simp [root] at h ⊢

/-- Two different consumers are also refused after the first spends the completion. -/
theorem shared_join_refused :
    WF sharedJoin ∧ Balanced sharedJoin ∧ ¬JoinLinear sharedJoin ∧
      ∃ s, system.Reach (root sharedJoin) s ∧ s.joined 0 = true ∧
        Stuck system Final s ∧ ¬WaitCycle s := by
  refine ⟨(wf_iff sharedJoin).mpr (by decide), by unfold Balanced; decide,
    by decide, ?_⟩
  refine ⟨_, (run_path (w := [1]) rfl).reach, rfl, ⟨?_, ?_⟩, ?_⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide
  · apply no_waits_finished_targets
    intro i j rest h
    fin_cases i <;> fin_cases j <;> simp [root] at h ⊢

abbrev bystander : Fin 3 → List (Op (Fin 2) (Fin 3))
  | 0 => [.acquire 0, .join 1, .release 0]
  | 1 => [.acquire 0, .release 0]
  | 2 => [.acquire 1, .release 1]

/-- Independent work continues after a mixed cycle forms, but cannot restore completion. -/
theorem mixed_partial_deadlock :
    WF bystander ∧ Balanced bystander ∧ JoinLinear bystander ∧
      ∃ s, system.Reach (root bystander) s ∧ WaitCycle s ∧ ¬system.Terminal s ∧
        system.interior (fun t => ¬Final t) s := by
  refine ⟨(wf_iff bystander).mpr (by decide), by unfold Balanced; decide,
    by decide, ?_⟩
  have hc : ∀ s, run (root bystander) [0] = some s → WaitCycle s := by
    intro s hs
    cases hs
    exact ⟨0, .tail (.single (Or.inr ⟨_, rfl, by decide⟩)) (Or.inl ⟨0, _, rfl, rfl⟩)⟩
  refine ⟨_, (run_path (w := [0]) rfl).reach, hc _ rfl, ?_, (hc _ rfl).never_final⟩
  rw [terminal_iff]
  decide

end Minerva.Process.Deadlock.JoinExamples

/-- info: 'Minerva.Process.Deadlock.JoinExamples.held_join_deadlocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinExamples.held_join_deadlocks

/-- info: 'Minerva.Process.Deadlock.JoinExamples.ordered_does_not_suffice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinExamples.ordered_does_not_suffice

/-- info: 'Minerva.Process.Deadlock.JoinExamples.released_join_deadlockFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinExamples.released_join_deadlockFree

/-- info: 'Minerva.Process.Deadlock.JoinExamples.released_join_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinExamples.released_join_valid

/-- info: 'Minerva.Process.Deadlock.JoinExamples.abba_deadlocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinExamples.abba_deadlocks

/-- info: 'Minerva.Process.Deadlock.JoinExamples.self_join_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinExamples.self_join_cycle

/-- info: 'Minerva.Process.Deadlock.JoinExamples.repeated_join_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinExamples.repeated_join_refused

/-- info: 'Minerva.Process.Deadlock.JoinExamples.shared_join_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinExamples.shared_join_refused

/-- info: 'Minerva.Process.Deadlock.JoinExamples.mixed_partial_deadlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinExamples.mixed_partial_deadlock
