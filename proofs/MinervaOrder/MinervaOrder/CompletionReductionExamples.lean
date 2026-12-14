import MinervaOrder.CompletionReduction

/-!
# Separating observation contracts

Concrete words exhibit equal endpoints and distinct early counts. An interior
event is realizable only in the eager system. Every rejection concerns a named
observation or applicability obligation, independently of endpoint leastness.
-/

namespace MinervaOrder.CompletionReduction

open Spine SignedEnvelope

def middle {H K : ℕ} (q : Bool) (s : State H K) (i : Fin 3) (_t : State H K) : Bool :=
  q || decide (i = 0 ∧ 0 < s.1 1 ∧ s.1 1 < H)

theorem inhibited_middle_step {H K : ℕ} {s t : State H K} {i : Fin 3}
    (h : (system H K false).step s i t) (q : Bool) : middle q s i t = q := by
  fin_cases i
  · obtain ⟨_, hg, _⟩ := (step_worker_iff false s t).mp h
    rcases hg with h | h | h
    · cases h
    · simp [middle, h]
    · simp [middle, h]
  · simp [middle]
  · exact False.elim (no_parameter_step false s t h)

theorem inhibited_middle_path {H K : ℕ} {w : List (Fin 3)} {s t : State H K × Bool}
    (h : ((system H K false).withMonitor middle).Path w s t) : t.2 = s.2 := by
  induction h with
  | nil => rfl
  | cons hs _ ih => exact ih.trans (hs.2.trans (inhibited_middle_step hs.1 _))

theorem inhibited_middle_covers {H K : ℕ} (s : State H K) :
    ((system H K false).withMonitor middle).Covers Prod.snd (s, false) {false} := by
  rintro o ⟨t, hst, _, ho⟩
  obtain ⟨w, hw⟩ := (LTS.reach_iff_path _).mp hst
  exact ho.symm.trans (inhibited_middle_path hw)

namespace Examples

private def seed : State 2 1 := ⟨![0, 0, 1], by decide⟩
private def endpoint : State 2 1 := ⟨![1, 2, 1], by decide⟩
private def earlyState : State 2 1 := ⟨![1, 0, 1], by decide⟩
private def waiting : State 2 1 := ⟨![0, 1, 1], by decide⟩
private def middleState : State 2 1 := ⟨![1, 1, 1], by decide⟩
private def repairedState : State 2 1 := ⟨![0, 2, 1], by decide⟩

theorem early_path : (observed 2 1 false).Path [0, 1, 1] (seed, 0) (endpoint, 1) := by
  refine .cons (q := (earlyState, 1)) ?_
    (.cons (q := (middleState, 1)) ?_ (.cons ?_ (.nil _)))
  all_goals
    dsimp [observed, LTS.withMonitor, system, Spine.FairClosure.strict]
    decide

theorem late_path : (observed 2 1 false).Path [1, 1, 0] (seed, 0) (endpoint, 0) := by
  refine .cons (q := (waiting, 0)) ?_
    (.cons (q := (repairedState, 0)) ?_ (.cons ?_ (.nil _)))
  all_goals
    dsimp [observed, LTS.withMonitor, system, Spine.FairClosure.strict]
    decide

theorem early_counts_differ :
    0 ∈ (observed 2 1 false).outcomes Prod.snd (seed, 0) ∧
    1 ∈ (observed 2 1 false).outcomes Prod.snd (seed, 0) := by
  have ht (q : ℕ) : (observed 2 1 false).Terminal (endpoint, q) :=
    (LTS.withMonitor_terminal_iff _ _ _).mpr ((terminal_iff false endpoint).mpr (by decide))
  exact ⟨⟨(endpoint, 0), late_path.reach, ht 0, rfl⟩,
    ⟨(endpoint, 1), early_path.reach, ht 1, rfl⟩⟩

theorem eager_middle_path :
    ((system 2 1 true).withMonitor middle).Path [1, 0, 1] (seed, false) (endpoint, true) := by
  refine .cons (q := (waiting, false)) ?_
    (.cons (q := (middleState, true)) ?_ (.cons ?_ (.nil _)))
  all_goals
    dsimp [LTS.withMonitor, system, Spine.FairClosure.strict]
    decide

theorem middle_outcomes_differ :
    ((system 2 1 false).withMonitor middle).outcomes Prod.snd (seed, false) ≠
      ((system 2 1 true).withMonitor middle).outcomes Prod.snd (seed, false) := by
  have ht : ((system 2 1 true).withMonitor middle).Terminal (endpoint, true) :=
    (LTS.withMonitor_terminal_iff _ _ _).mpr ((terminal_iff true endpoint).mpr (by decide))
  have hm : true ∈ ((system 2 1 true).withMonitor middle).outcomes Prod.snd (seed, false) :=
    ⟨(endpoint, true), eager_middle_path.reach, ht, rfl⟩
  intro heq
  rw [← heq] at hm
  exact Bool.noConfusion (inhibited_middle_covers seed hm)

/-- Repair admits both completions, but the worker cannot justify initial pruning. -/
theorem inhibited_worker_not_persistent : ¬Nonempty (PersistentChoice (system 2 1 false) seed 0) := by
  rintro ⟨C⟩
  have hs : (system 2 1 false).step seed 1 waiting := by
    dsimp [system, Spine.FairClosure.strict]
    decide
  have hr := C.closed seed C.contains_entry 1 waiting (by
      dsimp [observed, LTS.withMonitor, system, Spine.FairClosure.strict]
      decide) hs
  obtain ⟨t, ht⟩ := C.enabled waiting hr
  obtain ⟨_, hg, _⟩ := (step_worker_iff false waiting t).mp ht
  simp [waiting] at hg

/-- A reduced sink can hide enabled repair; terminality must use the original system. -/
theorem empty_pruning_false_terminal :
    ((system 2 1 false).prune (fun _ _ => False)).Terminal waiting ∧
      ¬(system 2 1 false).Terminal waiting := by
  refine ⟨fun _ _ h => h.2, ?_⟩
  intro ht
  exact ht 1 repairedState (by
      dsimp [observed, LTS.withMonitor, system, Spine.FairClosure.strict]
      decide)

end Examples
end MinervaOrder.CompletionReduction

/-- info: 'MinervaOrder.CompletionReduction.inhibited_middle_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.inhibited_middle_step

/-- info: 'MinervaOrder.CompletionReduction.inhibited_middle_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.inhibited_middle_path

/-- info: 'MinervaOrder.CompletionReduction.inhibited_middle_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.inhibited_middle_covers

/-- info: 'MinervaOrder.CompletionReduction.Examples.early_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.Examples.early_path

/-- info: 'MinervaOrder.CompletionReduction.Examples.late_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.Examples.late_path

/-- info: 'MinervaOrder.CompletionReduction.Examples.early_counts_differ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.Examples.early_counts_differ

/-- info: 'MinervaOrder.CompletionReduction.Examples.eager_middle_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.Examples.eager_middle_path

/-- info: 'MinervaOrder.CompletionReduction.Examples.middle_outcomes_differ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.Examples.middle_outcomes_differ

/-- info: 'MinervaOrder.CompletionReduction.Examples.inhibited_worker_not_persistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.Examples.inhibited_worker_not_persistent

/-- info: 'MinervaOrder.CompletionReduction.Examples.empty_pruning_false_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.Examples.empty_pruning_false_terminal
