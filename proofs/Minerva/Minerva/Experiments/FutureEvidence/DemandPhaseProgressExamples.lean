import Init.Omega
import Minerva.Experiments.FutureEvidence.DemandPhaseProgress

/-! Actual paths that distinguish a debt's progress from progress of an attempt or world. -/

namespace Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Examples

universe u

private inductive Obligation where
  | original
  | retry

private def originalPending (debt : Obligation) (_ : Nat) : Prop :=
  debt = .original

private theorem preserves_original (checked : Obligation → Nat → Prop) :
    Preserves .original originalPending checked := by
  intro _ live
  exact Or.inl live

private def retryChecked (debt : Obligation) (i : Nat) : Prop :=
  debt = .retry ∧ i % 2 = 1

private def localCountdown (i : Nat) : Nat := 1 - i % 2

/-- Each attempt decreases its countdown and services a retry entry before resetting. -/
theorem retry_decreases_and_resets (attempt : Nat) :
    localCountdown (2 * attempt + 1) < localCountdown (2 * attempt) ∧
    retryChecked .retry (2 * attempt + 1) ∧
    localCountdown (2 * attempt + 2) = localCountdown (2 * attempt) := by
  refine ⟨?_, ⟨rfl, ?_⟩, ?_⟩
  · unfold localCountdown
    omega
  · change (2 * attempt + 1) % 2 = 1
    omega
  · unfold localCountdown
    omega

/-- Every attempt can finish while the original debt lacks progress for any well-founded rank. -/
theorem retry_lacks_inherited_progress {Rank : Type u} (rank : Nat → Rank)
    {smaller : Rank → Rank → Prop} (wf : WellFounded smaller) :
    ¬ Progress .original originalPending retryChecked rank smaller := by
  intro progress
  obtain ⟨_, _, covered⟩ :=
    eventually_checked (preserves_original retryChecked) progress wf (i := 0) rfl
  exact Obligation.noConfusion covered.1

/-- The represented cuts are zero and then the successive odd worlds. -/
def jumpingWorld : Nat → Nat
  | 0 => 0
  | i + 1 => 2 * i + 1

/-- The checker can compare at even worlds. -/
def EvenGate (w : Nat) : Prop := w % 2 = 0

private theorem even_gate_cofinal (w : Nat) : ∃ z, w ≤ z ∧ EvenGate z := by
  refine ⟨2 * w, ?_, ?_⟩
  · omega
  · unfold EvenGate
    omega

/-- A strictly increasing execution visits only the initial member of a cofinal gate. -/
theorem strict_ascent_skips_cofinal_gate :
    (∀ ⦃i j⦄, i < j → jumpingWorld i < jumpingWorld j) ∧
    (∀ w, ∃ z, w ≤ z ∧ EvenGate z) ∧
    (∀ i, EvenGate (jumpingWorld i) ↔ i = 0) := by
  refine ⟨?_, even_gate_cofinal, ?_⟩
  · intro i j later
    cases i <;> cases j <;> simp only [jumpingWorld] <;> omega
  · intro i
    cases i with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ i =>
      change ((2 * i + 1) % 2 = 0) ↔ i + 1 = 0
      constructor <;> omega

/-- Enforced visits on a monotone execution reach an eligible gate after any tick. -/
theorem enforced_visits_reach_gate (world : Nat → Nat)
    (monotone : ∀ ⦃i j⦄, i ≤ j → world i ≤ world j)
    (visits : ∀ w, ∃ j, world j = w) (i : Nat) :
    ∃ j, i < j ∧ EvenGate (world j) := by
  obtain ⟨w, after, eligible⟩ := even_gate_cofinal (world i + 1)
  obtain ⟨j, atWorld⟩ := visits w
  refine ⟨j, Nat.lt_of_not_ge ?_, atWorld.symm ▸ eligible⟩
  intro before
  have wrong : w ≤ world i := atWorld ▸ monotone before
  exact Nat.not_succ_le_self _ (Nat.le_trans after wrong)

/-- From tick one onward the world projection stutters at one. -/
def pausedWorld : Nat → Nat
  | 0 => 0
  | _ + 1 => 1

private theorem pausedWorld_eq_one {i : Nat} (after : 1 ≤ i) : pausedWorld i = 1 := by
  cases i with
  | zero => cases after
  | succ i => rfl

private def pauseChecked (debt : Obligation) (i : Nat) : Prop :=
  debt = .original ∧ pausedWorld i = 2

/-- The pause preserves the original debt and never reaches its enabled comparison. -/
theorem pause_lacks_checked_evidence :
    (∀ ⦃i j⦄, i ≤ j → pausedWorld i ≤ pausedWorld j) ∧
    (∀ ⦃i⦄, 1 ≤ i → pausedWorld i = 1) ∧
    Preserves .original originalPending pauseChecked ∧
    ¬ ∃ j, 1 ≤ j ∧ pauseChecked .original j := by
  refine ⟨?_, @pausedWorld_eq_one, preserves_original pauseChecked, ?_⟩
  · intro i j later
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      cases j with
      | zero => cases later
      | succ j => exact Nat.le_refl _
  · rintro ⟨j, after, _, checkedWorld⟩
    have impossible : 1 = 2 := (pausedWorld_eq_one after).symm.trans checkedWorld
    exact Nat.noConfusion (Nat.succ.inj impossible)

private def pauseServicePending (debt : Obligation) (i : Nat) : Prop :=
  debt = .original ∧ 1 ≤ i ∧ i < 5

private def pauseServiceChecked (debt : Obligation) (i : Nat) : Prop :=
  debt = .original ∧ i = 5

private def pauseServiceRank (i : Nat) : Nat := 2 - (i + 1) / 2

private theorem pause_service_preserves :
    Preserves .original pauseServicePending pauseServiceChecked := by
  rintro i ⟨same, born, early⟩
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt early) with last | live
  · exact Or.inr ⟨same, last⟩
  · exact Or.inl ⟨same, Nat.le_trans born (Nat.le_succ i), live⟩

private theorem pause_service_progress :
    BoundedProgress .original pauseServicePending pauseServiceChecked pauseServiceRank 2 := by
  rintro i ⟨same, born, early⟩
  by_cases next : i + 2 < 5
  · refine ⟨i + 2, by omega, Nat.le_refl _, Or.inr ?_⟩
    unfold pauseServiceRank
    omega
  · exact ⟨5, early, Nat.le_of_not_lt next, Or.inl ⟨same, rfl⟩⟩

/-- Explicit service completes the original debt within four ticks at the same paused world. -/
theorem supplied_check_completes_at_same_world :
    ∃ j, 1 ≤ j ∧ j ≤ 5 ∧ pausedWorld j = pausedWorld 1 ∧ pauseServiceChecked .original j := by
  obtain ⟨j, after, within, covered⟩ :=
    eventually_checked_within pause_service_preserves pause_service_progress (i := 1)
      ⟨rfl, Nat.le_refl _, by decide⟩
  exact ⟨j, after, within, pausedWorld_eq_one after, covered⟩

end Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Examples

/-- info: 'Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Examples.retry_decreases_and_resets' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Examples.retry_decreases_and_resets

/-- info: 'Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Examples.retry_lacks_inherited_progress' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Examples.retry_lacks_inherited_progress

/-- info: 'Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Examples.jumpingWorld' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Examples.jumpingWorld

/-- info: 'Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Examples.EvenGate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Examples.EvenGate

/-- info: 'Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Examples.strict_ascent_skips_cofinal_gate' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Examples.strict_ascent_skips_cofinal_gate

/-- info: 'Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Examples.enforced_visits_reach_gate' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Examples.enforced_visits_reach_gate

/-- info: 'Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Examples.pausedWorld' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Examples.pausedWorld

/-- info: 'Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Examples.pause_lacks_checked_evidence' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Examples.pause_lacks_checked_evidence

/-- info: 'Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Examples.supplied_check_completes_at_same_world' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Examples.supplied_check_completes_at_same_world
