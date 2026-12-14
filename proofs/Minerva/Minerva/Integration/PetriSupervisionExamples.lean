import Minerva.Integration.PetriSupervision

/-! Late readiness neither revives a cancelled child nor obstructs its cleanup. -/

namespace Minerva.Integration.PetriSupervision.Examples

open MinervaOrder.PetriNet

private theorem initial_cancel : Enabled (net (A := Unit) (C := Unit)) net.initial (.inr .cancel) := by
  rintro (p | p) <;> cases p <;>
    simp [net, admissionAction, PetriAdmission.net, PetriCleanup.net]

private def cancelled := fire net net.initial (.inr .cancel) initial_cancel

private theorem cancelled_run : Runs net net.initial [.inr .cancel] cancelled :=
  .cons _ initial_cancel (.nil _)

private theorem late_ack : Enabled net cancelled (.inl ()) := by
  rintro (p | p) <;> cases p <;>
    simp [net, admissionAction, PetriAdmission.net, PetriCleanup.net, cancelled, fire]

private theorem pending_settlement : Enabled net cancelled (.inr (.settle ())) := by
  rintro (p | p) <;> cases p <;>
    simp [net, admissionAction, PetriAdmission.net, PetriCleanup.net, cancelled, fire]

theorem late_readiness_commutes_with_cleanup :
    ∃ m, Runs net cancelled [.inl (), .inr (.settle ())] m ∧
      Runs net cancelled [.inr (.settle ()), .inl ()] m ∧
      ¬Enabled net m (.inr .release) := by
  obtain ⟨m, left, right⟩ := acknowledgement_settlement_commute () () late_ack pending_settlement
  refine ⟨m, left, right, ?_⟩
  exact (no_release_after_decision left (reachable_conserved ⟨_, cancelled_run⟩)
    (by decide)).1

private def reaped : Place Unit Unit → ℕ
  | .inl (.ready _) | .inl .cancelled
  | .inr .cleaning | .inr .live | .inr .reaped | .inr (.pending _) => 1
  | _ => 0

private theorem reaped_run :
    Runs net net.initial [.inr .cancel, .inl (), .inr .reap] reaped := by
  refine .cons _ initial_cancel (.cons _ late_ack (.cons _ ?_ ?_))
  · rintro (p | p) <;> cases p <;>
      simp [net, admissionAction, PetriAdmission.net, PetriCleanup.net, fire]
  · convert (Runs.nil (N := net) reaped) using 1
    funext p
    rcases p with p | p <;> cases p <;>
      simp [net, admissionAction, PetriAdmission.net, PetriCleanup.net, fire, reaped]

private theorem retry_run : Runs net reaped [.inr .fail, .inr .retry] reaped := by
  have failed : Enabled net reaped (.inr .fail) := by
    rintro (p | p) <;> cases p <;> simp [net, admissionAction, PetriCleanup.net, reaped]
  refine .cons _ failed (.cons _ ?_ ?_)
  · rintro (p | p) <;> cases p <;> simp [net, admissionAction, PetriCleanup.net, fire, reaped]
  · convert (Runs.nil (N := net) reaped) using 1
    funext p
    rcases p with p | p <;> cases p <;>
      simp [net, admissionAction, PetriCleanup.net, fire, reaped]

private def settled : Place Unit Unit → ℕ
  | .inl (.ready _) | .inl .cancelled
  | .inr .cleaning | .inr .live | .inr .reaped | .inr (.settled _) => 1
  | _ => 0

private theorem settlement_run : Runs net reaped [.inr (.settle ())] settled := by
  refine .cons _ ?_ ?_
  · rintro (p | p) <;> cases p <;> simp [net, admissionAction, PetriCleanup.net, reaped]
  · convert (Runs.nil (N := net) settled) using 1
    funext p
    rcases p with p | p <;> cases p <;>
      simp [net, admissionAction, PetriCleanup.net, fire, reaped, settled]

theorem completion_after_cancel_and_retained_retry :
    ∃ m, Runs (net (A := Unit) (C := Unit)) net.initial
      [.inr .cancel, .inl (), .inr .reap, .inr .fail, .inr .retry,
        .inr (.settle ()), .inr .complete] m ∧
      cleanup m .completed = 1 ∧ admission m .cancelled = 1 ∧
      admission m (.ready ()) = 1 ∧ ¬Enabled net m (.inr .release) := by
  have complete : Enabled net settled (.inr .complete) := by
    rintro (p | p) <;> cases p <;> simp [net, admissionAction, PetriCleanup.net, settled]
  have run := reaped_run.append (retry_run.append (settlement_run.append
    (Runs.cons _ complete (.nil _))))
  refine ⟨_, run, rfl, rfl, rfl, ?_⟩
  exact (no_release_after_decision (.nil _) (reachable_conserved ⟨_, run⟩)
    (by change 1 ≤ 1; omega)).1

theorem admitted_release_reachable :
    ∃ m, Runs (net (A := Unit) (C := Unit)) net.initial [.inl (), .inr .release] m ∧
      admission m .released = 1 ∧ cleanup m .running = 1 := by
  refine ⟨_, .cons _ ?_ (.cons _ ?_ (.nil _)), ?_⟩
  all_goals try (rintro (p | p) <;> cases p)
  all_goals try (rename_i r; cases r)
  all_goals decide

end Minerva.Integration.PetriSupervision.Examples

/-- info: 'Minerva.Integration.PetriSupervision.Examples.late_readiness_commutes_with_cleanup' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.Examples.late_readiness_commutes_with_cleanup

/-- info: 'Minerva.Integration.PetriSupervision.Examples.completion_after_cancel_and_retained_retry' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.Examples.completion_after_cancel_and_retained_retry

/-- info: 'Minerva.Integration.PetriSupervision.Examples.admitted_release_reachable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.Examples.admitted_release_reachable
