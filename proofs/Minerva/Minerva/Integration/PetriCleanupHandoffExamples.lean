import Minerva.Integration.PetriCleanupHandoff

/-! Retained obligations survive transfer; well-scoped names alone permit copies. -/

namespace Minerva.Integration.PetriCleanupHandoff.Examples

open Minerva.Process.Scoped Minerva.Process.Scoped.Handoff
open Minerva.Integration.PetriCleanup

private def names : Names := ⟨⟨7⟩, ⟨19⟩, by decide⟩

theorem cannot_collect_before_retain :
    ¬ ∃ next, Minerva.Process.Scoped.Step (source names).initial collect next := by
  rintro ⟨next, step⟩
  have action := ((retain_iff names collect next).mp step).1
  cases action

theorem cannot_retain_twice :
    ¬ ∃ next, Minerva.Process.Scoped.Step (state names .residual) retain next := by
  rintro ⟨next, step⟩
  have action := ((collect_iff names retain next).mp step).1
  cases action

private def cleaning : Place Unit → ℕ
  | .cleaning | .live | .unreaped | .pending _ => 1
  | _ => 0

theorem round_trip_keeps_pending :
    Minerva.Process.Scoped.system.Path [retain, collect] (source names).initial
        (state names .collected) ∧
      (state names .collected).readiness = .blocked ∧
      (snapshot cleaning .collected).marking (.pending ()) = 1 ∧
      (snapshot cleaning .collected).marking .completed = 0 :=
  ⟨round_trip names, collected_blocked names, rfl, rfl⟩

theorem projected_round_trip :
    PetriCleanupCustody.Trace
      (snapshot cleaning .invocation) [.retain, .collect]
      (snapshot cleaning .collected) := by
  obtain ⟨after, represented, _, projected⟩ :=
    path_projects names cleaning (stage := .invocation) (round_trip names)
  have same := state_injective names represented
  subst after
  simpa [decode, retain, collect] using projected

private def copies : Source where
  process := .restrict names.channel (.restrict names.owner
    (.parallel (.output ⟨0⟩ 1 0 .zero) (.output ⟨1⟩ 1 0 .zero)))
  prefixes_unique := by simp [Process.prefixes]
  origins_unique := by simp [Process.origins, names]

theorem well_scoped_names_can_copy :
    (copies.initial.active.map Closure.offer).filter
        (fun offer => carrying names.owner offer = true) =
      {.output ⟨0⟩ names.channel names.owner, .output ⟨1⟩ names.channel names.owner} ∧
      copies.initial.readiness = .blocked := by decide

private def misbound : Source where
  process := .restrict names.channel
    (.parallel (.restrict names.owner (.output ⟨0⟩ 1 0 .zero))
      (.input ⟨0⟩ 0 (.output ⟨1⟩ 1 1 .zero)))
  prefixes_unique := by simp [Process.prefixes]
  origins_unique := by simp [Process.origins, names]

private def misboundNext : Minerva.Process.Scoped.State :=
  ⟨{.output ⟨1⟩ (1 : Fin 2) 1 .zero
    ((Environment.extend Fin.elim0 names.channel).extend names.owner)},
    {names.channel, names.owner}⟩

theorem wrong_binder_loses_owner :
    Minerva.Process.Scoped.Step misbound.initial retain misboundNext ∧
      (misboundNext.active.map Closure.offer).filter
        (fun offer => carrying names.owner offer = true) = 0 := by
  refine ⟨?_, by decide⟩
  simpa [misbound, Source.initial, retain, misboundNext, expose, State.merge, State.pending, Environment.extend]
    using Step.communicate ⟨0⟩ ⟨0⟩ (1 : Fin 2) 0 (0 : Fin 1) .zero
      (.output ⟨1⟩ 1 1 .zero)
      ((Environment.extend Fin.elim0 names.channel).extend names.owner)
      (Environment.extend Fin.elim0 names.channel) ⟨0, {names.channel, names.owner}⟩ rfl

end Minerva.Integration.PetriCleanupHandoff.Examples

/-- info: 'Minerva.Integration.PetriCleanupHandoff.Examples.cannot_collect_before_retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupHandoff.Examples.cannot_collect_before_retain

/-- info: 'Minerva.Integration.PetriCleanupHandoff.Examples.cannot_retain_twice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupHandoff.Examples.cannot_retain_twice

/-- info: 'Minerva.Integration.PetriCleanupHandoff.Examples.round_trip_keeps_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupHandoff.Examples.round_trip_keeps_pending

/-- info: 'Minerva.Integration.PetriCleanupHandoff.Examples.projected_round_trip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupHandoff.Examples.projected_round_trip

/-- info: 'Minerva.Integration.PetriCleanupHandoff.Examples.well_scoped_names_can_copy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupHandoff.Examples.well_scoped_names_can_copy

/-- info: 'Minerva.Integration.PetriCleanupHandoff.Examples.wrong_binder_loses_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupHandoff.Examples.wrong_binder_loses_owner
