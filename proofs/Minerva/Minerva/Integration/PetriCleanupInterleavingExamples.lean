import Minerva.Integration.PetriCleanupHandoff

/-! Equal action labels do not grant a private frame authority over relay custody. -/

namespace Minerva.Integration.PetriCleanupHandoff.InterleavingExamples

open Minerva.Process.Scoped Minerva.Process.Scoped.Handoff
open Minerva.Integration.PetriCleanup Minerva.Integration.PetriCleanupCustody

private def first : Names := ⟨⟨7⟩, ⟨19⟩, by decide⟩

private def second : Names := ⟨⟨31⟩, ⟨41⟩, by decide⟩

private def cleaning : Place Unit → ℕ
  | .cleaning | .live | .unreaped | .pending _ => 1
  | _ => 0

private def schedule : List Interleaving.Event :=
  [.inr retain, .inl retain, .inr collect, .inl collect]

private theorem execution :
    Interleaving.system.Path schedule
      (state first .invocation, state second .invocation)
      (state first .collected, state second .collected) := by
  refine .cons (q := (state first .invocation, state second .residual)) ?_
    (.cons (q := (state first .residual, state second .residual)) ?_
      (.cons (q := (state first .residual, state second .collected)) ?_
        (.cons ?_ (.nil _))))
  · exact ⟨(retain_iff second _ _).mpr ⟨rfl, rfl⟩, rfl⟩
  · exact ⟨(retain_iff first _ _).mpr ⟨rfl, rfl⟩, rfl⟩
  · exact ⟨(collect_iff second _ _).mpr ⟨rfl, rfl⟩, rfl⟩
  · exact ⟨(collect_iff first _ _).mpr ⟨rfl, rfl⟩, rfl⟩

theorem same_labels_partition_by_component :
    Isolated (state first .invocation) (state second .invocation) ∧
      Minerva.Process.Scoped.system.Path [retain, retain, collect, collect]
        ((state first .invocation).merge (state second .invocation))
        ((state first .collected).merge (state second .collected)) ∧
      schedule.filterMap Interleaving.left = [retain, collect] ∧
      schedule.filterMap Interleaving.right = [retain, collect] := by
  refine ⟨⟨(source first).initial_known, (source second).initial_known, ?_⟩,
    Interleaving.path_merge execution, rfl, rfl⟩
  change Disjoint ({first.channel, first.owner} : Multiset Origin) {second.channel, second.owner}
  simp [first, second]

theorem tagged_projection_preserves_pending :
    Trace (snapshot cleaning .invocation) [.retain, .collect] (snapshot cleaning .collected) ∧
      (schedule.filterMap (decodeRelay (R := Unit))).length = 2 ∧
      (schedule.filterMap Interleaving.right).length = 2 ∧
      (snapshot cleaning .collected).marking (.pending ()) = 1 ∧
      (snapshot cleaning .collected).marking .completed = 0 := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simpa [schedule, decodeRelay, decode, retain, collect] using
    (interleaving_projects first cleaning execution).2

theorem global_decode_repeats_retention :
    (schedule.map Interleaving.action).filterMap (decode (R := Unit)) =
      [.retain, .retain, .collect, .collect] ∧
      ¬ Trace (snapshot cleaning .invocation)
        ((schedule.map Interleaving.action).filterMap decode) (snapshot cleaning .collected) := by
  have decoded : (schedule.map Interleaving.action).filterMap (decode (R := Unit)) =
      [.retain, .retain, .collect, .collect] := by
    simp [schedule, Interleaving.action, decode, retain, collect]
  refine ⟨decoded, ?_⟩
  rw [decoded]
  intro trace
  cases trace with
  | cons first tail =>
      cases first
      cases tail with
      | cons second => cases second

theorem frame_retention_keeps_relay_custody :
    Minerva.Process.Scoped.system.Path [retain]
        ((state first .invocation).merge (state second .invocation))
        ((state first .invocation).merge (state second .residual)) ∧
      Trace (snapshot cleaning .invocation)
        ([Sum.inr retain].filterMap decodeRelay) (snapshot cleaning .invocation) ∧
      ([Sum.inr retain].filterMap (decodeRelay (R := Unit))).length = 0 := by
  have execution : Interleaving.system.Path [Sum.inr retain]
      (state first .invocation, state second .invocation)
      (state first .invocation, state second .residual) :=
    .cons (q := (state first .invocation, state second .residual))
      ⟨(retain_iff second _ _).mpr ⟨rfl, rfl⟩, rfl⟩ (.nil _)
  exact ⟨Interleaving.path_merge execution, (interleaving_projects first cleaning execution).2, rfl⟩

end Minerva.Integration.PetriCleanupHandoff.InterleavingExamples

/-- info: 'Minerva.Integration.PetriCleanupHandoff.InterleavingExamples.same_labels_partition_by_component' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupHandoff.InterleavingExamples.same_labels_partition_by_component

/-- info: 'Minerva.Integration.PetriCleanupHandoff.InterleavingExamples.tagged_projection_preserves_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupHandoff.InterleavingExamples.tagged_projection_preserves_pending

/-- info: 'Minerva.Integration.PetriCleanupHandoff.InterleavingExamples.global_decode_repeats_retention' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupHandoff.InterleavingExamples.global_decode_repeats_retention

/-- info: 'Minerva.Integration.PetriCleanupHandoff.InterleavingExamples.frame_retention_keeps_relay_custody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupHandoff.InterleavingExamples.frame_retention_keeps_relay_custody
