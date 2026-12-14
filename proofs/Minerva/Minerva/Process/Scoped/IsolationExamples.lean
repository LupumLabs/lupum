import Minerva.Process.Scoped.HandoffIsolation

/-! Separation checks component knowledge and dormant allocations, not labels. -/

namespace Minerva.Process.Scoped.IsolationExamples

open Handoff

private def foreign : Environment 1 := Environment.extend Fin.elim0 ⟨7⟩

private def sender : State := ⟨{.output ⟨0⟩ (0 : Fin 1) 0 .zero foreign}, 0⟩

private def receiver : State := ⟨{.input ⟨0⟩ (0 : Fin 1) .zero foreign}, {⟨7⟩}⟩

theorem merged_knowledge_allows_cross_communication :
    (sender.merge receiver).Known ∧ Disjoint sender.originInventory receiver.originInventory ∧
      system.Terminal sender ∧ system.Terminal receiver ∧
      ¬ system.Terminal (sender.merge receiver) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [sender, receiver, State.Known, State.merge, Closure.Known,
      Environment.Known, foreign, Environment.extend]
  · simp [sender, receiver, State.originInventory, Closure.origins, Process.origins]
  · exact ((State.readiness_blocked sender).mp (by decide)).2
  · exact ((State.readiness_blocked receiver).mp (by decide)).2
  · intro terminal
    apply terminal (.communicate ⟨0⟩ ⟨0⟩) ⟨0, {⟨7⟩}⟩
    simpa [system, sender, receiver, expose, State.merge, State.pending] using
      Step.communicate ⟨0⟩ ⟨0⟩ (0 : Fin 1) 0 (0 : Fin 1) .zero .zero
        foreign foreign ⟨0, {⟨7⟩}⟩ rfl

private def delayed : Source where
  process := .silent ⟨9⟩ (.restrict ⟨31⟩ .zero)
  prefixes_unique := by simp [Process.prefixes]
  origins_unique := by simp [Process.origins]

private def allocated : State := ⟨0, {⟨31⟩}⟩

private theorem allocation_step : Step delayed.initial (.silent ⟨9⟩) allocated := by
  simpa [delayed, Source.initial, allocated, expose, State.merge, State.pending] using
    Step.silent ⟨9⟩ (.restrict ⟨31⟩ .zero) (Fin.elim0 : Environment 0) ⟨0, 0⟩

theorem allocated_separation_ignores_dormant_collisions :
    Disjoint delayed.initial.allocated allocated.allocated ∧
      ¬ Disjoint delayed.initial.originInventory allocated.originInventory ∧
      Step delayed.initial (.silent ⟨9⟩) allocated ∧
      ¬ Disjoint allocated.allocated allocated.allocated :=
  ⟨by simp [delayed, Source.initial, expose, State.pending],
    by change ¬ Disjoint ({⟨31⟩} : Multiset Origin) {⟨31⟩}; simp,
    allocation_step, by simp [allocated]⟩

private def first : Names := ⟨⟨7⟩, ⟨19⟩, by decide⟩

private def second : Names := ⟨⟨31⟩, ⟨41⟩, by decide⟩

theorem isolated_frames_can_share_labels :
    Isolated (state first .invocation) (state second .invocation) ∧
      Step ((state first .invocation).merge (state second .invocation)) retain
        ((state first .invocation).merge (state second .residual)) ∧
      Step ((state first .invocation).merge (state second .invocation)) retain
        ((state first .residual).merge (state second .invocation)) := by
  refine ⟨⟨(source first).initial_known, (source second).initial_known, ?_⟩, ?_, ?_⟩
  · change Disjoint ({first.channel, first.owner} : Multiset Origin) {second.channel, second.owner}
    simp [first, second]
  · simpa only [State.merge_comm] using
      ((retain_iff second _ _).mpr ⟨rfl, rfl⟩).frame (state first .invocation)
  · exact ((retain_iff first _ _).mpr ⟨rfl, rfl⟩).frame (state second .invocation)

theorem interleaved_allocation_keeps_custody :
    system.Path [.silent ⟨9⟩, retain, collect]
        ((source first).initial.merge delayed.initial)
        ((state first .collected).merge allocated) ∧
      (((state first .collected).merge allocated).active.map Closure.offer).filter
        (fun offer => carrying first.owner offer = true) = {ownerOffer first .collected} := by
  have isolated : Isolated (state first .invocation) delayed.initial :=
    ⟨(source first).initial_known, delayed.initial_known, by
      change Disjoint ({first.channel, first.owner} : Multiset Origin) {⟨31⟩}
      simp [first]⟩
  have retained := (retain_iff first _ _).mpr ⟨rfl, rfl⟩
  have collected := (collect_iff first _ _).mpr ⟨rfl, rfl⟩
  refine ⟨.cons ?_ (.cons (retained.frame allocated) (.cons (collected.frame allocated) (.nil _))), ?_⟩
  · simpa only [system, state, State.merge_comm] using allocation_step.frame (source first).initial
  · exact isolated_unique_owner_offer first .collected
      (((isolated.step_right allocation_step).step_left retained).step_left collected)

end Minerva.Process.Scoped.IsolationExamples

/-- info: 'Minerva.Process.Scoped.IsolationExamples.merged_knowledge_allows_cross_communication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.IsolationExamples.merged_knowledge_allows_cross_communication

/-- info: 'Minerva.Process.Scoped.IsolationExamples.allocated_separation_ignores_dormant_collisions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.IsolationExamples.allocated_separation_ignores_dormant_collisions

/-- info: 'Minerva.Process.Scoped.IsolationExamples.isolated_frames_can_share_labels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.IsolationExamples.isolated_frames_can_share_labels

/-- info: 'Minerva.Process.Scoped.IsolationExamples.interleaved_allocation_keeps_custody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.IsolationExamples.interleaved_allocation_keeps_custody
