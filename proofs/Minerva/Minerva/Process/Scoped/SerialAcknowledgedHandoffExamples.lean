import Minerva.Process.Scoped.SerialAcknowledgedHandoff

/-! One admitted finite source with two actual received-name ACKs.
These controls neither assert `Completion.Valid` nor manufacture a recurrent world. -/

namespace Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples

open SerialAcknowledgedHandoff
open MinervaOrder.Spine

private def names : Names where
  first := ⟨⟨7⟩, ⟨11⟩, by decide⟩
  second := ⟨⟨13⟩, ⟨17⟩, by decide⟩
  channel_channel := by decide
  channel_owner := by decide
  owner_channel := by decide
  owner_owner := by decide

private def protectedFirst : Completion.Ports 1 := fun _ => completionPorts names 0
private def protectedSecond : Completion.Ports 1 := fun _ => completionPorts names 1

private def swappedConsumers : Completion.Ports 2 := fun i =>
  if i.val = 0 then ⟨names.first.channel, ⟨0⟩, ⟨2⟩⟩
  else ⟨names.second.channel, ⟨3⟩, ⟨0⟩⟩

private def wrongOrigin : Completion.Ports 1 := fun _ =>
  ⟨names.second.channel, ⟨0⟩, ⟨0⟩⟩

private def retainedOwner : Completion.Ports 1 := fun _ =>
  ⟨names.first.owner, ⟨2⟩, ⟨1⟩⟩

private def hiddenForbidden : Process 1 := .output ⟨6⟩ 0 0 .zero
private def hiddenEnv : Environment 1 := Environment.extend Fin.elim0 names.first.channel
private def hiddenSource : Source where
  process := .restrict names.first.channel (.silent ⟨2⟩ hiddenForbidden)
  prefixes_unique := by decide
  origins_unique := by decide
private def hiddenNext : State :=
  (expose hiddenForbidden hiddenEnv).merge ⟨0, {names.first.channel}⟩

private def word : List Zipper.Event :=
  [.send ⟨0⟩ ⟨0⟩ ⟨7⟩ ⟨11⟩, .peer (.silent ⟨0⟩), .receive ⟨1⟩ ⟨1⟩ ⟨11⟩ ⟨11⟩,
    .send ⟨3⟩ ⟨2⟩ ⟨13⟩ ⟨17⟩, .peer (.silent ⟨1⟩), .receive ⟨4⟩ ⟨3⟩ ⟨17⟩ ⟨17⟩]

/-- Both actual bound-name acknowledgements occur in one raw closed-source path. -/
theorem six_actual_steps :
    Zipper.system.Path word (cut names .offered0) (cut names .acknowledged) ∧
    Scoped.system.Path
      [.communicate ⟨0⟩ ⟨0⟩, .silent ⟨0⟩, .communicate ⟨1⟩ ⟨1⟩,
        .communicate ⟨3⟩ ⟨2⟩, .silent ⟨1⟩, .communicate ⟨4⟩ ⟨3⟩]
      (source names).initial (cut names .acknowledged).erase :=
  ⟨round_trip names, raw_round_trip names⟩

theorem early_second_send_refused (next : Zipper.Cut) :
    ¬ Zipper.Step (cut names .offered0) (sendEvent names 1) next := by
  intro legal
  obtain ⟨after, advance, _⟩ := (step_iff names _ _ _).mp legal
  cases advance

theorem first_producer_replay_refused (input : InputId) (next : State) :
    ¬ Scoped.Step (cut names .offered1).erase (.communicate ⟨0⟩ input) next :=
  no_replay names ((raw_path_offered_iff names _ _).mpr ⟨.offered1, rfl, rfl⟩)
    ⟨0⟩ (first_retired names).1 input next

theorem first_pair_and_ack_retired :
    Prefix.output ⟨0⟩ ∉ (cut names .offered1).erase.prefixes ∧
    Prefix.input ⟨0⟩ ∉ (cut names .offered1).erase.prefixes ∧
    Prefix.output ⟨1⟩ ∉ (cut names .offered1).erase.prefixes ∧
    Prefix.input ⟨1⟩ ∉ (cut names .offered1).erase.prefixes :=
  (first_retired names).2.2.2.2

theorem dormant_second_pair_becomes_exposed :
    Prefix.output ⟨3⟩ ∈ Completion.suspended (cut names .offered0).erase ∧
    Prefix.input ⟨2⟩ ∈ Completion.suspended (cut names .offered0).erase ∧
    Prefix.output ⟨3⟩ ∉ (cut names .offered0).erase.frontier ∧
    Prefix.input ⟨2⟩ ∉ (cut names .offered0).erase.frontier ∧
    Prefix.output ⟨3⟩ ∈ (cut names .offered1).erase.frontier ∧
    Prefix.input ⟨2⟩ ∈ (cut names .offered1).erase.frontier ∧
    Zipper.Step (cut names .offered1) (sendEvent names 1) (cut names .received1) :=
  ⟨(second_pending names).1, (second_pending names).2,
    (second_not_frontier names).1, (second_not_frontier names).2,
    (second_exposed names).1, (second_exposed names).2, advance_realize names .send1⟩

theorem retained_first_offer_and_all_names :
    (∀ stage, stage = .offered1 ∨ stage = .received1 ∨ stage = .worked1 ∨ stage = .acknowledged →
      Offer.output ⟨2⟩ ⟨11⟩ ⟨11⟩ ∈ (cut names stage).erase.offers) ∧
    (∀ stage, (cut names stage).allocated = ⟨7⟩ ::ₘ ⟨11⟩ ::ₘ ⟨13⟩ ::ₘ ⟨17⟩ ::ₘ 0) :=
  ⟨retained_first_offer names, allocation_history names⟩

theorem finite_terminal_endpoint :
    (cut names .acknowledged).erase.readiness = .blocked ∧
    (cut names .acknowledged).erase.readiness ≠ .finished ∧
    (∀ word next, Scoped.system.Path word (source names).initial next → word.length ≤ 6) ∧
    (∀ word next, Scoped.system.Path word (source names).initial next →
      Scoped.system.Terminal next →
      word = [.communicate ⟨0⟩ ⟨0⟩, .silent ⟨0⟩, .communicate ⟨1⟩ ⟨1⟩,
        .communicate ⟨3⟩ ⟨2⟩, .silent ⟨1⟩, .communicate ⟨4⟩ ⟨3⟩] ∧
      next = (cut names .acknowledged).erase) :=
  ⟨final_blocked names, final_not_finished names,
    fun _ _ path => raw_path_offered_length names path,
    fun _ _ path terminal => raw_terminal_path names path terminal⟩

/-- The conservative all-input subject checker rejects either ports profile. -/
theorem actual_received_ack_checker_rejection :
    Completion.check protectedFirst (source names) = false ∧
    Completion.check protectedSecond (source names) = false ∧
    Completion.check (completionPorts names) (source names) = false := by
  decide

theorem exact_source_admission_despite_checker_rejection :
    Completion.check (completionPorts names) (source names) = false ∧
    Scoped.system.Path (word.map Zipper.Event.action)
      (source names).initial (cut names .acknowledged).erase :=
  ⟨actual_received_ack_checker_rejection.2.2, raw_round_trip names⟩

theorem foreign_actual_received_name_cannot_ack :
    Zipper.Step (receivedCut0 names names.first.channel) (workEvent 0)
      (workedCut0 names names.first.channel) ∧
    Zipper.system.Terminal (workedCut0 names names.first.channel) ∧
    (¬ Zipper.Step (workedCut0 names names.first.channel) (ackEvent names 0) (cut names .offered1)) :=
  ⟨received_work names _, wrong_ack_terminal names _ names.first.separate,
    (wrong_ack_terminal names _ names.first.separate) _ _⟩

/-- The semantic ledger certifies the exact channel profile rejected by the syntax checker. -/
theorem semantic_completion_despite_checker_rejection :
    Completion.check (completionPorts names) (source names) = false ∧
    Completion.Source.SubjectSafe (completionPorts names) (source names) ∧
    Completion.OccurrencesPresent (completionPorts names) (source names) ∧
    Completion.Collected (completionPorts names) (cut names .acknowledged).erase ∧
    ∀ contact : Fin 2,
      ((protocolWord names).map Zipper.Event.action).count
        (.communicate (completionPorts names contact).producer
          (completionPorts names contact).consumer) = 1 := by
  have present := completion_occurrences_present names
  have collected := final_collected names
  have counts := (Completion.Source.SubjectSafe.collected_iff (source_subject_safe names)
    (fun contact => (present contact).2) (raw_round_trip names)).mp collected
  exact ⟨actual_received_ack_checker_rejection.2.2, source_subject_safe names,
    present, collected, counts⟩

/-- Swapping consumers violates both the concrete first head and all-path source safety. -/
theorem swapped_consumers_refused :
    ¬ Completion.State.SubjectSafe swappedConsumers (cut names .offered0).erase ∧
      ¬ Completion.Source.SubjectSafe swappedConsumers (source names) := by
  have refused : ¬ Completion.State.SubjectSafe swappedConsumers (cut names .offered0).erase := by
    intro safe
    have allowed := safe (.input ⟨0⟩ names.first.channel) (by decide)
    have wrong := (allowed (0 : Fin 2)).1 (Or.inr rfl)
    simp [swappedConsumers] at wrong
  refine ⟨refused, ?_⟩
  intro safe
  exact refused (by simpa only [initial_erase] using safe (.nil _))

/-- A designated occurrence must use the profile's exact origin. -/
theorem designated_role_wrong_origin_refused :
    ¬ Completion.State.SubjectSafe wrongOrigin (cut names .offered0).erase ∧
      ¬ Completion.Source.SubjectSafe wrongOrigin (source names) := by
  have refused : ¬ Completion.State.SubjectSafe wrongOrigin (cut names .offered0).erase := by
    intro safe
    have allowed := safe (.output ⟨0⟩ names.first.channel names.first.owner) (by decide)
    have wrong := (allowed (0 : Fin 1)).2 (Or.inl rfl)
    exact names.channel_channel (Option.some.inj wrong)
  refine ⟨refused, ?_⟩
  intro safe
  exact refused (by simpa only [initial_erase] using safe (.nil _))

/-- One retained-owner producer cannot also admit the distinct ACK output on that owner. -/
theorem retained_owner_single_producer_refused :
    Offer.output ⟨1⟩ names.first.owner names.first.owner ∈ (cut names .worked0).erase.offers ∧
    Offer.output ⟨2⟩ names.first.owner names.first.owner ∈ (cut names .offered1).erase.offers ∧
    ¬ Completion.State.SubjectSafe retainedOwner (cut names .worked0).erase ∧
    ¬ Completion.Source.SubjectSafe retainedOwner (source names) := by
  have refused : ¬ Completion.State.SubjectSafe retainedOwner (cut names .worked0).erase := by
    intro safe
    have allowed := safe (.output ⟨1⟩ names.first.owner names.first.owner) (by decide)
    have wrong := (allowed (0 : Fin 1)).1 (Or.inr rfl)
    simp [retainedOwner] at wrong
  refine ⟨by decide, retained_first_offer names _ (Or.inl rfl), refused, ?_⟩
  exact first_owner_single_producer_impossible names ⟨2⟩ ⟨1⟩

/-- A blocked foreign ACK is still an offer and violates the protected channel profile. -/
theorem blocked_foreign_ack_prohibited :
    Offer.output ⟨1⟩ names.first.channel names.first.channel ∈
      (workedCut0 names names.first.channel).erase.offers ∧
    Zipper.system.Terminal (workedCut0 names names.first.channel) ∧
    ¬ Completion.State.SubjectSafe (completionPorts names)
      (workedCut0 names names.first.channel).erase := by
  refine ⟨by decide, wrong_ack_terminal names _ names.first.separate, ?_⟩
  intro safe
  have allowed := safe (.output ⟨1⟩ names.first.channel names.first.channel) (by decide)
  have wrong := (allowed (0 : Fin 2)).1 (Or.inr rfl)
  simp [completionPorts] at wrong

/-- A safe silent head can expose a forbidden subject; source safety quantifies over paths. -/
theorem current_head_subject_safe_not_preserved :
    Completion.State.SubjectSafe (completionPorts names) hiddenSource.initial ∧
    Scoped.Step hiddenSource.initial (.silent ⟨2⟩) hiddenNext ∧
    ¬ Completion.State.SubjectSafe (completionPorts names) hiddenNext ∧
    ¬ Completion.Source.SubjectSafe (completionPorts names) hiddenSource := by
  have head : Completion.State.SubjectSafe (completionPorts names) hiddenSource.initial := by
    intro offer member
    change offer ∈ ({Offer.silent ⟨2⟩} : Finset Offer) at member
    simp only [Finset.mem_singleton] at member
    subst offer
    trivial
  have legal : Scoped.Step hiddenSource.initial (.silent ⟨2⟩) hiddenNext := by
    simpa [hiddenSource, Source.initial, expose, State.pending, State.merge, hiddenNext, hiddenEnv] using
      Scoped.Step.silent ⟨2⟩ hiddenForbidden hiddenEnv ⟨0, {names.first.channel}⟩
  have refused : ¬ Completion.State.SubjectSafe (completionPorts names) hiddenNext := by
    intro safe
    have allowed := safe (.output ⟨6⟩ names.first.channel names.first.channel) (by decide)
    have wrong := (allowed (0 : Fin 2)).1 (Or.inr rfl)
    simp [completionPorts] at wrong
  exact ⟨head, legal, refused, fun safe => refused (safe (.cons legal (.nil _)))⟩

end Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.six_actual_steps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.six_actual_steps

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.early_second_send_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.early_second_send_refused

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.first_producer_replay_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.first_producer_replay_refused

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.first_pair_and_ack_retired' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.first_pair_and_ack_retired

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.dormant_second_pair_becomes_exposed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.dormant_second_pair_becomes_exposed

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.retained_first_offer_and_all_names' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.retained_first_offer_and_all_names

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.finite_terminal_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.finite_terminal_endpoint

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.actual_received_ack_checker_rejection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.actual_received_ack_checker_rejection

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.exact_source_admission_despite_checker_rejection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.exact_source_admission_despite_checker_rejection

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.foreign_actual_received_name_cannot_ack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.foreign_actual_received_name_cannot_ack

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.semantic_completion_despite_checker_rejection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.semantic_completion_despite_checker_rejection

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.swapped_consumers_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.swapped_consumers_refused

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.designated_role_wrong_origin_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.designated_role_wrong_origin_refused

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.retained_owner_single_producer_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.retained_owner_single_producer_refused

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.blocked_foreign_ack_prohibited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.blocked_foreign_ack_prohibited

/-- info: 'Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.current_head_subject_safe_not_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.SerialAcknowledgedHandoffExamples.current_head_subject_safe_not_preserved
