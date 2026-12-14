import Minerva.Process.Scoped.AcknowledgedHandoff

/-! Closed logical name-passing controls; no native communication or ownership is asserted. -/

namespace Minerva.Process.Scoped.AcknowledgedHandoffExamples

private def names : Handoff.Names := ⟨⟨7⟩, ⟨11⟩, by decide⟩
private def otherNames : Handoff.Names := ⟨⟨7⟩, ⟨13⟩, by decide⟩
private def foreignName : Origin := ⟨13⟩
private def inventory : Multiset Origin := {names.channel, names.owner, foreignName}

private def word : List Zipper.Event :=
  [AcknowledgedHandoff.sendEvent names, AcknowledgedHandoff.workEvent,
    AcknowledgedHandoff.ackEvent names]

private theorem staged : (AcknowledgedHandoff.system names).Path word
    .offered .acknowledged :=
  .cons .send (.cons .work (.cons .ack (.nil _)))

private theorem sendStep : Zipper.Step (AcknowledgedHandoff.cut names .offered)
    (AcknowledgedHandoff.sendEvent names) (AcknowledgedHandoff.cut names .received) :=
  (AcknowledgedHandoff.offered_step_iff names _ _).mpr ⟨rfl, rfl⟩
private theorem workStep : Zipper.Step (AcknowledgedHandoff.cut names .received)
    AcknowledgedHandoff.workEvent (AcknowledgedHandoff.cut names .worked) :=
  (AcknowledgedHandoff.received_step_iff names _ _).mpr ⟨rfl, rfl⟩
private theorem ackStep : Zipper.Step (AcknowledgedHandoff.cut names .worked)
    (AcknowledgedHandoff.ackEvent names) (AcknowledgedHandoff.cut names .acknowledged) :=
  (AcknowledgedHandoff.worked_step_iff names _ _).mpr ⟨rfl, rfl⟩
private theorem fullPath : Zipper.system.Path word
    (AcknowledgedHandoff.cut names .offered) (AcknowledgedHandoff.cut names .acknowledged) :=
  (AcknowledgedHandoff.path_iff names .offered word
    (AcknowledgedHandoff.cut names .acknowledged)).mpr ⟨_, staged, rfl⟩
private theorem rawPath : Scoped.system.Path
    [.communicate ⟨0⟩ ⟨0⟩, .silent ⟨0⟩, .communicate ⟨1⟩ ⟨1⟩]
    (AcknowledgedHandoff.source names).initial
    (AcknowledgedHandoff.cut names .acknowledged).erase :=
  AcknowledgedHandoff.raw_round_trip names

/-- All four prefixes retain the actual crossing direction, resolved names and work occurrence. -/
theorem exact_binder_work_and_acknowledgement_word :
    Zipper.system.Path [] (AcknowledgedHandoff.cut names .offered)
      (AcknowledgedHandoff.cut names .offered) ∧
      Zipper.system.Path [AcknowledgedHandoff.sendEvent names]
        (AcknowledgedHandoff.cut names .offered) (AcknowledgedHandoff.cut names .received) ∧
      Zipper.system.Path [AcknowledgedHandoff.sendEvent names, AcknowledgedHandoff.workEvent]
        (AcknowledgedHandoff.cut names .offered) (AcknowledgedHandoff.cut names .worked) ∧
      Zipper.system.Path word (AcknowledgedHandoff.cut names .offered)
        (AcknowledgedHandoff.cut names .acknowledged) ∧
      Scoped.system.Path [.communicate ⟨0⟩ ⟨0⟩, .silent ⟨0⟩, .communicate ⟨1⟩ ⟨1⟩]
        (AcknowledgedHandoff.source names).initial
        (AcknowledgedHandoff.cut names .acknowledged).erase ∧
      word = [.send ⟨0⟩ ⟨0⟩ ⟨7⟩ ⟨11⟩, .peer (.silent ⟨0⟩),
        .receive ⟨1⟩ ⟨1⟩ ⟨11⟩ ⟨11⟩] ∧
      (∃ body : Process 2, ∃ env : Environment 2,
        (AcknowledgedHandoff.cut names .received).peer = {.silent ⟨0⟩ body env} ∧
          env 0 = names.owner ∧ (expose body env).offers = {.output ⟨1⟩ names.owner names.owner}) ∧
      (AcknowledgedHandoff.cut names .worked).peer.map Closure.offer =
        {Offer.output ⟨1⟩ names.owner names.owner} ∧
      AcknowledgedHandoff.sendEvent otherNames = .send ⟨0⟩ ⟨0⟩ ⟨7⟩ ⟨13⟩ ∧
      AcknowledgedHandoff.ackEvent otherNames = .receive ⟨1⟩ ⟨1⟩ ⟨13⟩ ⟨13⟩ ∧
      AcknowledgedHandoff.ackEvent names ≠ AcknowledgedHandoff.ackEvent otherNames := by
  refine ⟨.nil _, .cons sendStep (.nil _), .cons sendStep (.cons workStep (.nil _)),
    fullPath, rawPath, rfl, AcknowledgedHandoff.received_owner_site names,
    ?_, rfl, rfl, by decide⟩
  simp [AcknowledgedHandoff.cut, AcknowledgedHandoff.workedCut, Closure.offer, Environment.extend]

private def componentState (stage : AcknowledgedHandoff.Stage) : State :=
  ⟨(AcknowledgedHandoff.cut names stage).component,
    (AcknowledgedHandoff.cut names stage).allocated⟩
private def peerState (stage : AcknowledgedHandoff.Stage) : State :=
  ⟨(AcknowledgedHandoff.cut names stage).peer,
    (AcknowledgedHandoff.cut names stage).allocated⟩

/-- Neither side can communicate alone; both crossings and the peer's work are actual steps. -/
theorem isolated_sides_blocked_crossings_enabled :
    Scoped.system.Terminal (componentState .offered) ∧
      Scoped.system.Terminal (peerState .offered) ∧
      Zipper.Step (AcknowledgedHandoff.cut names .offered)
        (AcknowledgedHandoff.sendEvent names) (AcknowledgedHandoff.cut names .received) ∧
      Zipper.Step (AcknowledgedHandoff.cut names .received)
        AcknowledgedHandoff.workEvent (AcknowledgedHandoff.cut names .worked) ∧
      Scoped.system.Terminal (componentState .worked) ∧
      Scoped.system.Terminal (peerState .worked) ∧
      Zipper.Step (AcknowledgedHandoff.cut names .worked)
        (AcknowledgedHandoff.ackEvent names) (AcknowledgedHandoff.cut names .acknowledged) ∧
      (AcknowledgedHandoff.cut names .offered).erase.enabled = true ∧
      (AcknowledgedHandoff.cut names .received).erase.enabled = true ∧
      (AcknowledgedHandoff.cut names .worked).erase.enabled = true := by
  refine ⟨(AcknowledgedHandoff.offered_local_terminal names).1,
    (AcknowledgedHandoff.offered_local_terminal names).2, sendStep, workStep, ?_, ?_, ackStep,
    (AcknowledgedHandoff.enabled_iff names .offered).mpr (by decide),
    (AcknowledgedHandoff.enabled_iff names .received).mpr (by decide),
    (AcknowledgedHandoff.enabled_iff names .worked).mpr (by decide)⟩
  all_goals
    rw [State.terminal_iff]
    simp [componentState, peerState, AcknowledgedHandoff.cut, AcknowledgedHandoff.workedCut,
      State.enabled, State.offers, Closure.offer, Offer.isSilent, Offer.matches]

private def absentReceiver : Zipper.Cut :=
  { AcknowledgedHandoff.cut names .offered with peer := 0 }

private theorem absentReceiver_terminal : Scoped.system.Terminal absentReceiver.erase := by
  rw [State.terminal_iff]
  simp [absentReceiver, AcknowledgedHandoff.cut, Zipper.Cut.erase,
    State.enabled, State.offers, Closure.offer, Offer.isSilent, Offer.matches]

private theorem foreign_worked_known :
    (AcknowledgedHandoff.workedCut names foreignName inventory).erase.Known := by
  exact (AcknowledgedHandoff.received_worked_known names foreignName inventory
    (by simp [inventory]) (by simp [inventory]) (by simp [inventory])).2

/-- Legitimate foreign allocation cannot repair name mismatch or an absent receiver's coverage. -/
theorem allocated_foreign_name_and_absent_receiver_are_incomplete :
    foreignName ∈ inventory ∧ foreignName ≠ names.owner ∧
      (AcknowledgedHandoff.receivedCut names foreignName inventory).erase.Known ∧
      (AcknowledgedHandoff.workedCut names foreignName inventory).erase.Known ∧
      Zipper.system.Terminal (AcknowledgedHandoff.workedCut names foreignName inventory) ∧
      (AcknowledgedHandoff.workedCut names foreignName inventory).erase.readiness = .blocked ∧
      AcknowledgedHandoff.Advance names .worked (AcknowledgedHandoff.ackEvent names) .acknowledged ∧
      (¬ ∀ event after, AcknowledgedHandoff.Advance names .worked event after →
        ∃ next, Zipper.Step (AcknowledgedHandoff.workedCut names foreignName inventory) event next) ∧
      Scoped.system.Terminal absentReceiver.erase ∧
      AcknowledgedHandoff.Advance names .offered (AcknowledgedHandoff.sendEvent names) .received ∧
      (¬ ∀ event after, AcknowledgedHandoff.Advance names .offered event after →
        ∃ next, Zipper.Step absentReceiver event next) := by
  have wrong : foreignName ≠ names.owner := by decide
  have blocked := AcknowledgedHandoff.wrong_ack_terminal names foreignName inventory wrong
  refine ⟨by simp [inventory], wrong,
    (AcknowledgedHandoff.received_worked_known names foreignName inventory
      (by simp [inventory]) (by simp [inventory]) (by simp [inventory])).1,
    foreign_worked_known, blocked,
    AcknowledgedHandoff.wrong_ack_blocked names foreignName inventory wrong, .ack, ?_,
    absentReceiver_terminal, .send, ?_⟩
  · intro complete
    obtain ⟨next, step⟩ := complete _ _ .ack
    exact blocked _ next step
  · intro complete
    obtain ⟨next, step⟩ := complete _ _ .send
    exact absentReceiver_terminal _ _ step.erase

/-- Acknowledgement leaves the received owner offer blocked, with allocation and knowledge retained. -/
theorem acknowledged_owner_is_retained_not_finished :
    Zipper.system.Terminal (AcknowledgedHandoff.cut names .acknowledged) ∧
      (AcknowledgedHandoff.cut names .acknowledged).erase.readiness = .blocked ∧
      (AcknowledgedHandoff.cut names .acknowledged).erase.readiness ≠ .finished ∧
      (AcknowledgedHandoff.cut names .acknowledged).erase.active ≠ 0 ∧
      (AcknowledgedHandoff.cut names .acknowledged).erase.offers =
        {Offer.output ⟨2⟩ names.owner names.owner} ∧
      (AcknowledgedHandoff.cut names .acknowledged).allocated = {names.channel, names.owner} ∧
      (AcknowledgedHandoff.cut names .acknowledged).erase.Known ∧
      (AcknowledgedHandoff.cut otherNames .acknowledged).erase.offers =
        {Offer.output ⟨2⟩ otherNames.owner otherNames.owner} := by
  refine ⟨(AcknowledgedHandoff.terminal_iff names .acknowledged).mpr rfl,
    AcknowledgedHandoff.acknowledged_blocked names,
    AcknowledgedHandoff.acknowledged_not_finished names,
    ((State.readiness_blocked _).mp (AcknowledgedHandoff.acknowledged_blocked names)).1,
    AcknowledgedHandoff.acknowledged_owner_offer names,
    AcknowledgedHandoff.allocation_history names .acknowledged,
    (AcknowledgedHandoff.source names).run_known rawPath,
    AcknowledgedHandoff.acknowledged_owner_offer otherNames⟩

end Minerva.Process.Scoped.AcknowledgedHandoffExamples

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoffExamples.exact_binder_work_and_acknowledgement_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoffExamples.exact_binder_work_and_acknowledgement_word

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoffExamples.isolated_sides_blocked_crossings_enabled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoffExamples.isolated_sides_blocked_crossings_enabled

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoffExamples.allocated_foreign_name_and_absent_receiver_are_incomplete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoffExamples.allocated_foreign_name_and_absent_receiver_are_incomplete

/-- info: 'Minerva.Process.Scoped.AcknowledgedHandoffExamples.acknowledged_owner_is_retained_not_finished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.AcknowledgedHandoffExamples.acknowledged_owner_is_retained_not_finished
