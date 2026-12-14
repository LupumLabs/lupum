import Minerva.Process.Scoped.Zipper
import Minerva.Process.Scoped.Support

/-!
# Shared-name context regressions

These cuts retain raw subject matching and actual payload forwarding. Their
shared allocation inventory records knowledge, without an authority policy.
-/

namespace Minerva.Process.Scoped.ZipperExamples

private def channel : Origin := ⟨0⟩
private def sent : Origin := ⟨1⟩
private def other : Origin := ⟨2⟩
private def componentFresh : Origin := ⟨3⟩
private def peerFresh : Origin := ⟨4⟩

private def listener : Environment 1 := Environment.extend Fin.elim0 channel
private def sender : Environment 2 := listener.extend sent
private def otherSender : Environment 2 := listener.extend other

private def componentBody : Process 2 :=
  .restrict componentFresh (.silent ⟨1⟩ .zero)

private def peerBody : Process 2 :=
  .restrict peerFresh (.output ⟨1⟩ 1 0 .zero)

private def sending : Zipper.Cut where
  component := {.output ⟨0⟩ 1 0 componentBody sender}
  peer := {.input ⟨0⟩ 0 peerBody listener}
  allocated := {channel, sent}

private def delivered : Zipper.Cut where
  component := (expose componentBody sender).active
  peer := (expose peerBody (listener.extend sent)).active
  allocated := sending.allocated + (expose componentBody sender).allocated +
    (expose peerBody (listener.extend sent)).allocated

private def swapped (cut : Zipper.Cut) : Zipper.Cut :=
  ⟨cut.peer, cut.component, cut.allocated⟩

private def localBody : Process 0 :=
  .restrict componentFresh (.silent ⟨3⟩ .zero)

private def locals : Zipper.Cut where
  component := {.silent ⟨2⟩ localBody Fin.elim0}
  peer := {.silent ⟨4⟩ (.zero : Process 0) Fin.elim0}
  allocated := {channel}

private def componentAdvanced : Zipper.Cut where
  component := (expose localBody Fin.elim0).active
  peer := locals.peer
  allocated := locals.allocated + (expose localBody Fin.elim0).allocated

private def peerAdvanced : Zipper.Cut :=
  ⟨componentAdvanced.component, 0, componentAdvanced.allocated⟩

private def mismatch : Zipper.Cut where
  component := sending.component
  peer := {.input ⟨0⟩ 0 peerBody (Environment.extend Fin.elim0 other)}
  allocated := {channel, sent, other}

private def disclose : Process 2 := .output ⟨3⟩ 0 0 .zero

private def competing : Zipper.Cut where
  component := {.output ⟨2⟩ 1 0 .zero otherSender, .output ⟨0⟩ 1 0 .zero sender}
  peer := {.input ⟨0⟩ 0 disclose listener}
  allocated := {channel, sent, other}

private def otherDelivered : Zipper.Cut where
  component := {.output ⟨0⟩ 1 0 .zero sender}
  peer := (expose disclose (listener.extend other)).active
  allocated := competing.allocated

private def racing : Zipper.Cut where
  component := {.output ⟨5⟩ 1 0 .zero sender, .input ⟨5⟩ 0 .zero listener}
  peer := {.input ⟨6⟩ 0 .zero listener}
  allocated := {channel, sent}

private def localReceived : Zipper.Cut := ⟨0, racing.peer, racing.allocated⟩
private def crossReceived : Zipper.Cut :=
  ⟨{.input ⟨5⟩ 0 .zero listener}, 0, racing.allocated⟩

theorem cross_send_step :
    Zipper.Step sending (.send ⟨0⟩ ⟨0⟩ channel sent) delivered := by
  have subject : sender (1 : Fin 2) = channel := rfl
  have payload : sender (0 : Fin 2) = sent := rfl
  simpa [sending, delivered, subject, payload,
    Multiset.singleton_add, add_assoc, add_comm, add_left_comm] using
    Zipper.Step.send ⟨0⟩ ⟨0⟩ (1 : Fin 2) 0 (0 : Fin 1) componentBody peerBody
      sender listener 0 0 {channel, sent} rfl

theorem cross_receive_step :
    Zipper.Step (swapped sending) (.receive ⟨0⟩ ⟨0⟩ channel sent) (swapped delivered) := by
  have subject : sender (1 : Fin 2) = channel := rfl
  have payload : sender (0 : Fin 2) = sent := rfl
  simpa [swapped, sending, delivered, subject, payload,
    Multiset.singleton_add, add_assoc, add_comm, add_left_comm] using
    Zipper.Step.receive ⟨0⟩ ⟨0⟩ (1 : Fin 2) 0 (0 : Fin 1) componentBody peerBody
      sender listener 0 0 {channel, sent} rfl

theorem both_continuations_allocate :
    delivered.component = {.silent ⟨1⟩ .zero (sender.extend componentFresh)} ∧
      delivered.peer = {.output ⟨1⟩ (1 : Fin 3) 0 .zero
        ((listener.extend sent).extend peerFresh)} ∧
      delivered.allocated = {channel, sent, componentFresh, peerFresh} := by
  simp [delivered, sending, componentBody, peerBody, expose, State.pending,
    Multiset.cons_add, Multiset.cons_swap]

/-- The sender retains name knowledge while the recipient receives that exact name. -/
theorem exact_payload_with_retained_sender_knowledge :
    (sender.extend componentFresh) (1 : Fin 3) = sent ∧
      ((listener.extend sent).extend peerFresh) (1 : Fin 3) = sent ∧
      ((listener.extend sent).extend peerFresh) (0 : Fin 3) = peerFresh ∧
      sent ≠ peerFresh := by decide

theorem shared_inventory_counted_once :
    delivered.erase.allocated.card = 4 ∧
      ((⟨delivered.component, delivered.allocated⟩ : State).merge
        ⟨delivered.peer, delivered.allocated⟩).allocated.card = 8 ∧
      delivered.erase.originInventory.Nodup := by
  simp [Zipper.Cut.erase, delivered, sending, componentBody, peerBody, expose,
    State.pending, State.merge, State.originInventory, Closure.origins,
    Process.origins, channel, sent, componentFresh, peerFresh]

theorem component_local_step :
    Zipper.Step locals (.component (.silent ⟨2⟩)) componentAdvanced := by
  have raw := Step.silent ⟨2⟩ localBody Fin.elim0 ⟨0, {channel}⟩
  apply Zipper.Step.component (before := locals)
    (next := ⟨componentAdvanced.component, componentAdvanced.allocated⟩)
  simpa [locals, componentAdvanced, State.pending, State.merge, add_comm] using raw

theorem peer_local_step :
    Zipper.Step componentAdvanced (.peer (.silent ⟨4⟩)) peerAdvanced := by
  have raw := Step.silent ⟨4⟩ (.zero : Process 0) Fin.elim0
    ⟨0, componentAdvanced.allocated⟩
  apply Zipper.Step.peer (before := componentAdvanced)
    (next := ⟨0, componentAdvanced.allocated⟩)
  simpa [peerAdvanced, componentAdvanced, locals, State.pending, State.merge, expose] using raw

theorem local_path_preserves_peer_and_allocation :
    Zipper.system.Path [.component (.silent ⟨2⟩), .peer (.silent ⟨4⟩)] locals peerAdvanced ∧
      componentAdvanced.peer = locals.peer ∧
      peerAdvanced.component = componentAdvanced.component ∧
      peerAdvanced.allocated = {channel, componentFresh} := by
  refine ⟨.cons component_local_step (.cons peer_local_step (.nil _)), rfl, rfl, ?_⟩
  simp [peerAdvanced, componentAdvanced, locals, localBody, expose, State.pending]

/-- Subject matching permits either payload. The cut records the chosen actual value. -/
theorem same_subject_different_payload_is_not_filtered :
    Zipper.Step competing (.send ⟨2⟩ ⟨0⟩ channel other) otherDelivered ∧
      other ≠ sent ∧
      otherDelivered.peer = {.output ⟨3⟩ (0 : Fin 2) 0 .zero (listener.extend other)} := by
  refine ⟨?_, by decide, rfl⟩
  have subject : otherSender (1 : Fin 2) = channel := rfl
  have payload : otherSender (0 : Fin 2) = other := rfl
  simpa [competing, otherDelivered, disclose, subject, payload,
    expose, State.pending,
    Multiset.singleton_add] using
    Zipper.Step.send ⟨2⟩ ⟨0⟩ (1 : Fin 2) 0 (0 : Fin 1) .zero disclose
      otherSender listener {.output ⟨0⟩ 1 0 .zero sender} 0 {channel, sent, other} rfl

theorem locally_blocked_sides_cross_enable :
    (⟨sending.component, sending.allocated⟩ : State).readiness = .blocked ∧
      (⟨sending.peer, sending.allocated⟩ : State).readiness = .blocked ∧
      sending.erase.readiness = .enabled ∧ ¬Zipper.system.Terminal sending := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro terminal
  exact terminal _ _ cross_send_step

theorem different_subjects_are_terminal :
    Zipper.system.Terminal mismatch ∧ mismatch.erase.readiness = .blocked := by
  have blocked : mismatch.erase.readiness = .blocked := by decide
  exact ⟨(Zipper.terminal_iff mismatch).mpr ((State.readiness_blocked _).mp blocked).2,
    blocked⟩

/-- The same erased machine and action word admit opposite boundary directions. -/
theorem boundary_direction_survives_erasure :
    Zipper.system.Path [.send ⟨0⟩ ⟨0⟩ channel sent] sending delivered ∧
      Zipper.system.Path [.receive ⟨0⟩ ⟨0⟩ channel sent]
        (swapped sending) (swapped delivered) ∧
      sending.erase = (swapped sending).erase ∧
      delivered.erase = (swapped delivered).erase ∧
      [.send ⟨0⟩ ⟨0⟩ channel sent].map Zipper.Event.action =
        [.receive ⟨0⟩ ⟨0⟩ channel sent].map Zipper.Event.action ∧
      (Zipper.Event.send ⟨0⟩ ⟨0⟩ channel sent) ≠ .receive ⟨0⟩ ⟨0⟩ channel sent := by
  refine ⟨.cons cross_send_step (.nil _), .cons cross_receive_step (.nil _), ?_, ?_, rfl,
    by decide⟩ <;>
    simp [Zipper.Cut.erase, swapped, add_comm]

theorem every_raw_local_word_has_concrete_event_evidence :
    system.Path [.silent ⟨2⟩, .silent ⟨4⟩] locals.erase peerAdvanced.erase ∧
      ∀ word last, system.Path word locals.erase last →
        ∃ events next, events.map Zipper.Event.action = word ∧
          Zipper.system.Path events locals next ∧ next.erase = last := by
  refine ⟨?_, fun word last path => (Zipper.zip_path_iff locals word last).mp path⟩
  exact (Zipper.zip_path_iff locals _ _).mpr
    ⟨[.component (.silent ⟨2⟩), .peer (.silent ⟨4⟩)], peerAdvanced, rfl,
      local_path_preserves_peer_and_allocation.1, rfl⟩

/-- A competing peer receiver does not remove either internal rendezvous case. -/
theorem local_and_cross_receivers_both_remain_enabled :
    Zipper.Step racing (.component (.communicate ⟨5⟩ ⟨5⟩)) localReceived ∧
      Zipper.Step racing (.send ⟨5⟩ ⟨6⟩ channel sent) crossReceived ∧
      Zipper.Step (swapped racing) (.peer (.communicate ⟨5⟩ ⟨5⟩))
        (swapped localReceived) ∧
      Zipper.Step (swapped racing) (.receive ⟨5⟩ ⟨6⟩ channel sent)
        (swapped crossReceived) := by
  have localStep : Step ⟨racing.component, racing.allocated⟩ (.communicate ⟨5⟩ ⟨5⟩)
      ⟨0, racing.allocated⟩ := by
    simpa [racing, State.pending, State.merge, expose] using
      Step.communicate ⟨5⟩ ⟨5⟩ (1 : Fin 2) 0 (0 : Fin 1) .zero .zero
        sender listener ⟨0, {channel, sent}⟩ rfl
  have subject : sender (1 : Fin 2) = channel := rfl
  have payload : sender (0 : Fin 2) = sent := rfl
  refine ⟨Zipper.Step.component localStep, ?_, ?_, ?_⟩
  · simpa [racing, crossReceived, subject, payload, expose, State.pending,
      Multiset.singleton_add] using
      Zipper.Step.send ⟨5⟩ ⟨6⟩ (1 : Fin 2) 0 (0 : Fin 1) .zero .zero
        sender listener {.input ⟨5⟩ 0 .zero listener} 0 {channel, sent} rfl
  · simpa [swapped, localReceived] using
      Zipper.Step.peer (before := swapped racing) localStep
  · simpa [swapped, racing, crossReceived, subject, payload, expose, State.pending,
      Multiset.singleton_add] using
      Zipper.Step.receive ⟨5⟩ ⟨6⟩ (1 : Fin 2) 0 (0 : Fin 1) .zero .zero
        sender listener 0 {.input ⟨5⟩ 0 .zero listener} {channel, sent} rfl

end Minerva.Process.Scoped.ZipperExamples

/-- info: 'Minerva.Process.Scoped.ZipperExamples.cross_send_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.ZipperExamples.cross_send_step

/-- info: 'Minerva.Process.Scoped.ZipperExamples.cross_receive_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.ZipperExamples.cross_receive_step

/-- info: 'Minerva.Process.Scoped.ZipperExamples.both_continuations_allocate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.ZipperExamples.both_continuations_allocate

/-- info: 'Minerva.Process.Scoped.ZipperExamples.exact_payload_with_retained_sender_knowledge' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.ZipperExamples.exact_payload_with_retained_sender_knowledge

/-- info: 'Minerva.Process.Scoped.ZipperExamples.shared_inventory_counted_once' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.ZipperExamples.shared_inventory_counted_once

/-- info: 'Minerva.Process.Scoped.ZipperExamples.component_local_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.ZipperExamples.component_local_step

/-- info: 'Minerva.Process.Scoped.ZipperExamples.peer_local_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.ZipperExamples.peer_local_step

/-- info: 'Minerva.Process.Scoped.ZipperExamples.local_path_preserves_peer_and_allocation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.ZipperExamples.local_path_preserves_peer_and_allocation

/-- info: 'Minerva.Process.Scoped.ZipperExamples.same_subject_different_payload_is_not_filtered' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.ZipperExamples.same_subject_different_payload_is_not_filtered

/-- info: 'Minerva.Process.Scoped.ZipperExamples.locally_blocked_sides_cross_enable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.ZipperExamples.locally_blocked_sides_cross_enable

/-- info: 'Minerva.Process.Scoped.ZipperExamples.different_subjects_are_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.ZipperExamples.different_subjects_are_terminal

/-- info: 'Minerva.Process.Scoped.ZipperExamples.boundary_direction_survives_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.ZipperExamples.boundary_direction_survives_erasure

/-- info: 'Minerva.Process.Scoped.ZipperExamples.every_raw_local_word_has_concrete_event_evidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.ZipperExamples.every_raw_local_word_has_concrete_event_evidence

/-- info: 'Minerva.Process.Scoped.ZipperExamples.local_and_cross_receivers_both_remain_enabled' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.ZipperExamples.local_and_cross_receivers_both_remain_enabled
