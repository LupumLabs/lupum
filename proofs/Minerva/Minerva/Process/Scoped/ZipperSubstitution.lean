import Minerva.Process.Scoped.Zipper
import Minerva.Process.Scoped.SubstitutionOffers

/-!
# Structural substitution of component/peer cuts

Each active partition relates existing closures with equal resolved names, while
the shared allocation inventory stays equal. Related cuts match every reduction
with the same event, including cross direction, occurrence IDs, subject and
actual payload. Index substitution may alias formal parameters when their
environments already resolve them to the same origin. No origin identification
or additional communication policy is imposed by this relation.
-/

namespace Minerva.Process.Scoped.Zipper

open Minerva.Process
open MinervaOrder.Spine

/-- Related active partitions retain one equal shared allocation history. -/
def Cut.Corresponds (left right : Cut) : Prop :=
  Multiset.Rel Scoped.Closure.Corresponds left.component right.component ∧
    Multiset.Rel Scoped.Closure.Corresponds left.peer right.peer ∧ left.allocated = right.allocated

theorem Cut.Corresponds.symm {left right : Cut} (related : Corresponds left right) :
    Corresponds right left := by
  refine ⟨?_, ?_, related.2.2.symm⟩
  · have flipped := Multiset.rel_flip.mpr related.1
    exact flipped.mono (fun _ _ _ _ h => h.symm)
  · have flipped := Multiset.rel_flip.mpr related.2.1
    exact flipped.mono (fun _ _ _ _ h => h.symm)

theorem Cut.Corresponds.erase {left right : Cut} (related : Corresponds left right) :
    Scoped.State.Corresponds left.erase right.erase :=
  ⟨related.1.add related.2.1, related.2.2⟩

/-- Each actual reduction transports its entire event to the related cut. -/
theorem Cut.Corresponds.step {before target after : Cut} {event : Event}
    (related : Corresponds before target) (step : Step before event after) :
    ∃ after', Step target event after' ∧ Corresponds after after' := by
  rcases target with ⟨targetComponent, targetPeer, targetAllocated⟩
  cases step with
  | @component before next a sideStep =>
    have sideRelated : Scoped.State.Corresponds
        ⟨before.component, before.allocated⟩ ⟨targetComponent, targetAllocated⟩ :=
      ⟨related.1, related.2.2⟩
    obtain ⟨next', nextStep, nextRelated⟩ := sideRelated.step sideStep
    exact ⟨⟨next'.active, targetPeer, next'.allocated⟩, Step.component nextStep,
      nextRelated.1, related.2.1, nextRelated.2⟩
  | @peer before next a sideStep =>
    have sideRelated : Scoped.State.Corresponds
        ⟨before.peer, before.allocated⟩ ⟨targetPeer, targetAllocated⟩ :=
      ⟨related.2.1, related.2.2⟩
    obtain ⟨next', nextStep, nextRelated⟩ := sideRelated.step sideStep
    exact ⟨⟨targetComponent, next'.active, next'.allocated⟩, Step.peer nextStep,
      related.1, nextRelated.1, nextRelated.2⟩
  | send output input subject payload receiver left right sender recipient component peer allocated matching =>
    obtain ⟨out, component', outRelated, componentRelated, rfl⟩ :=
      Multiset.rel_cons_left.mp related.1
    obtain ⟨inp, peer', inRelated, peerRelated, rfl⟩ :=
      Multiset.rel_cons_left.mp related.2.1
    cases outRelated with
    | output output subjectRelated payloadRelated leftRelated =>
      rename_i targetSize targetSender targetLeft targetSubject targetPayload
      cases inRelated with
      | input input receiverRelated rightRelated =>
        rename_i targetReceiverSize targetRecipient targetRight targetReceiver
        have matched := subjectRelated.symm.trans (matching.trans receiverRelated)
        have senderContinuation := Scoped.expose_corresponds leftRelated
        have receiverContinuation : Scoped.State.Corresponds
            (Scoped.expose right (recipient.extend (sender payload)))
            (Scoped.expose targetRight (targetRecipient.extend (targetSender targetPayload))) := by
          apply Scoped.expose_corresponds
          simpa only [payloadRelated] using rightRelated (sender payload)
        refine ⟨⟨(Scoped.expose targetLeft targetSender).active + component',
          (Scoped.expose targetRight (targetRecipient.extend (targetSender targetPayload))).active + peer',
          (Scoped.expose targetLeft targetSender).allocated +
            (Scoped.expose targetRight (targetRecipient.extend (targetSender targetPayload))).allocated +
              targetAllocated⟩, ?_, ?_⟩
        · simpa only [subjectRelated, payloadRelated] using
            Step.send output input targetSubject targetPayload targetReceiver targetLeft targetRight
              targetSender targetRecipient component' peer' targetAllocated matched
        · refine ⟨senderContinuation.1.add componentRelated,
            receiverContinuation.1.add peerRelated, ?_⟩
          exact congrArg₂ (· + ·)
            (congrArg₂ (· + ·) senderContinuation.2 receiverContinuation.2) related.2.2
  | receive output input subject payload receiver left right sender recipient component peer allocated matching =>
    obtain ⟨inp, component', inRelated, componentRelated, rfl⟩ :=
      Multiset.rel_cons_left.mp related.1
    obtain ⟨out, peer', outRelated, peerRelated, rfl⟩ :=
      Multiset.rel_cons_left.mp related.2.1
    cases outRelated with
    | output output subjectRelated payloadRelated leftRelated =>
      rename_i targetSize targetSender targetLeft targetSubject targetPayload
      cases inRelated with
      | input input receiverRelated rightRelated =>
        rename_i targetReceiverSize targetRecipient targetRight targetReceiver
        have matched := subjectRelated.symm.trans (matching.trans receiverRelated)
        have senderContinuation := Scoped.expose_corresponds leftRelated
        have receiverContinuation : Scoped.State.Corresponds
            (Scoped.expose right (recipient.extend (sender payload)))
            (Scoped.expose targetRight (targetRecipient.extend (targetSender targetPayload))) := by
          apply Scoped.expose_corresponds
          simpa only [payloadRelated] using rightRelated (sender payload)
        refine ⟨⟨(Scoped.expose targetRight (targetRecipient.extend (targetSender targetPayload))).active + component',
          (Scoped.expose targetLeft targetSender).active + peer',
          (Scoped.expose targetLeft targetSender).allocated +
            (Scoped.expose targetRight (targetRecipient.extend (targetSender targetPayload))).allocated +
              targetAllocated⟩, ?_, ?_⟩
        · simpa only [subjectRelated, payloadRelated] using
            Step.receive output input targetSubject targetPayload targetReceiver targetLeft targetRight
              targetSender targetRecipient component' peer' targetAllocated matched
        · refine ⟨receiverContinuation.1.add componentRelated,
            senderContinuation.1.add peerRelated, ?_⟩
          exact congrArg₂ (· + ·)
            (congrArg₂ (· + ·) senderContinuation.2 receiverContinuation.2) related.2.2

theorem substitution_bisimulation : Bisimulation system system Cut.Corresponds := by
  constructor
  · intro before target related event after step
    exact related.step step
  · intro target before related event after step
    obtain ⟨after', step', related'⟩ := related.symm.step step
    exact ⟨after', step', related'.symm⟩

/-- Transport the same concrete event list, with related endpoints. -/
theorem Cut.Corresponds.path {before target after : Cut} {events : List Event}
    (related : Corresponds before target) (path : system.Path events before after) :
    ∃ after', system.Path events target after' ∧ Corresponds after after' :=
  substitution_bisimulation.1.path related path

theorem Cut.Corresponds.terminal_iff {left right : Cut} (related : Corresponds left right) :
    system.Terminal left ↔ system.Terminal right := by
  constructor
  · intro terminal event after step
    obtain ⟨after', step', _⟩ := related.symm.step step
    exact terminal event after' step'
  · intro terminal event after step
    obtain ⟨after', step', _⟩ := related.step step
    exact terminal event after' step'

theorem Cut.Corresponds.component_readiness {left right : Cut} (related : Corresponds left right) :
    (⟨left.component, left.allocated⟩ : Scoped.State).readiness =
      (⟨right.component, right.allocated⟩ : Scoped.State).readiness :=
  Scoped.State.Corresponds.readiness ⟨related.1, related.2.2⟩

theorem Cut.Corresponds.peer_readiness {left right : Cut} (related : Corresponds left right) :
    (⟨left.peer, left.allocated⟩ : Scoped.State).readiness =
      (⟨right.peer, right.allocated⟩ : Scoped.State).readiness :=
  Scoped.State.Corresponds.readiness ⟨related.2.1, related.2.2⟩

theorem Cut.Corresponds.readiness {left right : Cut} (related : Corresponds left right) :
    left.erase.readiness = right.erase.readiness :=
  related.erase.readiness

end Minerva.Process.Scoped.Zipper

/-- info: 'Minerva.Process.Scoped.Zipper.Cut.Corresponds.symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Zipper.Cut.Corresponds.symm

/-- info: 'Minerva.Process.Scoped.Zipper.Cut.Corresponds.erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Zipper.Cut.Corresponds.erase

/-- info: 'Minerva.Process.Scoped.Zipper.Cut.Corresponds.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Zipper.Cut.Corresponds.step

/-- info: 'Minerva.Process.Scoped.Zipper.substitution_bisimulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Zipper.substitution_bisimulation

/-- info: 'Minerva.Process.Scoped.Zipper.Cut.Corresponds.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Zipper.Cut.Corresponds.path

/-- info: 'Minerva.Process.Scoped.Zipper.Cut.Corresponds.terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Zipper.Cut.Corresponds.terminal_iff

/--
info: 'Minerva.Process.Scoped.Zipper.Cut.Corresponds.component_readiness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Zipper.Cut.Corresponds.component_readiness

/--
info: 'Minerva.Process.Scoped.Zipper.Cut.Corresponds.peer_readiness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Zipper.Cut.Corresponds.peer_readiness

/-- info: 'Minerva.Process.Scoped.Zipper.Cut.Corresponds.readiness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Zipper.Cut.Corresponds.readiness
