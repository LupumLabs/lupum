import Minerva.Verification.DependentPayload.WriterCorrespondence
import Minerva.Verification.DependentPayload.WriterHandoff
import Minerva.Verification.Issy.LifecycleLoanFrames

/-! Generated scalar calls agree with a selected restricted-interpreter accessor run.
The complete packet has an explicit logical name association. Native writer extraction
does not retain the loan identity; this is no proof that the native writer used this
borrow, nor a claim about cancellation, unwinding or native custody. Child release and
ordered parent cleanup remain separate; the owner's original resource borrow remains. -/

namespace Minerva.Verification.DependentPayload.WriterAccessorRestoration

open Aeneas Aeneas.Std Result
open dependent_writer (Produced Written Packet)
open Minerva.Verification.Issy BorrowLoans

/-- The phase keeps the whole packet at one logical name and the real retained chain.
Release consumes only the accessor child; parent cleanup is a separate operation. -/
def Realizes (binding : WriterHandoff.Binding) (origin : Minerva.Process.Scoped.Origin)
    (n : Nat) (i s c b : U32) (frame : Context U32)
    (state : WriterModel.State) (context : Context U32) : Prop :=
  binding.packetAt origin = some state.packet ∧ match state with
    | .pending _ before => context = LifecycleLoanFrames.current n i s before c b frame
    | .written packet =>
        context = LifecycleLoanFrames.current n i s (WriterModel.numeral packet.completion) c b frame
    | .released packet =>
        context = LifecycleLoanFrames.childReleased n i s
          (WriterModel.numeral packet.completion) c b frame

/-- The imported body execution derives the current child; only logical packet association
is supplied independently. No current-context equation is assumed. -/
theorem access_from_association (binding : WriterHandoff.Binding)
    (origin : Minerva.Process.Scoped.Origin) (packet : Packet)
    (associated : binding.packetAt origin = some packet)
    (n : Nat) (i s before c b : U32) (frame : Context U32)
    (allowed : LifecycleLoanFrames.FrameOK n frame) :
    run LifecycleLoans.accessorCalls
        [.call 0 Issy.Lifecycle.ReferenceBodies.retiringDeclaration 1 3 []]
        (LifecycleLoanFrames.entry n i s before c b frame) =
      some (LifecycleLoanFrames.current n i s before c b frame) ∧
    Realizes binding origin n i s c b frame (.pending packet before)
      (LifecycleLoanFrames.current n i s before c b frame) ∧
    getLocal 3 (LifecycleLoanFrames.current n i s before c b frame).locals =
      some (.mutable (LifecycleLoanFrames.loan n 6) (.atom before)) :=
  ⟨LifecycleLoanFrames.entry_runs n i s before c b frame allowed,
    ⟨associated, rfl⟩, rfl⟩

/-- Actual generated writing agrees with writing local 3 of the derived accessor chain. -/
theorem write_agrees (owner : Produced) (valid : WriterCorrespondence.ProducedValid owner)
    (binding : WriterHandoff.Binding) (origin : Minerva.Process.Scoped.Origin)
    (n : Nat) (i s c b : U32) (frame context : Context U32)
    (realized : Realizes binding origin n i s c b frame
      (.pending owner.packet owner.writer.resource) context) :
    ∃ next back after,
      dependent_writer.Produced.write owner = ok (.Written next, back) ∧
      WriterCorrespondence.WrittenValid next ∧ next.packet = owner.packet ∧
      next.writer.resource = WriterModel.numeral owner.packet.completion ∧
      WriterModel.Step (.pending owner.packet owner.writer.resource) (.write owner.packet)
        (.written next.packet) ∧
      LifecycleLoans.writeThrough 3 (.atom next.writer.resource) context = some after ∧
      Realizes binding origin n i s c b frame (.written next.packet) after ∧
      getLocal 3 after.locals =
        some (.mutable (LifecycleLoanFrames.loan n 6) (.atom next.writer.resource)) ∧
      after.roots = [.loan (LifecycleLoanFrames.loan n 0),
        .loan (LifecycleLoanFrames.loan n 1)] ++ frame.roots ∧
      (back (.Written next)).writer.resource = next.writer.resource := by
  obtain ⟨next, back, equation, nextValid, packet, step, _, restoredValue⟩ :=
    WriterCorrespondence.write_refines owner valid
  obtain ⟨associated, realized⟩ := realized
  change context = LifecycleLoanFrames.current n i s owner.writer.resource c b frame at realized
  subst context
  have scalar : next.writer.resource = WriterModel.numeral owner.packet.completion := by
    rw [nextValid.2, packet]
  refine ⟨next, back, LifecycleLoanFrames.current n i s next.writer.resource c b frame,
    equation, nextValid, packet, scalar, step,
    LifecycleLoanFrames.write_current n i s owner.writer.resource next.writer.resource c b frame,
    ?_, rfl, rfl, restoredValue⟩
  exact ⟨by simpa only [WriterModel.State.packet, packet] using associated,
    by rw [nextValid.2]⟩

/-- Generated release agrees with ending the selected child, retaining every suspended parent. -/
theorem release_agrees (owner : Written) (valid : WriterCorrespondence.WrittenValid owner)
    (binding : WriterHandoff.Binding) (origin : Minerva.Process.Scoped.Origin)
    (n : Nat) (i s c b : U32) (frame context : Context U32)
    (allowed : LifecycleLoanFrames.FrameOK n frame)
    (realized : Realizes binding origin n i s c b frame (.written owner.packet) context) :
    ∃ packet back after,
      dependent_writer.Written.release owner = ok (.Released packet, back) ∧
      packet = owner.packet ∧
      WriterModel.Step (.written owner.packet) (.release owner.packet) (.released packet) ∧
      endBorrow (LifecycleLoanFrames.loan n 6) context = some after ∧
      Realizes binding origin n i s c b frame (.released packet) after ∧
      after.roots = [.loan (LifecycleLoanFrames.loan n 0),
        .loan (LifecycleLoanFrames.loan n 1)] ++ frame.roots ∧
      (back (.Released packet)).writer.resource = owner.writer.resource ∧
      endBorrow (LifecycleLoanFrames.loan n 6) after = none := by
  obtain ⟨packet, back, equation, same, step, restoredValue⟩ :=
    WriterCorrespondence.release_refines owner valid
  obtain ⟨associated, realized⟩ := realized
  change context = LifecycleLoanFrames.current n i s
    (WriterModel.numeral owner.packet.completion) c b frame at realized
  rw [← valid.2] at realized
  subst context
  refine ⟨packet, back, LifecycleLoanFrames.childReleased n i s owner.writer.resource c b frame,
    equation, same, step, LifecycleLoanFrames.release_current n i s owner.writer.resource c b frame
      allowed, ?_, rfl, restoredValue,
    LifecycleLoanFrames.released_child_rejected n i s owner.writer.resource c b frame allowed⟩
  exact ⟨by simpa only [WriterModel.State.packet, same] using associated,
    by rw [same, valid.2]⟩

/-- Ordered cleanup restores the owner and all unrelated frame compartments, while the
owner's original resource reference and its matching root loan remain live. -/
theorem cleanup_agrees (binding : WriterHandoff.Binding)
    (origin : Minerva.Process.Scoped.Origin) (packet : Packet)
    (n : Nat) (i s c b : U32) (frame context : Context U32)
    (allowed : LifecycleLoanFrames.FrameOK n frame)
    (realized : Realizes binding origin n i s c b frame (.released packet) context) :
    restore (LifecycleLoanFrames.parentContinuation n) context =
      some (LifecycleLoanFrames.restored n i s (WriterModel.numeral packet.completion) c b frame) ∧
    (LifecycleLoanFrames.restored n i s (WriterModel.numeral packet.completion) c b frame).roots =
      [LifecycleLoans.owner i s
        (.mutable (LifecycleLoanFrames.loan n 1) (.atom (WriterModel.numeral packet.completion))) c b,
        .loan (LifecycleLoanFrames.loan n 1)] ++ frame.roots := by
  obtain ⟨_, realized⟩ := realized
  change context = LifecycleLoanFrames.childReleased n i s
    (WriterModel.numeral packet.completion) c b frame at realized
  subst context
  exact ⟨LifecycleLoanFrames.restore_parents n i s (WriterModel.numeral packet.completion) c b frame
    allowed, rfl⟩

/-- Both generated scalar calls agree with the finite prefix derived from the imported
accessor bodies. The supplied association selects this execution, without native identity. -/
theorem complete_from_association (owner : Produced)
    (valid : WriterCorrespondence.ProducedValid owner)
    (binding : WriterHandoff.Binding) (origin : Minerva.Process.Scoped.Origin)
    (associated : binding.packetAt origin = some owner.packet)
    (n : Nat) (i s c b : U32) (frame : Context U32)
    (allowed : LifecycleLoanFrames.FrameOK n frame) :
    ∃ next writeBack releaseBack,
      dependent_writer.Produced.write owner = ok (.Written next, writeBack) ∧
      dependent_writer.Written.release next = ok (.Released owner.packet, releaseBack) ∧
      next.packet = owner.packet ∧
      next.writer.resource = WriterModel.numeral owner.packet.completion ∧
      run LifecycleLoans.accessorCalls
          [.call 0 Issy.Lifecycle.ReferenceBodies.retiringDeclaration 1 3 []]
          (LifecycleLoanFrames.entry n i s owner.writer.resource c b frame) =
        some (LifecycleLoanFrames.current n i s owner.writer.resource c b frame) ∧
      LifecycleLoans.writeThrough 3 (.atom next.writer.resource)
          (LifecycleLoanFrames.current n i s owner.writer.resource c b frame) =
        some (LifecycleLoanFrames.current n i s next.writer.resource c b frame) ∧
      endBorrow (LifecycleLoanFrames.loan n 6)
          (LifecycleLoanFrames.current n i s next.writer.resource c b frame) =
        some (LifecycleLoanFrames.childReleased n i s next.writer.resource c b frame) ∧
      Realizes binding origin n i s c b frame (.released owner.packet)
        (LifecycleLoanFrames.childReleased n i s next.writer.resource c b frame) ∧
      restore (LifecycleLoanFrames.parentContinuation n)
          (LifecycleLoanFrames.childReleased n i s next.writer.resource c b frame) =
        some (LifecycleLoanFrames.restored n i s next.writer.resource c b frame) ∧
      (LifecycleLoanFrames.restored n i s next.writer.resource c b frame).roots =
        [LifecycleLoans.owner i s
          (.mutable (LifecycleLoanFrames.loan n 1) (.atom next.writer.resource)) c b,
          .loan (LifecycleLoanFrames.loan n 1)] ++ frame.roots ∧
      (writeBack (.Written next)).writer.resource = next.writer.resource ∧
      (releaseBack (.Released owner.packet)).writer.resource = next.writer.resource := by
  obtain ⟨access, _, _⟩ := access_from_association binding origin owner.packet associated
    n i s owner.writer.resource c b frame allowed
  obtain ⟨next, writeBack, write, nextValid, packet, _, _, writeRestore⟩ :=
    WriterCorrespondence.write_refines owner valid
  obtain ⟨released, releaseBack, release, same, _, releaseRestore⟩ :=
    WriterCorrespondence.release_refines next nextValid
  have retained : released = owner.packet := same.trans packet
  have scalar : next.writer.resource = WriterModel.numeral owner.packet.completion := by
    rw [nextValid.2, packet]
  have finalRealized : Realizes binding origin n i s c b frame (.released owner.packet)
      (LifecycleLoanFrames.childReleased n i s next.writer.resource c b frame) :=
    ⟨associated, by rw [scalar]⟩
  refine ⟨next, writeBack, releaseBack, write, ?_, packet, scalar, access,
    LifecycleLoanFrames.write_current n i s owner.writer.resource next.writer.resource c b frame,
    LifecycleLoanFrames.release_current n i s next.writer.resource c b frame allowed, finalRealized,
    LifecycleLoanFrames.restore_parents n i s next.writer.resource c b frame allowed, rfl,
    writeRestore, ?_⟩
  · simpa only [retained] using release
  · simpa only [retained] using releaseRestore

/-- The consumed child cannot serve as the current written-phase realization. -/
theorem released_not_written (binding : WriterHandoff.Binding)
    (origin : Minerva.Process.Scoped.Origin) (packet : Packet)
    (n : Nat) (i s c b : U32) (frame : Context U32) :
    ¬ Realizes binding origin n i s c b frame (.written packet)
      (LifecycleLoanFrames.childReleased n i s (WriterModel.numeral packet.completion) c b frame) := by
  rintro ⟨_, realized⟩
  have slot := congrArg (fun context : Context U32 => getLocal 3 context.locals) realized
  change some (Value.bottom : Value U32) =
    some (.mutable (LifecycleLoanFrames.loan n 6) (.atom (WriterModel.numeral packet.completion)))
    at slot
  cases slot

end Minerva.Verification.DependentPayload.WriterAccessorRestoration

/-- info: 'Minerva.Verification.DependentPayload.WriterAccessorRestoration.Realizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterAccessorRestoration.Realizes

/-- info: 'Minerva.Verification.DependentPayload.WriterAccessorRestoration.access_from_association' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterAccessorRestoration.access_from_association

/-- info: 'Minerva.Verification.DependentPayload.WriterAccessorRestoration.write_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterAccessorRestoration.write_agrees

/-- info: 'Minerva.Verification.DependentPayload.WriterAccessorRestoration.release_agrees' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterAccessorRestoration.release_agrees

/-- info: 'Minerva.Verification.DependentPayload.WriterAccessorRestoration.cleanup_agrees' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterAccessorRestoration.cleanup_agrees

/-- info: 'Minerva.Verification.DependentPayload.WriterAccessorRestoration.complete_from_association' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterAccessorRestoration.complete_from_association

/-- info: 'Minerva.Verification.DependentPayload.WriterAccessorRestoration.released_not_written' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterAccessorRestoration.released_not_written
