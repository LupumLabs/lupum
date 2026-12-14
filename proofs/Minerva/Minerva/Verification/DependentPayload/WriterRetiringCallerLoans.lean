import Minerva.Verification.DependentPayload.WriterRetiringCaller
import Minerva.Verification.Issy.LifecycleLoanFrames

/-! The actual generated retiring-writer return agrees with the existing loan interpreter.
The atom sum represents every field of the canonical owner; it adds no owner carrier.
Entry supplies receiver/resource borrows and a fresh unrelated frame. Generated return
equations derive the packet, scalar and callbacks, not that entry or a native loan.
Explicit child release precedes ordered parent cleanup. The restored semantic root
is the encoding of the actual composed callback result. Source-route admission,
native custody, cancellation and unwinding remain separate boundaries. -/

namespace Minerva.Verification.DependentPayload.WriterRetiringCallerLoans

open Aeneas Aeneas.Std Result
open dependent_writer (Packet Written WriteOutcome)
open dependent_payload.collection (Input)
open issy_lifecycle.runtime (Retiring)
open issy_lifecycle.release.borrowed (Borrowed)
open Minerva.Verification.Issy BorrowLoans

/-- Disjoint field roles retain arbitrary state and capability values without an equality test. -/
abbrev Atom (S X : Type) := U32 ⊕ S ⊕ X ⊕ Unit

def Atom.scalar {S X : Type} (value : U32) : Atom S X := .inl value

def Atom.state {S X : Type} (value : S) : Atom S X := .inr (.inl value)

def Atom.capability {S X : Type} (value : X) : Atom S X := .inr (.inr (.inl value))

def Atom.brand {S X : Type} (value : Unit) : Atom S X := .inr (.inr (.inr value))

/-- The canonical owner, retaining its original resource borrow and all four owner fields. -/
def encodeOwner {S X : Type} (n : Nat) (owner : Retiring S (Borrowed U32 X)) : Value (Atom S X) :=
  LifecycleLoans.owner (Atom.scalar owner.incarnation) (Atom.state owner.state)
    (.mutable (LifecycleLoanFrames.loan n 1) (.atom (Atom.scalar owner.release.resource)))
    (Atom.capability owner.release.capability) (Atom.brand owner.brand)

theorem encodeOwner_injective {S X : Type} (n : Nat) :
    Function.Injective (encodeOwner (S := S) (X := X) n) := by
  intro left right represented
  rcases left with ⟨leftIncarnation, leftState, ⟨leftResource, leftCapability⟩, leftBrand⟩
  rcases right with ⟨rightIncarnation, rightState, ⟨rightResource, rightCapability⟩, rightBrand⟩
  cases leftBrand
  cases rightBrand
  simp_all [encodeOwner, LifecycleLoans.owner, Atom.scalar, Atom.state, Atom.capability, Atom.brand]

theorem encodeOwner_restoreResource {S X : Type} (n : Nat)
    (owner : Retiring S (Borrowed U32 X)) (latest : U32) :
    encodeOwner n (WriterRetiringCaller.restoreResource owner latest) =
      LifecycleLoans.owner (Atom.scalar owner.incarnation) (Atom.state owner.state)
        (.mutable (LifecycleLoanFrames.loan n 1) (.atom (Atom.scalar latest)))
        (Atom.capability owner.release.capability) (Atom.brand owner.brand) := rfl

/-- Actual caller success identifies both internal calls and the current accessor child.
No proposed Produced value, callback, current-context equation or loan/name binding is admitted. -/
theorem success_current {S X : Type} {input : Input}
    {capacity index remaining after : Usize} {owner : Retiring S (Borrowed U32 X)}
    {next : Written}
    {viewBack : core.result.Result WriteOutcome dependent_payload.continuation.Error →
      Retiring S (Borrowed U32 X)}
    {ownerBack : Retiring S (Borrowed U32 X) → Retiring S (Borrowed U32 X)}
    (returned : dependent_writer.write_from_retiring input capacity index remaining owner =
      ok (.Ok (.Written next), viewBack, ownerBack, after))
    (n : Nat) (frame : Context (Atom S X)) (allowed : LifecycleLoanFrames.FrameOK n frame) :
    ∃ writeBack,
      dependent_payload.continuation.run input capacity index remaining =
        ok (.Ok next.packet.completion, after) ∧
      next.packet.index = index ∧ WriterModel.Checked input next.packet ∧
      WriterCorrespondence.WrittenValid next ∧
      viewBack = WriterRetiringCaller.successViewBack owner next.packet ∧
      ownerBack = WriterRetiringCaller.resourceBack owner ∧
      (_root_.DependentPayload.Collection.required input).val < remaining.val ∧
      after.val = remaining.val - (_root_.DependentPayload.Collection.required input).val - 1 ∧
      dependent_writer.produce input capacity index remaining owner.release.resource =
        ok (.Ok (WriterCorrespondence.pending next.packet owner.release.resource),
          WriterCorrespondence.productionBack owner.release.resource, after) ∧
      dependent_writer.Produced.write (WriterCorrespondence.pending next.packet owner.release.resource) =
        ok (.Written next, writeBack) ∧
      let i := Atom.scalar (S := S) (X := X) owner.incarnation
      let s := Atom.state (S := S) (X := X) owner.state
      let c := Atom.capability (S := S) (X := X) owner.release.capability
      let b := Atom.brand (S := S) (X := X) owner.brand
      run LifecycleLoans.accessorCalls
          [.call 0 Issy.Lifecycle.ReferenceBodies.retiringDeclaration 1 3 []]
          (LifecycleLoanFrames.entry n i s (Atom.scalar owner.release.resource) c b frame) =
        some (LifecycleLoanFrames.current n i s (Atom.scalar owner.release.resource) c b frame) ∧
      LifecycleLoans.writeThrough 3 (.atom (Atom.scalar next.writer.resource))
          (LifecycleLoanFrames.current n i s (Atom.scalar owner.release.resource) c b frame) =
        some (LifecycleLoanFrames.current n i s (Atom.scalar next.writer.resource) c b frame) ∧
      target (LifecycleLoanFrames.current n i s (Atom.scalar next.writer.resource) c b frame)
          (.mutable (LifecycleLoanFrames.loan n 6) (.atom (Atom.scalar next.writer.resource))) =
        some (.root 1) ∧
      (WriterModel.State.written next.packet).obligation = some (.release next.packet) ∧
      ¬ WriterModel.Terminal (.written next.packet) := by
  obtain ⟨completion, actual, represented, view, resource, checked, enough, work⟩ :=
    WriterRetiringCaller.success_actual returned
  have same := WriteOutcome.Written.inj represented
  subst next
  subst viewBack
  subst ownerBack
  refine ⟨_, actual, rfl, checked, WriterCorrespondence.written_valid _, rfl, rfl,
    enough, work, WriterCorrespondence.produce_exact owner.release.resource actual,
    WriterCorrespondence.write_exact _ _,
    LifecycleLoanFrames.entry_runs n _ _ _ _ _ frame allowed,
    LifecycleLoanFrames.write_current n _ _ _ _ _ _ frame, ?_, rfl,
    WriterModel.written_not_terminal _⟩
  exact (LifecycleLoanFrames.current_lineage n _ _ _ _ _ frame allowed).2.2.1

/-- Explicit generated release and ordered semantic cleanup restore the same complete owner.
The final context keeps the original resource borrow live and every unrelated compartment. -/
theorem release_restores {S X : Type} {input : Input}
    {capacity index remaining after : Usize} {owner : Retiring S (Borrowed U32 X)}
    {next : Written}
    {viewBack : core.result.Result WriteOutcome dependent_payload.continuation.Error →
      Retiring S (Borrowed U32 X)}
    {ownerBack : Retiring S (Borrowed U32 X) → Retiring S (Borrowed U32 X)}
    (returned : dependent_writer.write_from_retiring input capacity index remaining owner =
      ok (.Ok (.Written next), viewBack, ownerBack, after))
    (n : Nat) (frame : Context (Atom S X)) (allowed : LifecycleLoanFrames.FrameOK n frame) :
    ∃ releaseBack,
      dependent_writer.Written.release next = ok (.Released next.packet, releaseBack) ∧
      let finalOwner := ownerBack (viewBack (.Ok (.Written (releaseBack (.Released next.packet)))))
      let restored := LifecycleLoanFrames.restored n
        (Atom.scalar finalOwner.incarnation) (Atom.state finalOwner.state)
        (Atom.scalar finalOwner.release.resource) (Atom.capability finalOwner.release.capability)
        (Atom.brand finalOwner.brand) frame
      finalOwner = WriterRetiringCaller.restoreResource owner next.writer.resource ∧
      ((((run LifecycleLoans.accessorCalls
          [.call 0 Issy.Lifecycle.ReferenceBodies.retiringDeclaration 1 3 []]
          (LifecycleLoanFrames.entry n (Atom.scalar owner.incarnation) (Atom.state owner.state)
            (Atom.scalar owner.release.resource) (Atom.capability owner.release.capability)
            (Atom.brand owner.brand) frame)).bind
        (LifecycleLoans.writeThrough 3 (.atom (Atom.scalar next.writer.resource)))).bind
        (endBorrow (LifecycleLoanFrames.loan n 6))).bind
        (restore (LifecycleLoanFrames.parentContinuation n))) = some restored ∧
      restored.roots = [encodeOwner n finalOwner, .loan (LifecycleLoanFrames.loan n 1)] ++ frame.roots ∧
      restored.locals.drop 2 = frame.locals ∧ restored.callers = frame.callers ∧
      restored.dummies.drop 13 = frame.dummies ∧ restored.roots.drop 2 = frame.roots ∧
      endBorrow (LifecycleLoanFrames.loan n 6)
        (LifecycleLoanFrames.childReleased n (Atom.scalar owner.incarnation) (Atom.state owner.state)
          (Atom.scalar next.writer.resource) (Atom.capability owner.release.capability)
          (Atom.brand owner.brand) frame) = none ∧
      endBorrow (LifecycleLoanFrames.loan n 6) restored = none := by
  obtain ⟨completion, _, represented, view, resource, _, _, _⟩ :=
    WriterRetiringCaller.success_actual returned
  have same := WriteOutcome.Written.inj represented
  subst next
  subst viewBack
  subst ownerBack
  refine ⟨fun _ => WriterCorrespondence.written ⟨index, completion⟩,
    WriterCorrespondence.release_exact _, ?_⟩
  dsimp only [WriterRetiringCaller.successViewBack, WriterRetiringCaller.resourceBack,
    WriterRetiringCaller.restoreResource]
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_,
    LifecycleLoanFrames.released_child_rejected n _ _ _ _ _ frame allowed,
    LifecycleLoanFrames.restored_child_rejected n _ _ _ _ _ frame allowed⟩
  · rw [LifecycleLoanFrames.entry_runs n _ _ _ _ _ frame allowed]
    simp only [Option.bind_some, LifecycleLoanFrames.write_current,
      LifecycleLoanFrames.release_current n _ _ _ _ _ frame allowed,
      LifecycleLoanFrames.restore_parents n _ _ _ _ _ frame allowed]
  · exact (LifecycleLoanFrames.restored_frame n _ _ _ _ _ frame).1
  · exact (LifecycleLoanFrames.restored_frame n _ _ _ _ _ frame).2.1
  · exact (LifecycleLoanFrames.restored_frame n _ _ _ _ _ frame).2.2.1
  · exact (LifecycleLoanFrames.restored_frame n _ _ _ _ _ frame).2.2.2

/-- Actual refusal preserves its complete producer prefix and restores the original owner.
The selected child is cleaned up without a write or a fabricated successful packet. -/
theorem refusal_restores {S X : Type} {input : Input}
    {capacity index remaining after : Usize} {owner : Retiring S (Borrowed U32 X)}
    {error : dependent_payload.continuation.Error}
    {viewBack : core.result.Result WriteOutcome dependent_payload.continuation.Error →
      Retiring S (Borrowed U32 X)}
    {ownerBack : Retiring S (Borrowed U32 X) → Retiring S (Borrowed U32 X)}
    (returned : dependent_writer.write_from_retiring input capacity index remaining owner =
      ok (.Err error, viewBack, ownerBack, after))
    (n : Nat) (frame : Context (Atom S X)) (allowed : LifecycleLoanFrames.FrameOK n frame) :
    dependent_payload.continuation.run input capacity index remaining = ok (.Err error, after) ∧
    _root_.DependentPayload.Continuation.OutcomeChecked input index (.Err error) ∧
    (∀ supplied, viewBack supplied = owner) ∧
    ownerBack = WriterRetiringCaller.resourceBack owner ∧
    (∀ supplied, ownerBack (viewBack supplied) = owner) ∧
    let finalOwner := ownerBack (viewBack (.Err error))
    let restored := LifecycleLoanFrames.restored n
      (Atom.scalar finalOwner.incarnation) (Atom.state finalOwner.state)
      (Atom.scalar finalOwner.release.resource) (Atom.capability finalOwner.release.capability)
      (Atom.brand finalOwner.brand) frame
    (((run LifecycleLoans.accessorCalls
        [.call 0 Issy.Lifecycle.ReferenceBodies.retiringDeclaration 1 3 []]
        (LifecycleLoanFrames.entry n (Atom.scalar owner.incarnation) (Atom.state owner.state)
          (Atom.scalar owner.release.resource) (Atom.capability owner.release.capability)
          (Atom.brand owner.brand) frame)).bind
      (endBorrow (LifecycleLoanFrames.loan n 6))).bind
      (restore (LifecycleLoanFrames.parentContinuation n))) = some restored ∧
    restored.roots = [encodeOwner n owner, .loan (LifecycleLoanFrames.loan n 1)] ++ frame.roots ∧
    restored.locals.drop 2 = frame.locals ∧ restored.callers = frame.callers ∧
    restored.dummies.drop 13 = frame.dummies ∧ restored.roots.drop 2 = frame.roots ∧
    endBorrow (LifecycleLoanFrames.loan n 6) restored = none := by
  obtain ⟨actual, view, resource, checked⟩ := WriterRetiringCaller.refusal_actual returned
  subst viewBack
  subst ownerBack
  refine ⟨actual, checked, fun _ => rfl, rfl, fun _ => rfl, ?_⟩
  dsimp only [WriterRetiringCaller.resourceBack, WriterRetiringCaller.restoreResource]
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_,
    LifecycleLoanFrames.restored_child_rejected n _ _ _ _ _ frame allowed⟩
  · rw [LifecycleLoanFrames.entry_runs n _ _ _ _ _ frame allowed]
    simp only [Option.bind_some,
      LifecycleLoanFrames.release_current n _ _ _ _ _ frame allowed,
      LifecycleLoanFrames.restore_parents n _ _ _ _ _ frame allowed]
  · exact (LifecycleLoanFrames.restored_frame n _ _ _ _ _ frame).1
  · exact (LifecycleLoanFrames.restored_frame n _ _ _ _ _ frame).2.1
  · exact (LifecycleLoanFrames.restored_frame n _ _ _ _ _ frame).2.2.1
  · exact (LifecycleLoanFrames.restored_frame n _ _ _ _ _ frame).2.2.2

end Minerva.Verification.DependentPayload.WriterRetiringCallerLoans

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.Atom' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.Atom

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.Atom.scalar' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.Atom.scalar

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.Atom.state' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.Atom.state

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.Atom.capability' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.Atom.capability

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.Atom.brand' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.Atom.brand

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.encodeOwner' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.encodeOwner

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.encodeOwner_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.encodeOwner_injective

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.encodeOwner_restoreResource' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.encodeOwner_restoreResource

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.success_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.success_current

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.release_restores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.release_restores

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.refusal_restores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerLoans.refusal_restores
