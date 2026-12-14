import Minerva.Verification.DependentPayload.WriterRetiringCallerLoans

/-! Actual caller contacts and identity-sensitive controls in the supplied loan interpretation.
Callback values remain reusable logical values; consumed contexts reject stale release. -/

namespace Minerva.Verification.DependentPayload.WriterRetiringCallerLoansExamples

open Aeneas Aeneas.Std Result
open dependent_writer (Packet Written WriteOutcome)
open dependent_payload.continuation (Completion)
open issy_lifecycle.runtime (Retiring)
open issy_lifecycle.release.borrowed (Borrowed)
open Minerva.Verification.Issy BorrowLoans
open WriterRetiringCallerLoans

private def owner : Retiring Bool (Borrowed U32 Bool) :=
  ⟨7#u32, true, ⟨91#u32, false⟩, ()⟩

private def finalOwner : Retiring Bool (Borrowed U32 Bool) :=
  ⟨7#u32, true, ⟨3#u32, false⟩, ()⟩

private def foreignOwner : Retiring Bool (Borrowed U32 Bool) :=
  ⟨99#u32, false, ⟨3#u32, true⟩, ()⟩

private def completion : Completion :=
  ⟨⟨.Two, _root_.DependentPayload.Collection.vector .Two⟩, .Two .Two, .Two .Three⟩

private def packet : Packet := ⟨4#usize, completion⟩

private theorem next_scalar : (WriterCorrespondence.written packet).writer.resource = 3#u32 := by
  apply UScalar.eq_of_val_eq
  rfl

private theorem run_success : dependent_payload.continuation.run .Two 5#usize 4#usize 9#usize =
    ok (.Ok completion, 3#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem caller_success :
    dependent_writer.write_from_retiring .Two 5#usize 4#usize 9#usize owner =
      ok (.Ok (.Written (WriterCorrespondence.written packet)),
        WriterRetiringCaller.successViewBack owner packet,
        WriterRetiringCaller.resourceBack owner, 3#usize) :=
  WriterRetiringCaller.success_exact owner run_success

private def i : Atom Bool Bool := Atom.scalar owner.incarnation
private def s : Atom Bool Bool := Atom.state owner.state
private def c : Atom Bool Bool := Atom.capability owner.release.capability
private def b : Atom Bool Bool := Atom.brand owner.brand
private def before : Atom Bool Bool := Atom.scalar 91#u32
private def value : Atom Bool Bool := Atom.scalar 3#u32

/-- Equal-valued live foreign identities occupy every unrelated compartment. -/
private def frame : Context (Atom Bool Bool) :=
  { locals := [(7, .mutable ⟨0⟩ (.atom value))]
    callers := [[(9, .mutable ⟨1⟩ (.atom value))]]
    dummies := [.mutable ⟨2⟩ (.atom value)]
    roots := [.loan ⟨0⟩, .loan ⟨1⟩, .loan ⟨2⟩]
    next := 3 }

private theorem frame_allowed : LifecycleLoanFrames.FrameOK 3 frame := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro index within candidate member
  have indices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨
      index = 4 ∨ index = 5 ∨ index = 6 := by omega
  change candidate ∈ [.mutable ⟨0⟩ (.atom value), .mutable ⟨1⟩ (.atom value),
    .mutable ⟨2⟩ (.atom value), .loan ⟨0⟩, .loan ⟨1⟩, .loan ⟨2⟩] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def entryContext := LifecycleLoanFrames.entry 3 i s before c b frame
private def currentContext := LifecycleLoanFrames.current 3 i s value c b frame
private def childReleasedContext := LifecycleLoanFrames.childReleased 3 i s value c b frame
private def restoredContext := LifecycleLoanFrames.restored 3 i s value c b frame
private def refusalContext := LifecycleLoanFrames.restored 3 i s before c b frame

private def successTrace :=
  (((run LifecycleLoans.accessorCalls
      [.call 0 Issy.Lifecycle.ReferenceBodies.retiringDeclaration 1 3 []] entryContext).bind
    (LifecycleLoans.writeThrough 3 (.atom value))).bind
    (endBorrow (LifecycleLoanFrames.loan 3 6))).bind
    (restore (LifecycleLoanFrames.parentContinuation 3))

private def refusalTrace :=
  ((run LifecycleLoans.accessorCalls
      [.call 0 Issy.Lifecycle.ReferenceBodies.retiringDeclaration 1 3 []] entryContext).bind
    (endBorrow (LifecycleLoanFrames.loan 3 6))).bind
    (restore (LifecycleLoanFrames.parentContinuation 3))

/-- The whole generated call fixes the packet, work and callbacks used in the restored root. -/
theorem actual_success_keeps_packet_and_restores_owner :
    ∃ viewBack ownerBack releaseBack,
      dependent_writer.write_from_retiring .Two 5#usize 4#usize 9#usize owner =
        ok (.Ok (.Written (WriterCorrespondence.written packet)), viewBack, ownerBack, 3#usize) ∧
      dependent_payload.continuation.run .Two 5#usize 4#usize 9#usize =
        ok (.Ok packet.completion, 3#usize) ∧
      packet.index = 4#usize ∧ WriterModel.Checked .Two packet ∧
      packet.completion.collected.values.val =
        [.One false, .One true, .Two .Zero, .Two .One, .Two .Two] ∧
      packet.completion.selected = .Two .Two ∧ packet.completion.advanced = .Two .Three ∧
      dependent_writer.Written.release (WriterCorrespondence.written packet) =
        ok (.Released packet, releaseBack) ∧
      ownerBack (viewBack (.Ok (.Written (releaseBack (.Released packet))))) = finalOwner ∧
      successTrace = some restoredContext ∧
      restoredContext.roots =
        [encodeOwner 3 finalOwner, .loan (LifecycleLoanFrames.loan 3 1)] ++ frame.roots ∧
      target currentContext (.mutable (LifecycleLoanFrames.loan 3 6) (.atom value)) = some (.root 1) ∧
      (3#usize).val = (9#usize).val - (_root_.DependentPayload.Collection.required .Two).val - 1 := by
  obtain ⟨_, actual, atIndex, checked, _, _, _, _, work, _, _, _, _, anchored, _, _⟩ :=
    success_current caller_success 3 frame frame_allowed
  obtain ⟨releaseBack, release, restoredOwner, trace, roots, _, _, _, _, _, _⟩ :=
    release_restores caller_success 3 frame frame_allowed
  have packet_eq : (WriterCorrespondence.written packet).packet = packet := rfl
  simp only [packet_eq] at actual atIndex checked release restoredOwner trace roots
  have callbacks : WriterRetiringCaller.resourceBack owner
      (WriterRetiringCaller.successViewBack owner packet
        (.Ok (.Written (releaseBack (.Released packet))))) = finalOwner := by
    calc
      _ = WriterRetiringCaller.restoreResource owner
        (WriterCorrespondence.written packet).writer.resource := restoredOwner
      _ = finalOwner := by rw [next_scalar]; rfl
  rw [callbacks] at trace roots
  refine ⟨WriterRetiringCaller.successViewBack owner packet, WriterRetiringCaller.resourceBack owner,
    releaseBack, caller_success, actual, atIndex, checked, rfl, rfl, rfl,
    release, callbacks, ?_, roots, ?_, work⟩
  · simpa only [next_scalar, successTrace, entryContext, restoredContext,
      i, s, c, b, before, value, owner, finalOwner] using trace
  · simpa only [next_scalar, currentContext, i, s, c, b, value] using anchored

private theorem run_work_refusal :
    dependent_payload.continuation.run .Two 5#usize 4#usize 4#usize =
      ok (.Err (.Collection .Work), 4#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem run_tail_refusal :
    dependent_payload.continuation.run .Two 5#usize 4#usize 5#usize =
      ok (.Err (.Tail ⟨.Two, _root_.DependentPayload.Collection.vector .Two⟩ (.Two .Two)),
        0#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

/-- Both actual refusal prefixes retain the original owner and use unchanged-value cleanup. -/
theorem normal_refusals_clean_original_owner :
    ∃ viewBack ownerBack,
      dependent_writer.write_from_retiring .Two 5#usize 4#usize 4#usize owner =
        ok (.Err (.Collection .Work), viewBack, ownerBack, 4#usize) ∧
      dependent_writer.write_from_retiring .Two 5#usize 4#usize 5#usize owner =
        ok (.Err (.Tail ⟨.Two, _root_.DependentPayload.Collection.vector .Two⟩ (.Two .Two)),
          viewBack, ownerBack, 0#usize) ∧
      dependent_payload.continuation.run .Two 5#usize 4#usize 5#usize =
        ok (.Err (.Tail ⟨.Two, _root_.DependentPayload.Collection.vector .Two⟩ (.Two .Two)),
          0#usize) ∧
      (∀ supplied, viewBack supplied = owner) ∧
      (∀ supplied, ownerBack (viewBack supplied) = owner) ∧
      refusalTrace = some refusalContext ∧
      refusalContext.roots = [encodeOwner 3 owner, .loan (LifecycleLoanFrames.loan 3 1)] ++ frame.roots ∧
      endBorrow (LifecycleLoanFrames.loan 3 6) refusalContext = none := by
  have workReturn := WriterRetiringCaller.refusal_exact owner run_work_refusal
  have tailReturn := WriterRetiringCaller.refusal_exact owner run_tail_refusal
  obtain ⟨_, _, view, _, callbacks, trace, roots, _, _, _, _, repeated⟩ :=
    refusal_restores workReturn 3 frame frame_allowed
  have actualTail := (refusal_restores tailReturn 3 frame frame_allowed).1
  exact ⟨fun _ => owner, WriterRetiringCaller.resourceBack owner,
    workReturn, tailReturn, actualTail, view, callbacks, trace, roots, repeated⟩

/-- Callback restoration does not recreate the already consumed current child. -/
theorem callbacks_do_not_recreate_consumed_child :
    WriterRetiringCaller.resourceBack owner
        (WriterRetiringCaller.successViewBack owner packet
          (.Ok (.Written (WriterCorrespondence.written packet)))) = finalOwner ∧
    endBorrow (LifecycleLoanFrames.loan 3 6) childReleasedContext = none ∧
    endBorrow (LifecycleLoanFrames.loan 3 6) restoredContext = none ∧
    getLocal 3 restoredContext.locals = some .bottom ∧
    getLocal 3 currentContext.locals =
      some (.mutable (LifecycleLoanFrames.loan 3 6) (.atom value)) := by
  refine ⟨?_, LifecycleLoanFrames.released_child_rejected 3 i s value c b frame frame_allowed,
    LifecycleLoanFrames.restored_child_rejected 3 i s value c b frame frame_allowed, rfl, rfl⟩
  change WriterRetiringCaller.restoreResource owner
    (WriterCorrespondence.written packet).writer.resource = finalOwner
  rw [next_scalar]
  rfl

/-- Ending an equal-valued foreign identity changes only its own root and leaves the selected child live. -/
theorem wrong_identity_restores_only_foreign_root :
    (endBorrow ⟨0⟩ currentContext).map Context.roots =
      some [.loan (LifecycleLoanFrames.loan 3 0), .loan (LifecycleLoanFrames.loan 3 1),
        .atom value, .loan ⟨1⟩, .loan ⟨2⟩] ∧
    (endBorrow ⟨0⟩ currentContext).map (fun context => getLocal 3 context.locals) =
      some (some (.mutable (LifecycleLoanFrames.loan 3 6) (.atom value))) := ⟨rfl, rfl⟩

/-- Scalar equality cannot identify an owner with different incarnation, state and capability. -/
theorem equal_scalar_foreign_owner_rejected :
    foreignOwner.release.resource = finalOwner.release.resource ∧
    WriterRetiringCaller.resourceBack owner foreignOwner = finalOwner ∧
    encodeOwner 3 foreignOwner ≠ encodeOwner 3 finalOwner := by
  refine ⟨rfl, rfl, ?_⟩
  intro same
  have owners := encodeOwner_injective 3 same
  have incarnations := congrArg (fun owner => owner.incarnation.val) owners
  change 99 = 7 at incarnations
  cases incarnations

/-- The retained parent loans reject cleanup before their selected child has ended. -/
theorem parent_cleanup_requires_child_release :
    restore (LifecycleLoanFrames.parentContinuation 3) currentContext = none ∧
    endBorrow (LifecycleLoanFrames.loan 3 4) childReleasedContext = none := ⟨rfl, rfl⟩

theorem all_unrelated_compartments_preserved :
    restoredContext.locals.drop 2 = frame.locals ∧ restoredContext.callers = frame.callers ∧
    restoredContext.dummies.drop 13 = frame.dummies ∧ restoredContext.roots.drop 2 = frame.roots :=
  LifecycleLoanFrames.restored_frame 3 i s value c b frame

end Minerva.Verification.DependentPayload.WriterRetiringCallerLoansExamples

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerLoansExamples.actual_success_keeps_packet_and_restores_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerLoansExamples.actual_success_keeps_packet_and_restores_owner

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerLoansExamples.normal_refusals_clean_original_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerLoansExamples.normal_refusals_clean_original_owner

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerLoansExamples.callbacks_do_not_recreate_consumed_child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerLoansExamples.callbacks_do_not_recreate_consumed_child

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerLoansExamples.wrong_identity_restores_only_foreign_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerLoansExamples.wrong_identity_restores_only_foreign_root

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerLoansExamples.equal_scalar_foreign_owner_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerLoansExamples.equal_scalar_foreign_owner_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerLoansExamples.parent_cleanup_requires_child_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerLoansExamples.parent_cleanup_requires_child_release

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCallerLoansExamples.all_unrelated_compartments_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCallerLoansExamples.all_unrelated_compartments_preserved
