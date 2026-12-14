import Minerva.Verification.DependentPayload.WriterAccessorRestoration
import Minerva.Verification.DependentPayload.WriterHandoff

/-! Successful producer receipts derive packet/name association and the initial scalar.
The accessor execution is selected independently; a historical receipt authenticates
neither its current loan nor a native borrower. Normal refusal creates no packet;
outer failure or divergence supplies no receipt. Inherited choice stays in this leaf. -/

namespace Minerva.Verification.DependentPayload.WriterAccessorRestorationCompatibility

open Aeneas Aeneas.Std Result
open Minerva.Verification.Issy BorrowLoans
open Minerva.Verification.DependentPayload WriterAccessorRestoration

/-- Receipt laws derive the initial scalar and logical packet/name association.
The current chain itself is derived from the imported body execution. -/
theorem access_from_receipt
    {input : dependent_payload.collection.Input} {capacity index remaining : Usize}
    {before : U32} (receipt : WriterHandoff.Receipt input capacity index remaining before)
    (names : Minerva.Process.Scoped.Handoff.Names)
    (n : Nat) (i s c b : U32) (frame : Context U32)
    (allowed : LifecycleLoanFrames.FrameOK n frame) :
    WriterCorrespondence.ProducedValid receipt.owner ∧
    WriterModel.Checked input receipt.owner.packet ∧ receipt.owner.packet.index = index ∧
    (receipt.bind names).packetAt names.owner = some receipt.owner.packet ∧
    receipt.owner.writer.resource = before ∧
    run LifecycleLoans.accessorCalls
        [.call 0 Issy.Lifecycle.ReferenceBodies.retiringDeclaration 1 3 []]
        (LifecycleLoanFrames.entry n i s before c b frame) =
      some (LifecycleLoanFrames.current n i s before c b frame) ∧
    Realizes (receipt.bind names) names.owner n i s c b frame
      (.pending receipt.owner.packet receipt.owner.writer.resource)
      (LifecycleLoanFrames.current n i s before c b frame) := by
  have laws := receipt.laws
  obtain ⟨access, realized, _⟩ := access_from_association (receipt.bind names) names.owner
    receipt.owner.packet (receipt.bind names).packetAt_bound n i s before c b frame allowed
  exact ⟨laws.1, laws.2.2.1, laws.2.2.2.1, (receipt.bind names).packetAt_bound,
    laws.2.1, access, by simpa only [laws.2.1] using realized⟩

/-- A successful generated producer, both actual phase calls and the selected accessor
prefix agree at the same complete packet and exact scalar. -/
theorem complete_from_receipt
    {input : dependent_payload.collection.Input} {capacity index remaining : Usize}
    {before : U32} (receipt : WriterHandoff.Receipt input capacity index remaining before)
    (names : Minerva.Process.Scoped.Handoff.Names)
    (n : Nat) (i s c b : U32) (frame : Context U32)
    (allowed : LifecycleLoanFrames.FrameOK n frame) :
    ∃ next writeBack releaseBack,
      dependent_writer.Produced.write receipt.owner = ok (.Written next, writeBack) ∧
      dependent_writer.Written.release next = ok (.Released receipt.owner.packet, releaseBack) ∧
      next.packet = receipt.owner.packet ∧
      WriterModel.Checked input next.packet ∧ next.packet.index = index ∧
      next.writer.resource = WriterModel.numeral receipt.owner.packet.completion ∧
      receipt.back (.Ok (writeBack (.Written (releaseBack (.Released receipt.owner.packet))))) =
        WriterModel.numeral receipt.owner.packet.completion ∧
      run LifecycleLoans.accessorCalls
          [.call 0 Issy.Lifecycle.ReferenceBodies.retiringDeclaration 1 3 []]
          (LifecycleLoanFrames.entry n i s before c b frame) =
        some (LifecycleLoanFrames.current n i s before c b frame) ∧
      LifecycleLoans.writeThrough 3 (.atom next.writer.resource)
          (LifecycleLoanFrames.current n i s before c b frame) =
        some (LifecycleLoanFrames.current n i s next.writer.resource c b frame) ∧
      endBorrow (LifecycleLoanFrames.loan n 6)
          (LifecycleLoanFrames.current n i s next.writer.resource c b frame) =
        some (LifecycleLoanFrames.childReleased n i s next.writer.resource c b frame) ∧
      Realizes (receipt.bind names) names.owner n i s c b frame (.released receipt.owner.packet)
        (LifecycleLoanFrames.childReleased n i s next.writer.resource c b frame) ∧
      restore (LifecycleLoanFrames.parentContinuation n)
          (LifecycleLoanFrames.childReleased n i s next.writer.resource c b frame) =
        some (LifecycleLoanFrames.restored n i s next.writer.resource c b frame) ∧
      (LifecycleLoanFrames.restored n i s next.writer.resource c b frame).roots =
        [LifecycleLoans.owner i s
          (.mutable (LifecycleLoanFrames.loan n 1) (.atom next.writer.resource)) c b,
          .loan (LifecycleLoanFrames.loan n 1)] ++ frame.roots := by
  have laws := receipt.laws
  obtain ⟨next, writeBack, releaseBack, write, release, packet, scalar,
    access, update, endChild, realized, cleanup, roots, _, _⟩ :=
    complete_from_association receipt.owner laws.1 (receipt.bind names) names.owner
      (receipt.bind names).packetAt_bound n i s c b frame allowed
  obtain ⟨actualNext, actualWriteBack, actualReleaseBack, actualWrite, actualRelease,
    actualRestore, _, _, _, _⟩ := WriterCorrespondence.complete_from_return receipt.returned
  have writes := Result.ok.inj (write.symm.trans actualWrite)
  have sameNext : next = actualNext :=
    dependent_writer.WriteOutcome.Written.inj (congrArg Prod.fst writes)
  have sameWriteBack : writeBack = actualWriteBack := congrArg Prod.snd writes
  have sameReleaseBack : releaseBack = actualReleaseBack := by
    rw [sameNext] at release
    exact congrArg Prod.snd (Result.ok.inj (release.symm.trans actualRelease))
  have productionRestore :
      receipt.back (.Ok (writeBack (.Written (releaseBack (.Released receipt.owner.packet))))) =
        WriterModel.numeral receipt.owner.packet.completion := by
    rw [sameWriteBack, sameReleaseBack]
    exact actualRestore
  refine ⟨next, writeBack, releaseBack, write, release, packet, ?_, ?_, scalar,
    productionRestore, ?_, ?_, endChild, realized, cleanup, roots⟩
  · rw [packet]
    exact laws.2.2.1
  · rw [packet]
    exact laws.2.2.2.1
  · simpa only [laws.2.1] using access
  · simpa only [laws.2.1] using update

/-- Normal refusal has no successful receipt or created packet. The unchanged scalar
agrees with ending the already derived child and cleaning up its suspended parents. -/
theorem refusal_cleanup
    {input : dependent_payload.collection.Input} {capacity index remaining after : Usize}
    {error : dependent_payload.continuation.Error} (before : U32)
    (returned : dependent_payload.continuation.run input capacity index remaining =
      ok (.Err error, after))
    (n : Nat) (i s c b : U32) (frame : Context U32)
    (allowed : LifecycleLoanFrames.FrameOK n frame) :
    ∃ back,
      dependent_writer.produce input capacity index remaining before =
        ok (.Err error, back, after) ∧
      (∀ supplied, back supplied = before) ∧
      ¬ Nonempty (WriterHandoff.Receipt input capacity index remaining before) ∧
      ((run LifecycleLoans.accessorCalls
          [.call 0 Issy.Lifecycle.ReferenceBodies.retiringDeclaration 1 3 []]
          (LifecycleLoanFrames.entry n i s before c b frame)).bind
        (endBorrow (LifecycleLoanFrames.loan n 6))).bind
          (restore (LifecycleLoanFrames.parentContinuation n)) =
        some (LifecycleLoanFrames.restored n i s before c b frame) ∧
      (LifecycleLoanFrames.restored n i s before c b frame).roots =
        [LifecycleLoans.owner i s (.mutable (LifecycleLoanFrames.loan n 1) (.atom before)) c b,
          .loan (LifecycleLoanFrames.loan n 1)] ++ frame.roots := by
  have refusal := WriterExecution.produce_refusal before returned
  refine ⟨fun _ => before, refusal, fun _ => rfl, ?_, ?_, rfl⟩
  · rintro ⟨receipt⟩
    have contradiction := receipt.returned
    rw [refusal] at contradiction
    cases contradiction
  · rw [LifecycleLoanFrames.entry_runs n i s before c b frame allowed]
    simp only [Option.bind_some, LifecycleLoanFrames.release_current n i s before c b frame allowed,
      LifecycleLoanFrames.restore_parents n i s before c b frame allowed]

/-- Outer failure and divergence cannot supply a successful producer receipt. -/
theorem outer_results_have_no_receipt
    {input : dependent_payload.collection.Input} {capacity index remaining : Usize}
    {before : U32}
    (outer : dependent_writer.produce input capacity index remaining before = div ∨
      ∃ error, dependent_writer.produce input capacity index remaining before = fail error) :
    ¬ Nonempty (WriterHandoff.Receipt input capacity index remaining before) := by
  rintro ⟨receipt⟩
  rcases outer with diverged | ⟨error, failed⟩
  · rw [receipt.returned] at diverged
    cases diverged
  · rw [receipt.returned] at failed
    cases failed

private def actualCompletion : dependent_payload.continuation.Completion :=
  ⟨⟨.One, _root_.DependentPayload.Collection.vector .One⟩, .One false, .One .One⟩

private def actualPacket : dependent_writer.Packet := ⟨0#usize, actualCompletion⟩

private theorem actualRun :
    dependent_payload.continuation.run .One 5#usize 0#usize 8#usize =
      ok (.Ok actualCompletion, 2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private def actualReceipt : WriterHandoff.Receipt .One 5#usize 0#usize 8#usize 91#u32 where
  owner := WriterCorrespondence.pending actualPacket 91#u32
  back := WriterCorrespondence.productionBack 91#u32
  after := 2#usize
  returned := WriterCorrespondence.produce_exact 91#u32 actualRun

private theorem actualScalar : WriterModel.numeral actualCompletion = 1#u32 := by
  apply UScalar.eq_of_val_eq
  rfl

/-- Concrete successful producer contact retains its actual selected payload and advanced
child, and writes that child's numeral through the selected retained accessor chain. -/
theorem actual_success_contact (names : Minerva.Process.Scoped.Handoff.Names)
    (n : Nat) (i s c b : U32) (frame : Context U32)
    (allowed : LifecycleLoanFrames.FrameOK n frame) :
    ∃ receipt : WriterHandoff.Receipt .One 5#usize 0#usize 8#usize 91#u32,
    ∃ next writeBack releaseBack,
      dependent_writer.produce .One 5#usize 0#usize 8#usize 91#u32 =
        ok (.Ok receipt.owner, receipt.back, receipt.after) ∧
      receipt.owner.packet.completion.selected = .One false ∧
      receipt.owner.packet.completion.advanced = .One .One ∧ receipt.after = 2#usize ∧
      (receipt.bind names).packetAt names.owner = some receipt.owner.packet ∧
      dependent_writer.Produced.write receipt.owner = ok (.Written next, writeBack) ∧
      dependent_writer.Written.release next = ok (.Released receipt.owner.packet, releaseBack) ∧
      next.packet = receipt.owner.packet ∧ next.writer.resource = 1#u32 ∧
      receipt.back (.Ok (writeBack (.Written (releaseBack (.Released receipt.owner.packet))))) =
        1#u32 ∧
      getLocal 3 (LifecycleLoanFrames.current n i s next.writer.resource c b frame).locals =
        some (.mutable (LifecycleLoanFrames.loan n 6) (.atom 1#u32)) ∧
      ((((run LifecycleLoans.accessorCalls
          [.call 0 Issy.Lifecycle.ReferenceBodies.retiringDeclaration 1 3 []]
          (LifecycleLoanFrames.entry n i s 91#u32 c b frame)).bind
        (LifecycleLoans.writeThrough 3 (.atom 1#u32))).bind
        (endBorrow (LifecycleLoanFrames.loan n 6))).bind
        (restore (LifecycleLoanFrames.parentContinuation n))) =
        some (LifecycleLoanFrames.restored n i s 1#u32 c b frame) ∧
      (LifecycleLoanFrames.restored n i s 1#u32 c b frame).roots =
        [LifecycleLoans.owner i s (.mutable (LifecycleLoanFrames.loan n 1) (.atom 1#u32)) c b,
          .loan (LifecycleLoanFrames.loan n 1)] ++ frame.roots := by
  obtain ⟨next, writeBack, releaseBack, write, release, packet, _, _, scalar,
    productionRestore, access, update, endChild, _, cleanup, _⟩ :=
    complete_from_receipt actualReceipt names n i s c b frame allowed
  have target : next.writer.resource = 1#u32 := scalar.trans actualScalar
  refine ⟨actualReceipt, next, writeBack, releaseBack, actualReceipt.returned,
    rfl, rfl, rfl, (actualReceipt.bind names).packetAt_bound, write, release, packet, target,
    productionRestore.trans actualScalar, ?_, ?_, rfl⟩
  · rw [target]
    rfl
  · rw [target] at update endChild cleanup
    rw [access]
    simp only [Option.bind_some, update, endChild, cleanup]

private theorem actualRefusal :
    dependent_payload.continuation.run .Two 5#usize 4#usize 4#usize =
      ok (.Err (.Collection .Work), 4#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

/-- A concrete work refusal returns its real allowance and constant scalar callback,
creates no receipt, and leaves the existing accessor chain to unchanged-value cleanup. -/
theorem actual_refusal_contact (n : Nat) (i s c b : U32) (frame : Context U32)
    (allowed : LifecycleLoanFrames.FrameOK n frame) :
    ∃ back,
      dependent_writer.produce .Two 5#usize 4#usize 4#usize 91#u32 =
        ok (.Err (.Collection .Work), back, 4#usize) ∧
      (∀ supplied, back supplied = 91#u32) ∧
      ¬ Nonempty (WriterHandoff.Receipt .Two 5#usize 4#usize 4#usize 91#u32) ∧
      ((run LifecycleLoans.accessorCalls
          [.call 0 Issy.Lifecycle.ReferenceBodies.retiringDeclaration 1 3 []]
          (LifecycleLoanFrames.entry n i s 91#u32 c b frame)).bind
        (endBorrow (LifecycleLoanFrames.loan n 6))).bind
          (restore (LifecycleLoanFrames.parentContinuation n)) =
        some (LifecycleLoanFrames.restored n i s 91#u32 c b frame) ∧
      (LifecycleLoanFrames.restored n i s 91#u32 c b frame).roots =
        [LifecycleLoans.owner i s (.mutable (LifecycleLoanFrames.loan n 1) (.atom 91#u32)) c b,
          .loan (LifecycleLoanFrames.loan n 1)] ++ frame.roots :=
  refusal_cleanup 91#u32 actualRefusal n i s c b frame allowed

end Minerva.Verification.DependentPayload.WriterAccessorRestorationCompatibility

/-- info: 'Minerva.Verification.DependentPayload.WriterAccessorRestorationCompatibility.access_from_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterAccessorRestorationCompatibility.access_from_receipt

/-- info: 'Minerva.Verification.DependentPayload.WriterAccessorRestorationCompatibility.complete_from_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterAccessorRestorationCompatibility.complete_from_receipt

/-- info: 'Minerva.Verification.DependentPayload.WriterAccessorRestorationCompatibility.refusal_cleanup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterAccessorRestorationCompatibility.refusal_cleanup

/-- info: 'Minerva.Verification.DependentPayload.WriterAccessorRestorationCompatibility.outer_results_have_no_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterAccessorRestorationCompatibility.outer_results_have_no_receipt

/-- info: 'Minerva.Verification.DependentPayload.WriterAccessorRestorationCompatibility.actual_success_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterAccessorRestorationCompatibility.actual_success_contact

/-- info: 'Minerva.Verification.DependentPayload.WriterAccessorRestorationCompatibility.actual_refusal_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterAccessorRestorationCompatibility.actual_refusal_contact
