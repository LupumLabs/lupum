import Minerva.Verification.DependentPayload.WriterRestorationEvents

/-! Source-return and timing controls for the annotated restoration events. -/

namespace Minerva.Verification.DependentPayload.WriterRestorationEventsExamples

open Aeneas Aeneas.Std Result CategoryTheory
open Minerva.Process.Scoped
open Minerva.Verification.Issy BorrowLoans
open Minerva.Verification.DependentPayload WriterRestorationEvents

variable {input : dependent_payload.collection.Input} {capacity index remaining : Usize}
  {before : U32}

/-- The actual packet can already exist while returned evidence is still empty. -/
theorem no_early_witness (accepted : Accepted input capacity index remaining before)
    (names : Handoff.Names) (cut : Cut) (early : cut.val < 3) :
    (accepted.evidence names).app (homOfLE (show (0 : Cut) ≤ cut from Nat.zero_le cut.val)) = ∅ := by
  ext value
  constructor
  · intro member
    exact (Nat.not_le_of_gt early ((accepted.mem_evidence names _ value).mp member).1).elim
  · exact fun member => (Finset.notMem_empty value member).elim

theorem release_has_witness (accepted : Accepted input capacity index remaining before)
    (names : Handoff.Names) :
    accepted.witness names ∈ (accepted.evidence names).app Accepted.releaseArrow :=
  (accepted.mem_evidence names _ _).mpr ⟨by decide, rfl⟩

/-- The two event profiles disagree at child release, even with the identical scalar. -/
theorem child_before_parent (accepted : Accepted input capacity index remaining before)
    (cleanup : accepted.ReferenceCleanup) (names : Handoff.Names) :
    (accepted.cleanupEvidence cleanup names).app Accepted.releaseArrow = ∅ ∧
    accepted.evidence names ≠ accepted.cleanupEvidence cleanup names := by
  have empty : (accepted.cleanupEvidence cleanup names).app Accepted.releaseArrow = ∅ := rfl
  refine ⟨empty, ?_⟩
  intro same
  have member := release_has_witness accepted names
  rw [same, empty] at member
  exact Finset.notMem_empty _ member

/-- Every unrelated compartment survives, while the ended child and its still-suspended
parent are different occurrences in the retained chain. -/
theorem child_ended_parent_retained (accepted : Accepted input capacity index remaining before)
    (n : Nat) (i s c b : U32) (frame : Context U32)
    (allowed : LifecycleLoanFrames.FrameOK n frame) :
    let released := LifecycleLoanFrames.childReleased n i s accepted.written.writer.resource c b frame
    endBorrow (LifecycleLoanFrames.loan n 6) released = none ∧
      getLocal 3 released.locals = some .bottom ∧
      released.locals.drop 2 = frame.locals ∧ released.callers = frame.callers ∧
      released.dummies.drop 13 = frame.dummies ∧ released.roots.drop 2 = frame.roots ∧
      released.roots = [.loan (LifecycleLoanFrames.loan n 0), .loan (LifecycleLoanFrames.loan n 1)] ++
        frame.roots ∧
      released.dummies[2]? =
        some (.mutable (LifecycleLoanFrames.loan n 5) (.atom accepted.written.writer.resource)) := by
  exact ⟨LifecycleLoanFrames.released_child_rejected n i s _ c b frame allowed,
    rfl, (LifecycleLoanFrames.childReleased_frame n i s _ c b frame).1,
    (LifecycleLoanFrames.childReleased_frame n i s _ c b frame).2.1,
    (LifecycleLoanFrames.childReleased_frame n i s _ c b frame).2.2.1,
    (LifecycleLoanFrames.childReleased_frame n i s _ c b frame).2.2.2, rfl, rfl⟩

/-- Correct scalar data cannot substitute another logical name or packet. -/
theorem witness_retains_binding (accepted : Accepted input capacity index remaining before)
    (names : Handoff.Names) {cut : Cut} (f : (0 : Cut) ⟶ cut) (value : Accepted.Witness)
    (member : value ∈ (accepted.evidence names).app f) :
    (accepted.receipt.bind names).packetAt value.1 = some value.2.1 ∧
      value.2.2 = WriterModel.numeral value.2.1.completion := by
  obtain ⟨_, rfl⟩ := (accepted.mem_evidence names f value).mp member
  exact ⟨(accepted.receipt.bind names).packetAt_bound, accepted.latest⟩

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

/-- A real generated success, rather than a guessed Written record, constructs the
event and restores 1 through all three actual callbacks, replacing the old 91. -/
theorem actual_success (names : Handoff.Names) :
    ∃ accepted : Accepted .One 5#usize 0#usize 8#usize 91#u32,
      accepted.receipt = actualReceipt ∧
      dependent_writer.produce .One 5#usize 0#usize 8#usize 91#u32 =
        ok (.Ok accepted.receipt.owner, accepted.receipt.back, accepted.receipt.after) ∧
      dependent_writer.Produced.write accepted.receipt.owner =
        ok (.Written accepted.written, accepted.writeBack) ∧
      dependent_writer.Written.release accepted.written =
        ok (.Released accepted.receipt.owner.packet, accepted.releaseBack) ∧
      accepted.receipt.after = 2#usize ∧ accepted.written.writer.resource = 1#u32 ∧
      accepted.receipt.back
        (.Ok (accepted.writeBack (.Written (accepted.releaseBack (.Released accepted.receipt.owner.packet))))) =
          1#u32 ∧
      (accepted.evidence names).app (homOfLE (show (0 : Cut) ≤ 2 from by decide)) = ∅ ∧
      accepted.witness names ∈ (accepted.evidence names).app Accepted.releaseArrow := by
  obtain ⟨accepted, same⟩ := accepted_from_receipt actualReceipt
  have scalar : accepted.written.writer.resource = 1#u32 := by
    rw [accepted.latest, same]
    exact actualScalar
  have restored : accepted.receipt.back
      (.Ok (accepted.writeBack (.Written (accepted.releaseBack (.Released accepted.receipt.owner.packet))))) =
        1#u32 := by
    rw [accepted.restored, same]
    exact actualScalar
  exact ⟨accepted, same, accepted.receipt.returned, accepted.write_returned, accepted.release_returned,
    by rw [same]; rfl, scalar, restored, no_early_witness accepted names 2 (by decide),
    release_has_witness accepted names⟩

private theorem refusedRun :
    dependent_payload.continuation.run .Two 5#usize 4#usize 4#usize =
      ok (.Err (.Collection .Work), 4#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

/-- The actual error constructor, allowance and scalar callback survive refusal;
no annotation at any cut can manufacture a returned packet from it. -/
theorem actual_refusal (names : Handoff.Names) (cut : Cut) (value : Accepted.Witness) :
    dependent_writer.produce .Two 5#usize 4#usize 4#usize 91#u32 =
      ok (.Err (.Collection .Work), fun _ => 91#u32, 4#usize) ∧
    ¬ Returned .Two 5#usize 4#usize 4#usize 91#u32 names cut value := by
  have returned := WriterExecution.produce_refusal 91#u32 refusedRun
  exact ⟨returned, refusal_no_returned returned names cut value⟩

end Minerva.Verification.DependentPayload.WriterRestorationEventsExamples

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEventsExamples.no_early_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEventsExamples.no_early_witness

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEventsExamples.release_has_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEventsExamples.release_has_witness

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEventsExamples.child_before_parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEventsExamples.child_before_parent

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEventsExamples.child_ended_parent_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEventsExamples.child_ended_parent_retained

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEventsExamples.witness_retains_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEventsExamples.witness_retains_binding

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEventsExamples.actual_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEventsExamples.actual_success

/-- info: 'Minerva.Verification.DependentPayload.WriterRestorationEventsExamples.actual_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRestorationEventsExamples.actual_refusal
