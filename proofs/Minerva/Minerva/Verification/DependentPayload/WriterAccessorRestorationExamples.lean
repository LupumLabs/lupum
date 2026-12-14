import Minerva.Verification.DependentPayload.WriterAccessorRestoration

/-! Packet and name controls for the retained accessor chain. -/

namespace Minerva.Verification.DependentPayload.WriterAccessorRestorationExamples

open Aeneas Aeneas.Std Result
open Minerva.Verification.Issy BorrowLoans
open Minerva.Verification.DependentPayload WriterAccessorRestoration

private def firstCompletion : dependent_payload.continuation.Completion :=
  ⟨⟨.One, _root_.DependentPayload.Collection.vector .One⟩, .One false, .One .One⟩

private def otherCompletion : dependent_payload.continuation.Completion :=
  ⟨⟨.Two, _root_.DependentPayload.Collection.vector .Two⟩, .Two .Zero, .Two .One⟩

private def firstPacket : dependent_writer.Packet :=
  ⟨Usize.ofNatCore 0 (Nat.two_pow_pos _), firstCompletion⟩

private def otherPacket : dependent_writer.Packet :=
  ⟨Usize.ofNatCore 2 (Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 32)
    (Nat.pow_le_pow_right (by decide) System.Platform.le_numBits)), otherCompletion⟩

private def names : Minerva.Process.Scoped.Handoff.Names := ⟨⟨7⟩, ⟨11⟩, by decide⟩
private def binding : WriterHandoff.Binding := ⟨names, firstPacket⟩

private theorem equalScalar :
    WriterModel.numeral firstCompletion = WriterModel.numeral otherCompletion := by
  apply UScalar.eq_of_val_eq
  rfl

/-- Equal generated scalar values do not identify complete packets at the selected child. -/
theorem equal_scalar_other_packet_rejected (n : Nat) (i s c b : U32) (frame : Context U32) :
    WriterCorrespondence.WrittenValid (WriterCorrespondence.written firstPacket) ∧
    WriterCorrespondence.WrittenValid (WriterCorrespondence.written otherPacket) ∧
    WriterModel.numeral firstPacket.completion = WriterModel.numeral otherPacket.completion ∧
    Realizes binding names.owner n i s c b frame (.written firstPacket)
      (LifecycleLoanFrames.current n i s (WriterModel.numeral firstPacket.completion) c b frame) ∧
    ¬ Realizes binding names.owner n i s c b frame (.written otherPacket)
      (LifecycleLoanFrames.current n i s (WriterModel.numeral firstPacket.completion) c b frame) := by
  refine ⟨WriterCorrespondence.written_valid _, WriterCorrespondence.written_valid _,
    equalScalar, ⟨binding.packetAt_bound, rfl⟩, ?_⟩
  rintro ⟨associated, _⟩
  have same : firstPacket = otherPacket :=
    Option.some.inj (binding.packetAt_bound.symm.trans associated)
  have indices := congrArg (fun packet : dependent_writer.Packet => packet.index.val) same
  change (0 : Nat) = 2 at indices
  cases indices

/-- A current scalar and child identity cannot replace the supplied logical name. -/
theorem foreign_name_rejected (bound : WriterHandoff.Binding)
    (foreign : Minerva.Process.Scoped.Origin) (different : foreign ≠ bound.names.owner)
    (n : Nat) (i s c b : U32) (frame context : Context U32) (state : WriterModel.State) :
    ¬ Realizes bound foreign n i s c b frame state context := by
  rintro ⟨associated, _⟩
  rw [bound.packetAt_unbound foreign different] at associated
  cases associated

/-- A different call's allocation offset cannot realize this call's written child. -/
theorem foreign_child_rejected (bound : WriterHandoff.Binding)
    (origin : Minerva.Process.Scoped.Origin) (packet : dependent_writer.Packet)
    (n other : Nat) (different : n ≠ other) (i s c b : U32) (frame : Context U32) :
    ¬ Realizes bound origin n i s c b frame (.written packet)
      (LifecycleLoanFrames.current other i s (WriterModel.numeral packet.completion) c b frame) := by
  rintro ⟨_, realized⟩
  have slot := congrArg (fun context : Context U32 => getLocal 3 context.locals) realized
  change some (Value.mutable (LifecycleLoanFrames.loan other 6)
      (.atom (WriterModel.numeral packet.completion))) =
    some (.mutable (LifecycleLoanFrames.loan n 6)
      (.atom (WriterModel.numeral packet.completion))) at slot
  have same := congrArg LoanId.index (Value.mutable.inj (Option.some.inj slot)).1
  change other + 6 = n + 6 at same
  exact different (by omega)

/-- The latest scalar survives child release; rebuilding a written record cannot restore
the consumed child to local 3. Parent cleanup still retains the original cell borrow. -/
theorem child_release_is_not_parent_cleanup (n : Nat) (i s c b : U32)
    (frame : Context U32) (allowed : LifecycleLoanFrames.FrameOK n frame) :
    endBorrow (LifecycleLoanFrames.loan n 6)
        (LifecycleLoanFrames.current n i s (WriterModel.numeral firstPacket.completion) c b frame) =
      some (LifecycleLoanFrames.childReleased n i s
        (WriterModel.numeral firstPacket.completion) c b frame) ∧
    endBorrow (LifecycleLoanFrames.loan n 6)
        (LifecycleLoanFrames.childReleased n i s
          (WriterModel.numeral firstPacket.completion) c b frame) = none ∧
    ¬ Realizes binding names.owner n i s c b frame (.written firstPacket)
      (LifecycleLoanFrames.childReleased n i s
        (WriterModel.numeral firstPacket.completion) c b frame) ∧
    restore (LifecycleLoanFrames.parentContinuation n)
        (LifecycleLoanFrames.childReleased n i s
          (WriterModel.numeral firstPacket.completion) c b frame) =
      some (LifecycleLoanFrames.restored n i s
        (WriterModel.numeral firstPacket.completion) c b frame) ∧
    (LifecycleLoanFrames.restored n i s (WriterModel.numeral firstPacket.completion) c b frame).roots =
      [LifecycleLoans.owner i s
        (.mutable (LifecycleLoanFrames.loan n 1) (.atom (WriterModel.numeral firstPacket.completion))) c b,
        .loan (LifecycleLoanFrames.loan n 1)] ++ frame.roots :=
  ⟨LifecycleLoanFrames.release_current n i s _ c b frame allowed,
    LifecycleLoanFrames.released_child_rejected n i s _ c b frame allowed,
    released_not_written binding names.owner firstPacket n i s c b frame,
    LifecycleLoanFrames.restore_parents n i s _ c b frame allowed, rfl⟩

end Minerva.Verification.DependentPayload.WriterAccessorRestorationExamples

/-- info: 'Minerva.Verification.DependentPayload.WriterAccessorRestorationExamples.equal_scalar_other_packet_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterAccessorRestorationExamples.equal_scalar_other_packet_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterAccessorRestorationExamples.foreign_name_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterAccessorRestorationExamples.foreign_name_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterAccessorRestorationExamples.foreign_child_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterAccessorRestorationExamples.foreign_child_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterAccessorRestorationExamples.child_release_is_not_parent_cleanup' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterAccessorRestorationExamples.child_release_is_not_parent_cleanup
