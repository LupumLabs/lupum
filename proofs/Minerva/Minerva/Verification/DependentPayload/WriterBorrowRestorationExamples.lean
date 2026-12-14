import Minerva.Verification.DependentPayload.WriterBorrowRestoration

namespace Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples

open Aeneas Aeneas.Std
open Minerva.Verification.Issy BorrowLoans
open Minerva.Verification.DependentPayload WriterBorrowRestoration

private def firstCompletion : dependent_payload.continuation.Completion :=
  ⟨⟨.One, _root_.DependentPayload.Collection.vector .One⟩, .One false, .One .One⟩

private def otherCompletion : dependent_payload.continuation.Completion :=
  ⟨⟨.One, _root_.DependentPayload.Collection.vector .One⟩, .Two .Zero, .Two .One⟩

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

/-- The unrelated frame itself owns a different loan, even at an equal scalar. -/
def foreignFrame (value : U32) : Context U32 :=
  { locals := [(7, .mutable ⟨1⟩ (.atom value))]
    callers := [[(9, .atom value)]]
    dummies := [.atom value]
    roots := [.loan ⟨1⟩]
    next := 2 }

theorem foreign_compatible (value : U32) : Compatible ⟨0⟩ (foreignFrame value) := by
  refine ⟨rfl, by change (0 : Nat) < 2; decide, ?_⟩
  intro candidate member
  change candidate ∈ [Value.mutable ⟨1⟩ (.atom value), .atom value, .atom value, .loan ⟨1⟩]
    at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> rfl

/-- Every unrelated compartment survives both the write and explicit restoration. -/
theorem framed_restoration (before value : U32) :
    ((LifecycleLoans.writeThrough 0 (.atom value)
      (active ⟨0⟩ before (foreignFrame before))).bind (endBorrow ⟨0⟩)) =
        some (restored value (foreignFrame before)) := by
  rw [write_active]
  exact end_active _ _ _ (foreign_compatible before)

/-- The old tracked identity is absent after the transition, despite reusable equations. -/
theorem duplicate_restoration (value : U32) :
    endBorrow ⟨0⟩ (restored value (foreignFrame value)) = none :=
  end_restored _ _ _ (foreign_compatible value)

/-- Two occurrences of the tracked mutable authority are rejected, not collapsed. -/
theorem copied_borrow_rejected (value : U32) :
    endBorrow ⟨0⟩
      { locals := [(0, .mutable ⟨0⟩ (.atom value)), (1, .mutable ⟨0⟩ (.atom value))]
        callers := [], dummies := [], roots := [.loan ⟨0⟩], next := 1 } = none := rfl

/-- A foreign live identity can restore its own equal-valued cell, never this root. -/
theorem equal_scalar_foreign_root (value : U32) :
    (endBorrow ⟨1⟩ (active ⟨0⟩ value (foreignFrame value))).map Context.roots =
      some [.loan ⟨0⟩, .atom value] := rfl

theorem equal_scalar_foreign_rejected (value : U32) :
    endBorrow ⟨1⟩ (active ⟨0⟩ value (foreignFrame value)) ≠
      some (restored value (foreignFrame value)) := by
  intro same
  have roots := congrArg (Option.map Context.roots) same
  rw [equal_scalar_foreign_root] at roots
  cases roots

theorem absent_identity_rejected (value : U32) :
    endBorrow ⟨2⟩ (active ⟨0⟩ value (foreignFrame value)) = none := rfl

/-- Ordinary generated records alone cannot supply the compatible current context. -/
theorem copied_frame_incompatible (value : U32) :
    ¬ Compatible ⟨0⟩
      { locals := [(7, .mutable ⟨0⟩ (.atom value))]
        callers := [], dummies := [], roots := [], next := 1 } := by
  rintro ⟨_, _, clean⟩
  have collision := clean (.mutable ⟨0⟩ (.atom value)) (by simp [values])
  change true = false at collision
  cases collision

/-- Even two valid written records at one scalar cannot exchange complete packets
at the same supplied name/loan pair and current context. -/
theorem equal_completion_distinct_packet_rejected :
    WriterCorrespondence.WrittenValid (WriterCorrespondence.written firstPacket) ∧
    WriterCorrespondence.WrittenValid (WriterCorrespondence.written otherPacket) ∧
    WriterModel.numeral firstPacket.completion = WriterModel.numeral otherPacket.completion ∧
    (WriterModel.numeral firstPacket.completion).val = 1 ∧
    Realizes binding (names.owner, ⟨0⟩) (foreignFrame (WriterModel.numeral firstCompletion))
      (.written firstPacket) (active ⟨0⟩ (WriterModel.numeral firstCompletion)
        (foreignFrame (WriterModel.numeral firstCompletion))) ∧
    ¬ Realizes binding (names.owner, ⟨0⟩) (foreignFrame (WriterModel.numeral firstCompletion))
      (.written otherPacket) (active ⟨0⟩ (WriterModel.numeral firstCompletion)
        (foreignFrame (WriterModel.numeral firstCompletion))) := by
  refine ⟨WriterCorrespondence.written_valid _, WriterCorrespondence.written_valid _,
    equalScalar, rfl, ⟨binding.packetAt_bound, rfl⟩, ?_⟩
  rintro ⟨associated, _⟩
  have packets : firstPacket = otherPacket :=
    Option.some.inj (binding.packetAt_bound.symm.trans associated)
  have indices := congrArg (fun packet : dependent_writer.Packet => packet.index.val) packets
  change (0 : Nat) = 2 at indices
  cases indices

theorem foreign_name_rejected (bound : WriterHandoff.Binding)
    (foreign : Minerva.Process.Scoped.Origin) (different : foreign ≠ bound.names.owner)
    (id : LoanId) (frame current : Context U32) (state : WriterModel.State) :
    ¬ Realizes bound (foreign, id) frame state current := by
  rintro ⟨associated, _⟩
  rw [bound.packetAt_unbound foreign different] at associated
  cases associated

theorem foreign_loan_rejected (bound : WriterHandoff.Binding)
    (origin : Minerva.Process.Scoped.Origin) (id other : LoanId) (different : id ≠ other)
    (packet : dependent_writer.Packet) (frame : Context U32) :
    ¬ Realizes bound (origin, other) frame (.written packet)
      (active id (WriterModel.numeral packet.completion) frame) := by
  rintro ⟨_, realized⟩
  have locals := congrArg (fun context : Context U32 => getLocal 0 context.locals) realized
  change some (Value.mutable id (.atom (WriterModel.numeral packet.completion))) =
    some (Value.mutable other (.atom (WriterModel.numeral packet.completion))) at locals
  exact different (Value.mutable.inj (Option.some.inj locals)).1

end Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.foreignFrame' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.foreignFrame

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.foreign_compatible' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.foreign_compatible

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.framed_restoration' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.framed_restoration

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.duplicate_restoration' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.duplicate_restoration

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.copied_borrow_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.copied_borrow_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.equal_scalar_foreign_root' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.equal_scalar_foreign_root

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.equal_scalar_foreign_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.equal_scalar_foreign_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.absent_identity_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.absent_identity_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.copied_frame_incompatible' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.copied_frame_incompatible

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.equal_completion_distinct_packet_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.equal_completion_distinct_packet_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.foreign_name_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.foreign_name_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.foreign_loan_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestorationExamples.foreign_loan_rejected
