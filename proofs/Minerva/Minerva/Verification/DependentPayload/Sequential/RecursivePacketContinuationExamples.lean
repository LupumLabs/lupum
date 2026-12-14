import Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation

/-! The finite logical spine retains one existing actual generated return. -/

namespace Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuationExamples

open Aeneas Aeneas.Std Result CategoryTheory MinervaOrder
open Minerva.Affect.DependentCode Minerva.Affect.ScheduleBank
open FutureEvidence Refinement
open RecursivePacketContinuation
open scoped Classical

private def captures : Slice Bool := ⟨[], by simp⟩
private def guard : dependent_sequential.dispatcher.core.Term := .Parameter 0#usize
private def collected : dependent_payload.collection.Collection :=
  ⟨.One, _root_.DependentPayload.Collection.vector .One⟩
private def selected : dependent_payload.continuation.Selection := ⟨collected, .One false⟩
private def completed : dependent_payload.continuation.Completion :=
  ⟨collected, .One false, .One .One⟩

private def returned : ActualReturn.SuccessPrefix .One 5#usize guard 0#usize 1#usize
    true captures 8#usize completed 2#usize where
  collected := collected
  afterCollect := 3#usize
  decision := true
  selected := selected
  collectedReturned := by
    rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact]
    rfl
  guardReturned := by simp [guard, vav_core.core.evaluate]
  selectedReturned := rfl
  completedReturned := by
    rw [dependent_payload.continuation.Selection.finish, _root_.DependentPayload.Continuation.advance_exact]
    rfl

private def packet : ClosedContinuation.Packet := ClosedContinuation.Packet.ofPrefix returned
private abbrev origin : Expr := PacketContinuation.originExpr
private abbrev fill : Expr := .bitsFill origin (.bit true)
private abbrev pattern : Expr := .bitsPattern origin (.bit true) (.bit false)
private abbrev firstContext : Context := PacketContinuation.context ++ [⟨.bits, origin⟩]
private abbrev secondContext : Context := firstContext ++ [⟨.bits, origin⟩]

private def firstRead : Has firstContext origin (.read (.packet .ordinal)) :=
  PacketContinuation.originTyping.weaken_append [⟨.bits, origin⟩]
private def secondRead : Has secondContext origin (.read (.packet .ordinal)) :=
  firstRead.weaken_append [⟨.bits, origin⟩]

private def first : PacketContinuation.Program where
  raw := .choice (.emit 8 fill) (.gate 3 (.choice (.emit 5 pattern) (.emit 7 pattern)))
  context := PacketContinuation.contextFormed
  originTyping := PacketContinuation.originTyping
  formed := .choice (.emit (.bitsFill PacketContinuation.originTyping (.bit true)))
    (.gate (.choice (.emit (.bitsPattern PacketContinuation.originTyping (.bit true) (.bit false)))
      (.emit (.bitsPattern PacketContinuation.originTyping (.bit true) (.bit false)))))

private def remaining : Nested.Program firstContext where
  raw := .call .bits origin (.emit 2 (.field 1))
    (.call .bits origin (.emit 6 (.field 2)) .done)
  context := .append PacketContinuation.contextFormed first.originTyping
  formed := .call firstRead (.emit (.field rfl firstRead))
    (.call secondRead (.emit (.field rfl secondRead)) .done)

private def program : Program where
  raw := .call .bits origin first.raw remaining.raw
  context := PacketContinuation.contextFormed
  formed := .call first.originTyping first.formed remaining.formed

private def filled : Packet .bits := ⟨PacketContinuation.actualOrdinal packet, fun _ => true⟩
private def patterned : Packet .bits :=
  ⟨PacketContinuation.actualOrdinal packet, fun i => if i.val = 0 then true else false⟩

private def observe (result : ClosedContinuation.Packet ×
    LawfulPackets (program.raw.finalContext PacketContinuation.context)) : PacketContinuation.Answer :=
  ⟨result.1, result.2.lookup .bits 3 origin rfl⟩

/-- The original Packet still carries the exact actual caller return and selected ordinal. -/
theorem actual_generated_packet :
    dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
      ok (.Ok completed, 2#usize) ∧
      (CompletedPacketContext.snapshot packet).lookup .ordinal 0 .root rfl =
        (⟨(1 : Fin 3), (1 : Fin 3)⟩ : Packet .ordinal) :=
  ⟨packet.program_return, rfl⟩

/-- All three compiler occurrences survive; flattening takes the maximum along each call path. -/
theorem max_release_order_duplicates :
    Bank.map observe (run program packet) =
      [⟨8, ⟨packet, filled⟩⟩, ⟨6, ⟨packet, patterned⟩⟩, ⟨7, ⟨packet, patterned⟩⟩] := by
  rfl'

/-- The late first lexical answer remains first, and repeated answers remain repeated. -/
theorem ordered_endpoint_answers :
    ((run program packet).query 5).map observe = [] ∧
      ((run program packet).query 6).map observe = [⟨packet, patterned⟩] ∧
      ((run program packet).query 8).map observe =
        [⟨packet, filled⟩, ⟨packet, patterned⟩, ⟨packet, patterned⟩] := by
  constructor
  · rw [← Bank.query_map, max_release_order_duplicates]
    rfl'
  · constructor <;> rw [← Bank.query_map, max_release_order_duplicates] <;> rfl'

private def allFields (result : ClosedContinuation.Packet ×
    LawfulPackets (program.raw.finalContext PacketContinuation.context)) :=
  (result.1, result.2.root, result.2.lookup .ordinal 0 .root rfl,
    result.2.lookup .bits 1 origin rfl, result.2.lookup .bits 2 origin rfl,
    result.2.lookup .bits 3 origin rfl)

/-- Every intermediate whole packet and the original generated-return root remain present. -/
theorem complete_retained_fields :
    Bank.map allFields (run program packet) =
      [⟨8, (packet, (CompletedPacketContext.snapshot packet).root,
        PacketContinuation.actualOrdinal packet, filled, filled, filled)⟩,
       ⟨6, (packet, (CompletedPacketContext.snapshot packet).root,
        PacketContinuation.actualOrdinal packet, patterned, patterned, patterned)⟩,
       ⟨7, (packet, (CompletedPacketContext.snapshot packet).root,
        PacketContinuation.actualOrdinal packet, patterned, patterned, patterned)⟩] := by
  rfl'

private def filledSnapshot : LawfulPackets firstContext :=
  Nested.extend first.originTyping (CompletedPacketContext.snapshot packet) (fun _ => true)

private def patternedSnapshot : LawfulPackets firstContext :=
  Nested.extend first.originTyping (CompletedPacketContext.snapshot packet)
    (fun i => if i.val = 0 then true else false)

private def lastBits (snapshot : LawfulPackets (remaining.raw.finalContext firstContext)) :=
  snapshot.lookup .bits 3 origin rfl

/-- Equal widths and roots do not erase captured packet contents used by later calls. -/
theorem equal_width_different_snapshots :
    filled.1 = patterned.1 ∧ filled ≠ patterned ∧
      filledSnapshot.root = patternedSnapshot.root ∧
      (Nested.queryDen remaining.formed filledSnapshot 8).map lastBits = [filled] ∧
      (Nested.queryDen remaining.formed patternedSnapshot 8).map lastBits = [patterned] := by
  refine ⟨rfl, ?_, rfl, ?_, ?_⟩
  · intro same
    have functions : filled.2 = patterned.2 := eq_of_heq (Sigma.mk.inj same).2
    have impossible : true = false := congrFun functions (1 : Fin 2)
    cases impossible
  · rfl'
  · rfl'

end Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuationExamples

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuationExamples.actual_generated_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuationExamples.actual_generated_packet

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuationExamples.max_release_order_duplicates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuationExamples.max_release_order_duplicates

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuationExamples.ordered_endpoint_answers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuationExamples.ordered_endpoint_answers

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuationExamples.complete_retained_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuationExamples.complete_retained_fields

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuationExamples.equal_width_different_snapshots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuationExamples.equal_width_different_snapshots
