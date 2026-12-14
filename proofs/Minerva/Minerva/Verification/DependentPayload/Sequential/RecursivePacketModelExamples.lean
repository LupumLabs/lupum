import Minerva.Verification.DependentPayload.Sequential.RecursivePacketModel

/-! A genuine existing generated-return Packet supplies the chosen model term.
The two scheduled answers below are logical occurrences, not additional native calls. -/

namespace Minerva.Verification.DependentPayload.Sequential.RecursivePacketModelExamples

open Aeneas Aeneas.Std Result CategoryTheory MinervaOrder FunctorToTypesSlice
open Minerva.Affect.DependentCode Minerva.Affect.ScheduleBank
open FutureEvidence Refinement RecursivePacketModel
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
private def program : RecursivePacketContinuation.Program where
  raw := .call .bits origin (.choice (.emit 8 fill) (.emit 4 fill)) .done
  context := PacketContinuation.contextFormed
  formed := .call PacketContinuation.originTyping
    (.choice (.emit (.bitsFill PacketContinuation.originTyping (.bit true)))
      (.emit (.bitsFill PacketContinuation.originTyping (.bit true)))) .done
private def filled : Packet .bits := ⟨PacketContinuation.actualOrdinal packet, fun _ => true⟩
private def observe (answer : ResultValues program) : PacketContinuation.Answer :=
  ⟨answer.1, answer.2.lookup .bits 1 origin rfl⟩

private abbrev rootValues : Nat ⥤ Type := (Functor.const Nat).obj Bool
private abbrev outer : Minerva.Affect.Formation.Tail rootValues := .assignment
private noncomputable def point : (totalFunctor outer.context).Elements :=
  ⟨0, ⟨Behavior.pure false, { app _ _ _ := 11, coherent _ _ _ _ := rfl }⟩⟩
private noncomputable def futurePoint : (totalFunctor outer.context).Elements :=
  ⟨8, (totalFunctor outer.context).map (homOfLE (show 0 ≤ 8 by decide)) point.2⟩
private noncomputable def futureArrow : point ⟶ futurePoint :=
  CategoryOfElements.homMk _ _ (homOfLE (show 0 ≤ 8 by decide)) rfl
private def finalSnapshot : LawfulPackets (program.raw.finalContext PacketContinuation.context) :=
  Nested.extend PacketContinuation.originTyping (CompletedPacketContext.snapshot packet) (fun _ => true)
private def answer : ResultValues program := ⟨packet, finalSnapshot⟩
private theorem answer_queried :
    answer ∈ (RecursivePacketContinuation.run program packet).query 8 := by
  have same : (RecursivePacketContinuation.run program packet).query 8 = [answer, answer] := by rfl'
  rw [same]
  exact List.mem_cons_self ..

/-- The fixture carries the original successful generated call and its complete advanced ordinal. -/
theorem genuine_generated_packet :
    dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
      ok (.Ok completed, 2#usize) ∧
      (CompletedPacketContext.snapshot packet).lookup .ordinal 0 .root rfl =
        (⟨(1 : Fin 3), (1 : Fin 3)⟩ : Packet .ordinal) :=
  ⟨packet.program_return, rfl⟩

/-- Source occurrence order and duplicate answers remain visible before finite-set observation. -/
theorem ordered_logical_occurrences :
    Bank.map observe (RecursivePacketContinuation.run program packet) =
      [⟨8, ⟨packet, filled⟩⟩, ⟨4, ⟨packet, filled⟩⟩] := by
  rfl'

theorem complete_ordered_queries :
    ((RecursivePacketContinuation.run program packet).query 4).map observe = [⟨packet, filled⟩] ∧
      ((RecursivePacketContinuation.run program packet).query 8).map observe =
        [⟨packet, filled⟩, ⟨packet, filled⟩] := by
  constructor <;> rw [← Bank.query_map, ordered_logical_occurrences] <;> rfl'

/-- The actual retained Packet instantiates full profile equality, including every future arrow. -/
theorem actual_packet_model_profile :
    profile program outer point packet =
      (RecursivePacketContinuation.call program outer).map.app point packet :=
  profile_eq_call program outer point packet

private theorem answer_supported : answer ∈ (profile program outer point packet).app futureArrow :=
  (congrArg (fun supported => answer ∈ supported)
    (profile_future program outer futureArrow packet)).mpr (List.mem_toFinset.mpr answer_queried)

/-- The model releases a real logical answer in the future while its current support is empty. -/
theorem model_delayed_answer :
    (profile program outer point packet).app (𝟙 point) = ∅ ∧
      answer ∈ (profile program outer point packet).app futureArrow := by
  constructor
  · rw [profile_future]
    rfl'
  · exact answer_supported

/-- A supported answer names a retained source event and the same initial generated return. -/
theorem model_support_actual_return :
    ∃ event ∈ RecursivePacketContinuation.run program packet,
      event.release ≤ 8 ∧ event.value = answer ∧ answer.1 = packet ∧
        dependent_sequential.Program.run answer.1.call.program answer.1.call.head answer.1.call.before =
          ok (.Ok packet.completion, packet.after) :=
  profile_actual_occurrence program outer futureArrow packet answer_supported

end Minerva.Verification.DependentPayload.Sequential.RecursivePacketModelExamples

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketModelExamples.genuine_generated_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketModelExamples.genuine_generated_packet

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketModelExamples.ordered_logical_occurrences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketModelExamples.ordered_logical_occurrences

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketModelExamples.complete_ordered_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketModelExamples.complete_ordered_queries

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketModelExamples.actual_packet_model_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketModelExamples.actual_packet_model_profile

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketModelExamples.model_delayed_answer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketModelExamples.model_delayed_answer

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketModelExamples.model_support_actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketModelExamples.model_support_actual_return
