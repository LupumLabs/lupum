import Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext

/-! Canonical snapshots grounded in one actual generated normal return.
The bits answer is a certified pure result; it supplies no second native return
or same-run production lineage. All evidence stays in the existing input carriers. -/

namespace Minerva.Verification.DependentPayload.Sequential.CompletedPacketContextExamples

open Aeneas Aeneas.Std Result
open Minerva.Affect.DependentCode
open PacketContinuation CompletedPacketContext

private def captures : Slice Bool := ⟨[], by simp⟩

private def guard : dependent_sequential.dispatcher.core.Term := .Parameter 0#usize

private def collected : dependent_payload.collection.Collection :=
  ⟨.One, _root_.DependentPayload.Collection.vector .One⟩

private def selection : dependent_payload.continuation.Selection :=
  ⟨collected, .One true⟩

private def completion : dependent_payload.continuation.Completion :=
  ⟨collected, .One true, .One .Two⟩

private theorem collected_returned :
    dependent_payload.continuation.collect .One 5#usize 8#usize =
      ok (.Ok collected, 3#usize) := by
  rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact]
  rfl

private theorem selected_returned :
    dependent_payload.continuation.select collected 1#usize = ok (.Ok selection) := rfl

private theorem completed_returned :
    dependent_payload.continuation.Selection.finish selection 3#usize =
      ok (.Ok completion, 2#usize) := by
  rw [dependent_payload.continuation.Selection.finish, _root_.DependentPayload.Continuation.advance_exact]
  rfl

private def successWitness :
    ActualReturn.SuccessPrefix .One 5#usize guard 0#usize 1#usize false captures 8#usize
      completion 2#usize where
  collected := collected
  afterCollect := 3#usize
  decision := false
  selected := selection
  collectedReturned := collected_returned
  guardReturned := by simp [guard, vav_core.core.evaluate]
  selectedReturned := selected_returned
  completedReturned := completed_returned

private def packet : ClosedContinuation.Packet := ClosedContinuation.Packet.ofPrefix successWitness

private def ordinalValue : Packet .ordinal := ⟨(1 : Fin 3), ⟨2, by decide⟩⟩

private def patternExpr : Expr := .bitsPattern originExpr (.bit true) (.bit false)

private def patternTyping : Has context patternExpr (.value .bits originExpr) :=
  .bitsPattern originTyping (.bit true) (.bit false)

private def program : PacketContinuation.Program where
  raw := .emit 2 patternExpr
  context := contextFormed
  originTyping := originTyping
  formed := .emit patternTyping

private def summary : PacketContinuation.Summary packet program :=
  PacketContinuation.Summary.certified packet program

private def patterned : Packet .bits :=
  ⟨actualOrdinal packet, fun coordinate => if coordinate.val = 0 then true else false⟩

private def answer : PacketContinuation.Answer := ⟨packet, patterned⟩

private theorem answer_member : answer ∈ (PacketContinuation.answerBank summary).query 2 := by
  rw [PacketContinuation.tagged_query_sound]
  simp only [program, Scheduled.queryDen_emit]
  change answer ∈ [answer]
  exact List.mem_singleton_self answer

private def extended : LawfulPackets bitsContext := extendAnswer summary 2 answer answer_member

private def bitsTyping : Has bitsContext (.field 1) (.value .bits originExpr) :=
  .field rfl (originTyping.weaken_append [⟨.bits, originExpr⟩])

/-- The fixture is certified by the generated program equation, before any snapshot is formed. -/
theorem actual_generated_normal_return :
    dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
      ok (.Ok packet.completion, packet.after) ∧
      packet.completion = completion ∧ packet.after = 2#usize :=
  ⟨packet.program_return, rfl, rfl⟩

/-- The snapshot stores the selected descriptor and the exact returned advanced ordinal. -/
theorem snapshot_keeps_actual_ordinal :
    (snapshot packet).root = (1 : Fin 3) ∧
      (snapshot packet).lookup .ordinal 0 .root rfl = actualOrdinal packet ∧
      actualOrdinal packet = ordinalValue ∧
      (snapshot packet).eval originTyping = ordinalValue :=
  ⟨rfl, snapshot_ordinal packet, rfl, snapshot_origin packet⟩

/-- Replay certifies a pure answer associated with the existing complete producer packet. -/
theorem certified_answer_has_actual_parent :
    Scheduled.Replay.verify program.formed returnedEnv packet summary.bank summary.certificate = true ∧
      answer ∈ (PacketContinuation.answerBank summary).query 2 ∧
      answer.packet = packet ∧ answer.value.1 = actualOrdinal packet :=
  ⟨summary.accepted, answer_member, rfl, rfl⟩

/-- Extension retains both whole packets and reconstructs the existing tagged answer. -/
theorem extension_keeps_whole_answer :
    extended.root = (1 : Fin 3) ∧
      extended.lookup .ordinal 0 .root rfl = actualOrdinal packet ∧
      extended.lookup .bits 1 originExpr rfl = patterned ∧
      (⟨packet, extended.lookup .bits 1 originExpr rfl⟩ : PacketContinuation.Answer) = answer :=
  ⟨rfl, extendAnswer_ordinal summary 2 answer answer_member,
    extendAnswer_bits summary 2 answer answer_member,
    extendAnswer_answer summary 2 answer answer_member⟩

/-- The full vector and its width are retained at the actual advanced parent. -/
theorem exact_bits_coordinates_and_width :
    (extended.lookup .bits 1 originExpr rfl).2 (0 : Fin 3) = true ∧
      (extended.lookup .bits 1 originExpr rfl).2 (1 : Fin 3) = false ∧
      (extended.lookup .bits 1 originExpr rfl).2 (2 : Fin 3) = false ∧
      (extended.lookup .bits 1 originExpr rfl).1.2.val + 1 = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Restriction recovers the original packet data, root and earlier whole-packet evaluations. -/
theorem prefix_and_evaluation_retained :
    HEq (extended.take context.length).packets (snapshot packet).packets ∧
      (extended.take context.length).root = (snapshot packet).root ∧
      extended.eval (fieldTyping.weaken_append [⟨.bits, originExpr⟩]) = actualOrdinal packet ∧
      extended.eval (originTyping.weaken_append [⟨.bits, originExpr⟩]) = actualOrdinal packet ∧
      (extended.take 1).eval fieldTyping = (snapshot packet).eval fieldTyping :=
  ⟨extendAnswer_prefix_data summary 2 answer answer_member, rfl,
    (extendAnswer_eval_old summary 2 answer answer_member fieldTyping).trans (field_actual packet),
    (extendAnswer_eval_old summary 2 answer answer_member originTyping).trans (origin_actual packet),
    rfl⟩

/-- The bits declaration is unavailable through the original one-field snapshot. -/
theorem child_unavailable_before_extension :
    ¬ Nonempty (Has context (.field 1) (.value .bits originExpr)) := by
  intro ⟨has⟩
  cases has with
  | field lookup _ => simp [context] at lookup

/-- Fibre projection reconstructs the entire pure bits answer, including its actual parent. -/
theorem reconstruction_retains_whole_child :
    (⟨cast (domain_interpret .bits) (extended.eval bitsTyping.originRead),
      valueInFibre bitsTyping extended.env extended.env_laws ()⟩ : Packet .bits) = patterned :=
  extended.packet_reconstruct bitsTyping

private def wrongParent : Packet .ordinal := ⟨(2 : Fin 3), ⟨2, by decide⟩⟩

private def wrongBits : Packet .bits := ⟨wrongParent, fun _ => true⟩

/-- Equal emitted numerals and vector widths do not justify exchanging complete parents. -/
theorem equal_width_wrong_whole_parent_rejected :
    wrongParent.2.val = (actualOrdinal packet).2.val ∧
      wrongParent.2.val + 1 = (actualOrdinal packet).2.val + 1 ∧
      wrongBits.1 ≠ cast (domain_interpret .bits) ((snapshot packet).eval originTyping) := by
  refine ⟨rfl, rfl, ?_⟩
  intro same
  have descriptors := congrArg Sigma.fst same
  change (2 : Fin 3) = (1 : Fin 3) at descriptors
  exact (by decide : (2 : Fin 3) ≠ (1 : Fin 3)) descriptors

end Minerva.Verification.DependentPayload.Sequential.CompletedPacketContextExamples

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContextExamples.actual_generated_normal_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContextExamples.actual_generated_normal_return

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContextExamples.snapshot_keeps_actual_ordinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContextExamples.snapshot_keeps_actual_ordinal

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContextExamples.certified_answer_has_actual_parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContextExamples.certified_answer_has_actual_parent

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContextExamples.extension_keeps_whole_answer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContextExamples.extension_keeps_whole_answer

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContextExamples.exact_bits_coordinates_and_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContextExamples.exact_bits_coordinates_and_width

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContextExamples.prefix_and_evaluation_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContextExamples.prefix_and_evaluation_retained

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContextExamples.child_unavailable_before_extension' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContextExamples.child_unavailable_before_extension

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContextExamples.reconstruction_retains_whole_child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContextExamples.reconstruction_retains_whole_child

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContextExamples.equal_width_wrong_whole_parent_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContextExamples.equal_width_wrong_whole_parent_rejected
