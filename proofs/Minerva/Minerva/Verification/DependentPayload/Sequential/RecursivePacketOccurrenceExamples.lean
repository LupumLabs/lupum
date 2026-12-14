import Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences

/-! Two equal captured children retain distinct logical source positions beside
one exact existing actual return. The later call copies a whole lexical field. -/

namespace Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrenceExamples

open Aeneas Aeneas.Std Result
open Minerva.Affect.DependentCode Minerva.Affect.ScheduleBank
open RecursivePacketOccurrences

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
private abbrev firstContext : Context := PacketContinuation.context ++ [⟨.bits, origin⟩]

private def source : Scheduled.Code := .joinCaptured [(5, .emit 2 fill), (5, .emit 2 fill)]

private def sourceFormed : Scheduled.Formed PacketContinuation.context .bits origin source :=
  .joinCaptured (by
    intro child member
    have same : child = (5, Scheduled.Code.emit 2 fill) := by simpa [source] using member
    cases same
    exact .emit (.bitsFill PacketContinuation.originTyping (.bit true)))

private def firstRead : Has firstContext origin (.read (.packet .ordinal)) :=
  PacketContinuation.originTyping.weaken_append [⟨.bits, origin⟩]

private def body : Nested.Formed firstContext (.call .bits origin (.emit 3 (.field 1)) .done) :=
  .call firstRead (.emit (.field rfl firstRead)) .done

private def program : RecursivePacketContinuation.Program where
  raw := .call .bits origin source (.call .bits origin (.emit 3 (.field 1)) .done)
  context := PacketContinuation.contextFormed
  formed := .call PacketContinuation.originTyping sourceFormed body

private def firstSite : Scheduled.Site source := .captured (0 : Fin 2) .emit
private def secondSite : Scheduled.Site source := .captured (1 : Fin 2) .emit
private def firstWitness : Witness program packet := ⟨(firstSite, (.emit, ()))⟩
private def secondWitness : Witness program packet := ⟨(secondSite, (.emit, ()))⟩
private def bits : Packet .bits := ⟨PacketContinuation.actualOrdinal packet, fun _ => true⟩

/-- The fixture is an actual generated caller return with its complete advancement. -/
theorem actual_generated_packet :
    dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
      ok (.Ok completed, 2#usize) ∧
    (CompletedPacketContext.snapshot packet).lookup .ordinal 0 .root rfl =
      (⟨(1 : Fin 3), (1 : Fin 3)⟩ : Packet .ordinal) :=
  ⟨packet.program_return, rfl⟩

/-- Equal captured sources have different Fin positions and different complete traces. -/
theorem named_duplicate_paths :
    firstSite ≠ secondSite ∧ firstWitness.trace ≠ secondWitness.trace ∧
      firstWitness.final = secondWitness.final := by
  have different : firstSite ≠ secondSite := by
    intro same
    cases same
  refine ⟨different, ?_, ?_⟩
  · intro same
    exact different (congrArg Prod.fst same)
  · rfl

/-- Both source rows survive in source order before erasure; exact erasure is the old bank. -/
theorem duplicate_bank :
    run program packet = [⟨5, (packet, firstWitness)⟩, ⟨5, (packet, secondWitness)⟩] ∧
      Bank.map erase (run program packet) = RecursivePacketContinuation.run program packet := by
  exact ⟨by rfl', erase_run program packet⟩

/-- Endpoint filtering keeps both equal answers and agrees with the existing query at every clock. -/
theorem ordered_endpoint_answers :
    (run program packet).query 4 = [] ∧
      (run program packet).query 5 = [(packet, firstWitness), (packet, secondWitness)] ∧
      ((run program packet).query 5).map erase =
        [(packet, firstWitness.final), (packet, firstWitness.final)] ∧
      ∀ endpoint, ((run program packet).query endpoint).map erase =
        (RecursivePacketContinuation.run program packet).query endpoint := by
  rw [duplicate_bank.1]
  refine ⟨by rfl', by rfl', ?_, ?_⟩
  · rfl'
  · intro endpoint
    rw [← duplicate_bank.1]
    exact query_run program packet endpoint

/-- The whole initial prefix and the selected first lexical packet remain available. -/
theorem whole_prefix_retention :
    firstWitness.prefix 0 = CompletedPacketContext.snapshot packet ∧
      firstWitness.prefix 1 = secondWitness.prefix 1 ∧
      (firstWitness.prefix 1).lookup .ordinal 0 .root rfl = PacketContinuation.actualOrdinal packet ∧
      (firstWitness.prefix 1).lookup .bits 1 origin rfl = bits ∧
      (firstWitness.prefix 1).lookup .bits 1 origin rfl =
        Scheduled.evalSite sourceFormed (CompletedPacketContext.snapshot packet).env () firstSite ∧
      (firstWitness.prefix 2).lookup .bits 2 origin rfl = bits := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · exact first_prefix_packet (family := .bits) (origin := origin) (source := source)
      PacketContinuation.originTyping sourceFormed body packet firstWitness rfl
  · rfl

/-- Every queried occurrence retains the exact same original successful generated return. -/
theorem retained_actual_return (endpoint : Nat)
    {row : ClosedContinuation.Packet × Witness program packet}
    (member : row ∈ (run program packet).query endpoint) :
    row.1 = packet ∧
      dependent_sequential.Program.run row.1.call.program row.1.call.head row.1.call.before =
        ok (.Ok completed, 2#usize) :=
  query_actual_return program packet endpoint member

end Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrenceExamples

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrenceExamples.actual_generated_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrenceExamples.actual_generated_packet

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrenceExamples.named_duplicate_paths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrenceExamples.named_duplicate_paths

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrenceExamples.duplicate_bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrenceExamples.duplicate_bank

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrenceExamples.ordered_endpoint_answers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrenceExamples.ordered_endpoint_answers

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrenceExamples.whole_prefix_retention' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrenceExamples.whole_prefix_retention

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrenceExamples.retained_actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrenceExamples.retained_actual_return
