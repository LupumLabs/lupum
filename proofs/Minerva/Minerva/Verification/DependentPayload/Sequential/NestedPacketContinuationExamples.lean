import Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation

/-! The nested signed call retains one actual producer packet. Its scheduled
bits results are logical answers, not another native producer completion. -/

namespace Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuationExamples

open Aeneas Aeneas.Std Result CategoryTheory MinervaOrder
open Minerva.Affect.DependentCode Minerva.Affect.ScheduleBank Minerva.Affect.StableAppend
open MinervaOrder.FutureEvidence
open NestedPacketContinuation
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

private def fill : Expr := .bitsFill PacketContinuation.originExpr (.bit true)
private def pattern : Expr := .bitsPattern PacketContinuation.originExpr (.bit true) (.bit false)
private def fillTyping : Has PacketContinuation.context fill (.value .bits PacketContinuation.originExpr) :=
  .bitsFill PacketContinuation.originTyping (.bit true)
private def patternTyping :
    Has PacketContinuation.context pattern (.value .bits PacketContinuation.originExpr) :=
  .bitsPattern PacketContinuation.originTyping (.bit true) (.bit false)

private def program : PacketContinuation.Program where
  raw := .choice (.emit 8 fill) (.gate 3 (.choice (.emit 5 pattern) (.emit 7 pattern)))
  context := PacketContinuation.contextFormed
  originTyping := PacketContinuation.originTyping
  formed := .choice (.emit fillTyping) (.gate (.choice (.emit patternTyping) (.emit patternTyping)))

private def summary : PacketContinuation.Summary packet program :=
  PacketContinuation.Summary.certified packet program

private def filled : Packet .bits := ⟨PacketContinuation.actualOrdinal packet, fun _ => true⟩
private def patterned : Packet .bits :=
  ⟨PacketContinuation.actualOrdinal packet, fun i => if i.val = 0 then true else false⟩

private theorem denotation (endpoint : Nat) :
    Scheduled.queryDen program.formed PacketContinuation.returnedEnv packet endpoint =
      (if 8 ≤ endpoint then [filled] else []) ++
        (if 3 ≤ endpoint then
          (if 5 ≤ endpoint then [patterned] else []) ++
            (if 7 ≤ endpoint then [patterned] else []) else []) := by
  simp only [program, Scheduled.queryDen_choice, Scheduled.queryDen_emit, Scheduled.queryDen_gate]
  rfl

/-- Actual generated return evidence precedes the packet-dependent signed construction. -/
theorem actual_return_retained :
    dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
      ok (.Ok completed, 2#usize) ∧
      packet.completion.collected = collected ∧ packet.completion.selected = .One false ∧
      PacketContinuation.actualOrdinal packet = (⟨(1 : Fin 3), (1 : Fin 3)⟩ : Packet .ordinal) :=
  ⟨packet.program_return, rfl, rfl, rfl⟩

/-- Fibre refinement retains all three ordered events, including both pattern occurrences. -/
theorem all_compiler_occurrences_retained :
    Bank.map (whole packet) (bank program packet) =
      [⟨8, filled⟩, ⟨5, patterned⟩, ⟨7, patterned⟩] := by
  rw [bank_whole]
  simp only [program, Scheduled.compile_choice, Scheduled.compile_emit, Scheduled.compile_gate,
    Bank.raiseTime, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  rfl

/-- Endpoint observations keep order and duplicates, separately from finite-set support. -/
theorem ordered_endpoint_answers :
    (PacketContinuation.answerBank summary).query 4 = [] ∧
      (PacketContinuation.answerBank summary).query 5 = [⟨packet, patterned⟩] ∧
      (PacketContinuation.answerBank summary).query 8 =
        [⟨packet, filled⟩, ⟨packet, patterned⟩, ⟨packet, patterned⟩] := by
  constructor
  · rw [PacketContinuation.tagged_query_sound, denotation]
    simp
  · constructor <;> rw [PacketContinuation.tagged_query_sound, denotation] <;> simp

/-- Equal displayed ordinals cannot merge different complete generated returns. -/
theorem equal_ordinal_distinct_returns (first second : ClosedContinuation.Packet)
    (_sameOrdinal : PacketContinuation.actualOrdinal first = PacketContinuation.actualOrdinal second)
    (different : first ≠ second) (left : Child first) (right : Child second) :
    answer first left ≠ answer second right := by
  intro same
  exact different (congrArg PacketContinuation.Answer.packet same)

private abbrev packetPoint :
    (NestedAssignment.history (C := Nat) (D := ClosedContinuation.Packet)).Elements := ⟨0, packet⟩

private noncomputable def localProfile :=
  (NestedAssignment.eventProfile (C := Nat) Child (bank program)).app packetPoint PUnit.unit

/-- The real constructed inner input has several complete events, rather than one pure event. -/
theorem constructed_inner_profile_nonpure (event : Event (Child packet)) :
    localProfile ≠ Behavior.pure event := by
  classical
  intro same
  have first : (⟨8, filled⟩ : Event (Packet .bits)) ∈
      Bank.map (whole packet) (bank program packet) := by
    rw [all_compiler_occurrences_retained]
    exact List.mem_cons_self ..
  have second : (⟨5, patterned⟩ : Event (Packet .bits)) ∈
      Bank.map (whole packet) (bank program packet) := by
    rw [all_compiler_occurrences_retained]
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  obtain ⟨left, leftMember, leftValue⟩ := List.mem_map.mp first
  obtain ⟨right, rightMember, rightValue⟩ := List.mem_map.mp second
  have leftCurrent : left ∈ localProfile.app (𝟙 packetPoint) :=
    List.mem_toFinset.mpr leftMember
  have rightCurrent : right ∈ localProfile.app (𝟙 packetPoint) :=
    List.mem_toFinset.mpr rightMember
  rw [same, Behavior.pure_current] at leftCurrent rightCurrent
  have leftSame := Finset.mem_singleton.mp leftCurrent
  have rightSame := Finset.mem_singleton.mp rightCurrent
  have leftRelease : left.release = 8 := congrArg Event.release leftValue
  have rightRelease : right.release = 5 := congrArg Event.release rightValue
  have releases := congrArg Event.release (leftSame.trans rightSame.symm)
  omega

private abbrev outer : Minerva.Affect.Formation.Tail (values Bool) := .assignment

private def oldLower : Behavior (values Bool) 0 where
  app _ := {false}
  transport _ _ _ member := member

private def oldUpper : Behavior (values Bool) 0 where
  app _ := (Finset.univ : Finset Bool)
  transport _ _ _ member := member

private noncomputable def oldRefinement : Refinement (values Bool) 0 :=
  ⟨oldLower, oldUpper, fun _ _ _ _ => Finset.mem_univ (_ : Bool)⟩

private def oldAssignment : Assignment oldUpper where
  app _ value _ := Bool.rec 5 11 (value : Bool)
  coherent _ _ _ _ := rfl

private noncomputable abbrev oldPoint :
    (NestedAssignment.olderContext (D := ClosedContinuation.Packet) outer).Elements :=
  ⟨0, ⟨oldRefinement, ⟨oldAssignment, packet⟩⟩⟩

private noncomputable abbrev upperPoint :=
  (CategoryOfElements.map (NestedAssignment.olderUpper (D := ClosedContinuation.Packet) outer)).obj oldPoint

private noncomputable abbrev lowerPoint :=
  (CategoryOfElements.map (NestedAssignment.olderLower (D := ClosedContinuation.Packet) outer)).obj oldPoint

/-- The older active assignment loses a witness while retaining the identical full actual return. -/
theorem older_assignment_drops_witness_keeps_packet :
    true ∈ upperPoint.2.1.app (𝟙 0) ∧ true ∉ lowerPoint.2.1.app (𝟙 0) ∧
      (NestedAssignment.historyMap (D := ClosedContinuation.Packet) outer).app 0 upperPoint.2 = packet ∧
      (NestedAssignment.historyMap (D := ClosedContinuation.Packet) outer).app 0 lowerPoint.2 = packet := by
  classical
  refine ⟨?_, ?_, rfl, rfl⟩
  · change true ∈ (Finset.univ : Finset Bool)
    exact Finset.mem_univ _
  · change true ∉ ({false} : Finset Bool)
    simp

private noncomputable abbrev futureUpper :
    (NestedAssignment.retainedContext (D := ClosedContinuation.Packet) outer).Elements :=
  ⟨5, (NestedAssignment.retainedContext (D := ClosedContinuation.Packet) outer).map
    (homOfLE (show (0 : Nat) ≤ 5 by decide)) upperPoint.2⟩

private noncomputable def futureStep : upperPoint ⟶ futureUpper :=
  CategoryOfElements.homMk _ _ (homOfLE (show (0 : Nat) ≤ 5 by decide)) rfl

/-- The directly formed call has no current answer and a whole dependent answer at a proper future. -/
theorem actual_base_proper_future :
    (((localInterpret program outer).app upperPoint PUnit.unit).app (𝟙 upperPoint)) = ∅ ∧
      (((localInterpret program outer).app upperPoint PUnit.unit).app futureStep) =
        {⟨packet, patterned⟩} ∧ futureUpper.2.2.2 = packet := by
  classical
  constructor
  · rw [localInterpret_app program outer (𝟙 upperPoint) summary,
      PacketContinuation.tagged_query_sound]
    change (List.map (fun value => (⟨packet, value⟩ : PacketContinuation.Answer))
      (Scheduled.queryDen program.formed PacketContinuation.returnedEnv packet 0)).toFinset = ∅
    rw [denotation]
    simp
  · refine ⟨?_, rfl⟩
    rw [localInterpret_app program outer futureStep summary]
    change ((PacketContinuation.answerBank summary).query 5).toFinset =
      ({⟨packet, patterned⟩} : Finset PacketContinuation.Answer)
    have observed := congrArg (fun answers : List PacketContinuation.Answer => answers.toFinset)
      ordered_endpoint_answers.2.1
    exact observed.trans (by ext value; simp)

private noncomputable abbrev upperParent :
    (FunctorToTypesSlice.totalFunctor outer.context).Elements :=
  ⟨0, ⟨upperPoint.2.1, upperPoint.2.2.1⟩⟩

private noncomputable abbrev lowerParent :
    (FunctorToTypesSlice.totalFunctor outer.context).Elements :=
  ⟨0, ⟨lowerPoint.2.1, lowerPoint.2.2.1⟩⟩

private noncomputable def futureParent
    (parent : (FunctorToTypesSlice.totalFunctor outer.context).obj 0) (endpoint : Nat) :
    (FunctorToTypesSlice.totalFunctor outer.context).Elements :=
  ⟨endpoint, (FunctorToTypesSlice.totalFunctor outer.context).map
    (homOfLE (Nat.zero_le endpoint)) parent⟩

private noncomputable def upperStep (endpoint : Nat) :
    upperParent ⟶ futureParent upperParent.2 endpoint :=
  CategoryOfElements.homMk _ _ (homOfLE (Nat.zero_le endpoint)) rfl

private noncomputable def lowerStep (endpoint : Nat) :
    lowerParent ⟶ futureParent lowerParent.2 endpoint :=
  CategoryOfElements.homMk _ _ (homOfLE (Nat.zero_le endpoint)) rfl

/-- Dropping the older witness preserves all endpoint answers through the constructed full free map. -/
theorem older_restriction_keeps_all_endpoint_answers (endpoint : Nat) :
    (((call program outer).map.app upperParent packet).app (upperStep endpoint)) =
        (((call program outer).map.app lowerParent packet).app (lowerStep endpoint)) ∧
      (((call program outer).map.app upperParent packet).app (upperStep endpoint)) =
        ((PacketContinuation.answerBank summary).query endpoint).toFinset ∧
      ((((freeCall program outer).map.f.app lowerParent (Behavior.pure packet)).app
        (lowerStep endpoint))) =
        ((PacketContinuation.answerBank summary).query endpoint).toFinset := by
  have upper := call_app program outer (upperStep endpoint) packet summary
  have lower := call_app program outer (lowerStep endpoint) packet summary
  exact ⟨upper.trans lower.symm, upper,
    freeCall_pure_app program outer (lowerStep endpoint) packet summary⟩

end Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuationExamples

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuationExamples.actual_return_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuationExamples.actual_return_retained

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuationExamples.all_compiler_occurrences_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuationExamples.all_compiler_occurrences_retained

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuationExamples.ordered_endpoint_answers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuationExamples.ordered_endpoint_answers

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuationExamples.equal_ordinal_distinct_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuationExamples.equal_ordinal_distinct_returns

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuationExamples.constructed_inner_profile_nonpure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuationExamples.constructed_inner_profile_nonpure

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuationExamples.older_assignment_drops_witness_keeps_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuationExamples.older_assignment_drops_witness_keeps_packet

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuationExamples.actual_base_proper_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuationExamples.actual_base_proper_future

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuationExamples.older_restriction_keeps_all_endpoint_answers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuationExamples.older_restriction_keeps_all_endpoint_answers
