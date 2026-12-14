import Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrences

/-! Six genuine first advancements exercise the universal successor theorem.
These finite controls do not replace its all-packet proof. -/

namespace Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrenceExamples

open Aeneas Aeneas.Std Result
open dependent_payload.collection dependent_payload.continuation
open Minerva.Affect.DependentCode Minerva.Affect.ScheduleBank
open NativeSuccessorSource NativeSuccessorOccurrences

private inductive Case where
  | zero | oneZero | oneOne | twoZero | twoOne | twoTwo

private def fixtures : List Case := [.zero, .oneZero, .oneOne, .twoZero, .twoOne, .twoTwo]
private def ordinal (descriptor : Fin 3) (child : Fin (descriptor.val + 2)) : Packet .ordinal :=
  ⟨descriptor, child⟩
private def captures : Slice Bool := ⟨[], by simp⟩
private def guard : dependent_sequential.dispatcher.core.Term := .Parameter 0#usize
private def input : Case → Input | .zero => .Zero | _ => .One
private def index : Case → Usize
  | .zero | .oneZero => 0#usize
  | .oneOne => 1#usize
  | .twoZero => 2#usize
  | .twoOne => 3#usize
  | .twoTwo => 4#usize
private def payload : Case → Payload
  | .zero => .Zero
  | .oneZero => .One false
  | .oneOne => .One true
  | .twoZero => .Two .Zero
  | .twoOne => .Two .One
  | .twoTwo => .Two .Two
private def collected (tag : Case) : dependent_payload.collection.Collection :=
  ⟨input tag, _root_.DependentPayload.Collection.vector (input tag)⟩
private def completed (tag : Case) : Completion :=
  ⟨collected tag, payload tag, _root_.DependentPayload.Continuation.next (payload tag)⟩
private def middle : Case → Usize | .zero => 13#usize | _ => 9#usize
private def afterFirst : Case → Usize | .zero => 12#usize | _ => 8#usize

private def firstPrefix (tag : Case) : ActualReturn.SuccessPrefix (input tag) 5#usize guard
    (index tag) (index tag) false captures 14#usize (completed tag) (afterFirst tag) where
  collected := collected tag
  afterCollect := middle tag
  decision := false
  selected := ⟨collected tag, payload tag⟩
  collectedReturned := by
    rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact]
    cases tag <;> rfl
  guardReturned := by simp [guard, vav_core.core.evaluate]
  selectedReturned := by cases tag <;> rfl
  completedReturned := by
    rw [Selection.finish, _root_.DependentPayload.Continuation.advance_exact]
    cases tag <;> rfl

private def first (tag : Case) : ClosedContinuation.Packet := ClosedContinuation.Packet.ofPrefix (firstPrefix tag)
private def secondPayload : Case → Payload
  | .oneOne | .twoOne => .Two .Zero
  | .twoTwo => .Two .One
  | _ => .One true
private def secondCollected : dependent_payload.collection.Collection :=
  ⟨.One, _root_.DependentPayload.Collection.vector .One⟩
private def secondCompleted (tag : Case) : Completion :=
  ⟨secondCollected, secondPayload tag, _root_.DependentPayload.Continuation.next (secondPayload tag)⟩
private def secondMiddle : Case → Usize | .zero => 7#usize | _ => 3#usize
private def afterSecond : Case → Usize | .zero => 6#usize | _ => 2#usize

private def secondPrefix (tag : Case) : ActualReturn.SuccessPrefix .One 5#usize guard
    (ActualPacketContext.nextIndex (first tag).completion) (ActualPacketContext.nextIndex (first tag).completion)
    false captures (first tag).after (secondCompleted tag) (afterSecond tag) where
  collected := secondCollected
  afterCollect := secondMiddle tag
  decision := false
  selected := ⟨secondCollected, secondPayload tag⟩
  collectedReturned := by
    rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact]
    cases tag <;> rfl
  guardReturned := by simp [guard, vav_core.core.evaluate]
  selectedReturned := by cases tag <;> rfl
  completedReturned := by
    rw [Selection.finish, _root_.DependentPayload.Continuation.advance_exact]
    cases tag <;> rfl

private def second (tag : Case) : ClosedContinuation.Packet := ClosedContinuation.Packet.ofPrefix (secondPrefix tag)
private theorem linked (tag : Case) :
    (second tag).call = ActualPacketContext.nextCall (first tag).completion (first tag).after := rfl

/-- Every successful native first ordinal, including both crossing directions. -/
theorem six_transitions :
    fixtures.map (fun tag => (PacketContinuation.actualOrdinal (first tag), PacketContinuation.actualOrdinal (second tag))) =
      [(ordinal 0 1, ordinal 1 2), (ordinal 1 1, ordinal 1 2), (ordinal 1 2, ordinal 2 1),
        (ordinal 2 1, ordinal 1 2), (ordinal 2 2, ordinal 2 1), (ordinal 2 3, ordinal 2 2)] := rfl

theorem native_pair_controls : ∀ tag ∈ fixtures,
    dependent_sequential.Program.run_pair (first tag).call.program (first tag).call.head (first tag).call.before =
      ok (.Ok ((first tag).completion, .Ok (second tag).completion), (second tag).after) ∧
    (second tag).call.before = (first tag).after ∧ (second tag).after.val + 6 = (first tag).after.val := by
  intro tag _
  exact ⟨NativePacketPair.run_pair_of_packets _ _ (linked tag), allowance _ _ (linked tag)⟩

/-- The exact lexical child, original packet and every query threshold are retained. -/
theorem source_and_prefix_controls : ∀ tag ∈ fixtures, ∀ release endpoint,
    ((occurrence (first tag) release).prefix 1).root = PacketContinuation.descriptor (first tag) ∧
    ((occurrence (first tag) release).prefix 1).lookup .ordinal 0 .root rfl =
      PacketContinuation.actualOrdinal (first tag) ∧
    ((occurrence (first tag) release).prefix 1).lookup .ordinal 1 (origin (first tag)) rfl =
      PacketContinuation.actualOrdinal (second tag) ∧
    HEq (((occurrence (first tag) release).prefix 1).take PacketContinuation.context.length).packets
      (CompletedPacketContext.snapshot (first tag)).packets ∧
    (RecursivePacketOccurrences.run (program (first tag) release) (first tag)).query endpoint =
      if release ≤ endpoint then [(first tag, occurrence (first tag) release)] else [] := by
  intro tag _ release endpoint
  exact ⟨prefix_root _ _, old_ordinal _ _, native_child _ _ _ (linked tag), prefix_data _ _, query_eq _ _ _⟩

theorem crossing_keeps_old_root :
    PacketContinuation.descriptor (first .oneOne) ≠ PacketContinuation.descriptor (second .oneOne) ∧
    ((occurrence (first .oneOne) 7).prefix 1).root = (1 : Fin 3) ∧
    ((occurrence (first .oneOne) 7).prefix 1).lookup .ordinal 1 (origin (first .oneOne)) rfl =
      ordinal 2 1 ∧
    (RecursivePacketOccurrences.run (program (first .oneOne) 7) (first .oneOne)).query 6 = [] ∧
    (RecursivePacketOccurrences.run (program (first .oneOne) 7) (first .oneOne)).query 7 =
      [(first .oneOne, occurrence (first .oneOne) 7)] := by
  refine ⟨by decide, rfl, ?_, ?_, ?_⟩
  · exact native_child _ _ _ (linked .oneOne)
  · rw [query_eq]; rfl
  · rw [query_eq]; rfl

private def onePrefix (before middle after : Usize)
    (collectedReturn : _root_.DependentPayload.Collection.model .One 5#usize before = (.Ok secondCollected, middle))
    (advancedReturn : _root_.DependentPayload.Continuation.advanceModel (.One false) middle = (.Ok (.One .One), after)) :
    ActualReturn.SuccessPrefix .One 5#usize guard 0#usize 0#usize false captures before
      ⟨secondCollected, .One false, .One .One⟩ after where
  collected := secondCollected
  afterCollect := middle
  decision := false
  selected := ⟨secondCollected, .One false⟩
  collectedReturned := by
    rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact, collectedReturn]; rfl
  guardReturned := by simp [guard, vav_core.core.evaluate]
  selectedReturned := rfl
  completedReturned := by rw [Selection.finish, _root_.DependentPayload.Continuation.advance_exact, advancedReturn]; rfl

private def shortFirst : ClosedContinuation.Packet :=
  ClosedContinuation.Packet.ofPrefix (onePrefix 8#usize 3#usize 2#usize rfl rfl)
private def tailFirst : ClosedContinuation.Packet :=
  ClosedContinuation.Packet.ofPrefix (onePrefix 11#usize 6#usize 5#usize rfl rfl)

theorem collection_refusal_retains_first :
    dependent_sequential.Program.run_pair shortFirst.call.program shortFirst.call.head shortFirst.call.before =
      ok (.Ok (shortFirst.completion, .Err (.Effect (.Collection .Work))), 2#usize) ∧
    ¬∃ second : ClosedContinuation.Packet,
      second.call = ActualPacketContext.nextCall shortFirst.completion shortFirst.after := by
  apply NativePacketPair.run_pair_second_refusal
  apply ActualReturn.refusal_prefix_program
    (ActualReturn.RefusalPrefix.collect (.Collection .Work) 2#usize _)
  rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact]
  rfl

theorem finishing_refusal_retains_first :
    dependent_sequential.Program.run_pair tailFirst.call.program tailFirst.call.head tailFirst.call.before =
      ok (.Ok (tailFirst.completion, .Err (.Effect (.Tail secondCollected (.One true)))), 0#usize) ∧
    ¬∃ second : ClosedContinuation.Packet,
      second.call = ActualPacketContext.nextCall tailFirst.completion tailFirst.after := by
  apply NativePacketPair.run_pair_second_refusal
  apply ActualReturn.refusal_prefix_program
    (ActualReturn.RefusalPrefix.finish secondCollected 0#usize false ⟨secondCollected, .One true⟩
      (.Tail secondCollected (.One true)) 0#usize _ _ rfl _)
  · rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact]; rfl
  · simp [ActualPacketContext.nextCall, vav_core.core.evaluate]
  · rw [Selection.finish, _root_.DependentPayload.Continuation.advance_exact]; rfl

theorem outer_failure_has_no_normal_allowance (call : ClosedContinuation.Call) (error : Aeneas.Std.Error)
    (failed : dependent_sequential.Program.run_pair call.program call.head call.before = fail error) :
    (∀ result after, dependent_sequential.Program.run_pair call.program call.head call.before ≠ ok (result, after)) ∧
    (dependent_sequential.Program.run call.program call.head call.before = fail error ∨
      ∃ completed middle, dependent_sequential.Program.run call.program call.head call.before = ok (.Ok completed, middle) ∧
      dependent_sequential.Program.run (ActualPacketContext.nextCall completed middle).program
        (ActualPacketContext.nextCall completed middle).head
        (ActualPacketContext.nextCall completed middle).before = fail error) := by
  refine ⟨?_, (NativePairReturns.run_pair_failed_iff call error).mp failed⟩
  intro result after normal
  rw [failed] at normal
  cases normal

end Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrenceExamples

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrenceExamples.six_transitions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrenceExamples.six_transitions
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrenceExamples.native_pair_controls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrenceExamples.native_pair_controls
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrenceExamples.source_and_prefix_controls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrenceExamples.source_and_prefix_controls
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrenceExamples.crossing_keeps_old_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrenceExamples.crossing_keeps_old_root
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrenceExamples.collection_refusal_retains_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrenceExamples.collection_refusal_retains_first
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrenceExamples.finishing_refusal_retains_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrenceExamples.finishing_refusal_retains_first
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrenceExamples.outer_failure_has_no_normal_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativeSuccessorOccurrenceExamples.outer_failure_has_no_normal_allowance
