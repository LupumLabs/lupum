import Minerva.Verification.DependentPayload.Sequential.NativePairReturns

/-! Admission is supplied separately. Packets are recovered from actual pair returns.
Tail refusal retains the first formed child; crossing success does not admit old-root append. -/

namespace Minerva.Verification.DependentPayload.Sequential.NativePairReturnsExamples

universe u

open Aeneas Aeneas.Std Result
open dependent_payload.continuation
open CategoryTheory Minerva.Affect.DependentCode
open MinervaOrder.FutureEvidence
open NativePairReturns

private def captures : Slice Bool := ⟨[], by simp⟩
private def guard : dependent_sequential.dispatcher.core.Term := .Parameter 0#usize
private def collected : dependent_payload.collection.Collection :=
  ⟨.One, _root_.DependentPayload.Collection.vector .One⟩
private def selection (value : Bool) : Selection := ⟨collected, .One value⟩
private def completion (value : Bool) : Completion :=
  ⟨collected, .One value, .One (if value then .Two else .One)⟩
private def firstCall (head : Bool) (before : Usize) : ClosedContinuation.Call :=
  ⟨.One, 5#usize, guard, 0#usize, 1#usize, head, captures, before⟩
private def tailError : dependent_sequential.ExecutionError :=
  .Effect (.Tail collected (.One true))
private def crossingCompletion : Completion := ⟨collected, .Two .Zero, .Two .One⟩

private theorem collect_returned (before after : Usize)
    (returned : _root_.DependentPayload.Collection.model .One 5#usize before = (.Ok collected, after)) :
    dependent_payload.continuation.collect .One 5#usize before = ok (.Ok collected, after) := by
  rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact, returned]
  rfl

private theorem selected_returned (value : Bool) :
    dependent_payload.continuation.select collected (if value then 1#usize else 0#usize) =
      ok (.Ok (selection value)) := by
  cases value <;> rfl

private theorem finish_returned (value : Bool) (before after : Usize)
    (returned : _root_.DependentPayload.Continuation.advanceModel (.One value) before =
      (.Ok (.One (if value then .Two else .One)), after)) :
    Selection.finish (selection value) before = ok (.Ok (completion value), after) := by
  rw [Selection.finish, _root_.DependentPayload.Continuation.advance_exact]
  simp only [selection, completion, returned, bind_tc_ok]
  rfl

private def firstPrefix (head : Bool) (before middle after : Usize)
    (collectReturned : dependent_payload.continuation.collect .One 5#usize before =
      ok (.Ok collected, middle))
    (finishReturned : Selection.finish (selection (!head)) middle =
      ok (.Ok (completion (!head)), after)) :
    ActualReturn.SuccessPrefix .One 5#usize guard 0#usize 1#usize head captures before
      (completion (!head)) after where
  collected := collected
  afterCollect := middle
  decision := head
  selected := selection (!head)
  collectedReturned := collectReturned
  guardReturned := by simp [guard, vav_core.core.evaluate]
  selectedReturned := by
    cases head
    · exact selected_returned true
    · exact selected_returned false
  completedReturned := finishReturned

private theorem source_admitted (head : Bool) (before : Usize) :
    dependent_sequential.Program.new (firstCall head before).program.source
        (firstCall head before).captures 8#usize =
      ok (.Ok (firstCall head before).program, 0#usize) := by
  rw [_root_.DependentPayload.Sequential.new_exact]
  rfl

private def refusedTailPrefix : ActualReturn.RefusalPrefix .One 5#usize guard 1#usize 1#usize
    false captures 5#usize (.Tail collected (.One true)) 0#usize :=
  .finish collected 0#usize false (selection true) _ 0#usize
    (collect_returned _ _ rfl) (by simp [guard, vav_core.core.evaluate]) (selected_returned true)
    (by
      rw [Selection.finish, _root_.DependentPayload.Continuation.advance_exact]
      rfl)

private theorem refused_pair_return :
    dependent_sequential.Program.run_pair (firstCall true 11#usize).program
        (firstCall true 11#usize).head (firstCall true 11#usize).before =
      ok (.Ok (completion false, .Err tailError), 0#usize) := by
  have firstReturned := ActualReturn.success_prefix_program
    (firstPrefix true 11#usize 6#usize 5#usize
      (collect_returned _ _ rfl) (finish_returned false _ _ rfl))
  have tailReturned := ActualReturn.refusal_prefix_program refusedTailPrefix
  rw [NativePacketPair.run_pair_eq]
  exact ActualPacketContext.run_of_returns firstReturned tailReturned

private def crossingPrefix : ActualReturn.SuccessPrefix .One 5#usize guard 2#usize 2#usize
    false captures 8#usize crossingCompletion 2#usize where
  collected := collected
  afterCollect := 3#usize
  decision := false
  selected := ⟨collected, .Two .Zero⟩
  collectedReturned := collect_returned _ _ rfl
  guardReturned := by simp [guard, vav_core.core.evaluate]
  selectedReturned := rfl
  completedReturned := by
    rw [Selection.finish, _root_.DependentPayload.Continuation.advance_exact]
    rfl

private theorem crossing_pair_return :
    dependent_sequential.Program.run_pair (firstCall false 14#usize).program
        (firstCall false 14#usize).head (firstCall false 14#usize).before =
      ok (.Ok (completion true, .Ok crossingCompletion), 2#usize) := by
  have firstReturned := ActualReturn.success_prefix_program
    (firstPrefix false 14#usize 9#usize 8#usize
      (collect_returned _ _ rfl) (finish_returned true _ _ rfl))
  have tailReturned := ActualReturn.success_prefix_program crossingPrefix
  rw [NativePacketPair.run_pair_eq]
  exact ActualPacketContext.run_of_returns firstReturned tailReturned

/-- The admitted source returns a refused tail, from which its actual first formation is recovered. -/
theorem admitted_tail_refusal_recovers_formed_first {C : Type u} [Category.{u} C]
    {A : C ⥤ Type u} (world : C) (profile : Behavior A world) :
    dependent_sequential.Program.new (firstCall true 11#usize).program.source
        (firstCall true 11#usize).captures 8#usize =
      ok (.Ok (firstCall true 11#usize).program, 0#usize) ∧
    dependent_sequential.Program.run_pair (firstCall true 11#usize).program
        (firstCall true 11#usize).head (firstCall true 11#usize).before =
      ok (.Ok (completion false, .Err tailError), 0#usize) ∧
    ∃ first : ClosedContinuation.Packet,
      first.call = firstCall true 11#usize ∧ first.completion = completion false ∧
      first.after = 5#usize ∧
      dependent_sequential.Program.run (firstCall true 11#usize).program
        (firstCall true 11#usize).head (firstCall true 11#usize).before =
          ok (.Ok first.completion, 5#usize) ∧
      (ActualPacketContext.nextCall first.completion first.after).before = 5#usize ∧
      dependent_sequential.Program.run (ActualPacketContext.nextCall first.completion first.after).program
        (ActualPacketContext.nextCall first.completion first.after).head
        (ActualPacketContext.nextCall first.completion first.after).before =
          ok (.Err tailError, 0#usize) ∧
      (StableFormation.formedJoint (A := A) first.continuation_return world profile).1.down = first.parent ∧
      (StableFormation.formedJoint (A := A) first.continuation_return world profile).2.down.val = 1 ∧
      ¬∃ second : ClosedContinuation.Packet,
        second.call = ActualPacketContext.nextCall first.completion first.after := by
  have returned := refused_pair_return
  obtain ⟨middle, producerReturned, _⟩ :=
    (run_pair_return_iff (firstCall true 11#usize) (completion false) (.Err tailError) 0#usize).mp returned
  obtain ⟨first, callEq, completionEq, tailReturned, formedParent, formedChild⟩ :=
    run_pair_formed_first returned world profile
  have producer := first.program_return
  rw [callEq, completionEq] at producer
  have afterEq : first.after = middle :=
    congrArg Prod.snd (Result.ok.inj (producer.symm.trans producerReturned))
  obtain ⟨witness⟩ := (ActualReturn.program_success_iff .One 5#usize guard 0#usize 1#usize
    true captures 11#usize (completion false) middle).mp producerReturned
  have work := witness.work.2
  have middleEq : middle = 5#usize := UScalar.eq_of_val_eq (by
    change middle.val = 11 - 5 - 1 at work
    exact work)
  have firstAfter : first.after = 5#usize := afterEq.trans middleEq
  refine ⟨source_admitted true 11#usize, returned, first, callEq, completionEq, firstAfter, ?_, ?_,
    tailReturned, formedParent, ?_, ClosedContinuation.no_packet_of_refusal tailReturned⟩
  · simpa only [completionEq, middleEq] using producerReturned
  · exact firstAfter
  · exact formedChild.trans (by rfl)

/-- Actual two-success recovery retains exact linkage while crossing invalidates old-root append. -/
theorem admitted_crossing_success_recovers_both_packets :
    dependent_sequential.Program.new (firstCall false 14#usize).program.source
        (firstCall false 14#usize).captures 8#usize =
      ok (.Ok (firstCall false 14#usize).program, 0#usize) ∧
    dependent_sequential.Program.run_pair (firstCall false 14#usize).program
        (firstCall false 14#usize).head (firstCall false 14#usize).before =
      ok (.Ok (completion true, .Ok crossingCompletion), 2#usize) ∧
    ∃ first second : ClosedContinuation.Packet,
      first.call = firstCall false 14#usize ∧ first.completion = completion true ∧
      first.after = 8#usize ∧
      second.call = ActualPacketContext.nextCall first.completion first.after ∧
      second.completion = crossingCompletion ∧ second.after = 2#usize ∧
      second.call.before = first.after ∧ second.call.left = 2#usize ∧ second.call.right = 2#usize ∧
      PacketContinuation.actualOrdinal first = (⟨(1 : Fin 3), (2 : Fin 3)⟩ : Packet .ordinal) ∧
      PacketContinuation.actualOrdinal second = (⟨(2 : Fin 3), (1 : Fin 4)⟩ : Packet .ordinal) ∧
      PacketContinuation.descriptor second ≠ PacketContinuation.descriptor first ∧
      (PacketContinuation.actualOrdinal second).1 ≠ cast (domain_interpret .ordinal)
        ((CompletedPacketContext.snapshot first).eval
          (.root : Has PacketContinuation.context .root (.read Family.ordinal.domain))) := by
  have returned := crossing_pair_return
  obtain ⟨first, second, callEq, completionEq, linked, secondEq, secondAfter⟩ := run_pair_packets returned
  have work := first.work.2.2
  rw [callEq] at work
  have firstAfter : first.after = 8#usize := UScalar.eq_of_val_eq (by
    change first.after.val = 14 - 5 - 1 at work
    exact work)
  have different : PacketContinuation.descriptor second ≠ PacketContinuation.descriptor first := by
    simp only [PacketContinuation.descriptor, completionEq, secondEq]
    decide
  refine ⟨source_admitted false 14#usize, returned, first, second, callEq, completionEq, firstAfter,
    linked, secondEq, secondAfter, ?_, ?_, ?_, ?_, ?_, different, ?_⟩
  · rw [linked]
    rfl
  · rw [linked, completionEq]
    rfl
  · rw [linked, completionEq]
    rfl
  · rw [PacketContinuation.actualOrdinal, completionEq]
    rfl
  · rw [PacketContinuation.actualOrdinal, secondEq]
    rfl
  · exact fun agrees => different ((ActualPacketContext.append_agreement_iff first second).mp agrees)

end Minerva.Verification.DependentPayload.Sequential.NativePairReturnsExamples

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePairReturnsExamples.admitted_tail_refusal_recovers_formed_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePairReturnsExamples.admitted_tail_refusal_recovers_formed_first

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePairReturnsExamples.admitted_crossing_success_recovers_both_packets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePairReturnsExamples.admitted_crossing_success_recovers_both_packets
