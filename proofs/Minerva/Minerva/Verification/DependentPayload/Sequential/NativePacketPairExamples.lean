import Minerva.Verification.DependentPayload.Sequential.NativePacketPair

/-! Generated pair controls retain complete returns and distinguish admission from execution.
Logical packet append still requires agreement with the immutable original root.
Normal refusals preserve their actual prefixes; outer fail/div has no normal final residual. -/

namespace Minerva.Verification.DependentPayload.Sequential.NativePacketPairExamples

open Aeneas Aeneas.Std Result
open dependent_payload.continuation
open Minerva.Affect.DependentCode
open NativePacketPair

private def captures : Slice Bool := ⟨[], by simp⟩
private def guard : dependent_sequential.dispatcher.core.Term := .Parameter 0#usize
private def collected : dependent_payload.collection.Collection :=
  ⟨.One, _root_.DependentPayload.Collection.vector .One⟩
private def selection (value : Bool) : Selection := ⟨collected, .One value⟩
private def completion (value : Bool) : Completion :=
  ⟨collected, .One value, .One (if value then .Two else .One)⟩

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

private def firstPrefix (decision : Bool) (before middle after : Usize)
    (collectReturned : dependent_payload.continuation.collect .One 5#usize before = ok (.Ok collected, middle))
    (finishReturned : Selection.finish (selection (!decision)) middle = ok (.Ok (completion (!decision)), after)) :
    ActualReturn.SuccessPrefix .One 5#usize guard 0#usize 1#usize decision captures before
      (completion (!decision)) after where
  collected := collected
  afterCollect := middle
  decision := decision
  selected := selection (!decision)
  collectedReturned := collectReturned
  guardReturned := by simp [guard, vav_core.core.evaluate]
  selectedReturned := by
    cases decision
    · exact selected_returned true
    · exact selected_returned false
  completedReturned := finishReturned

private def first (decision : Bool) : ClosedContinuation.Packet :=
  ClosedContinuation.Packet.ofPrefix
    (firstPrefix decision 14#usize 9#usize 8#usize
      (collect_returned _ _ rfl) (finish_returned (!decision) _ _ (by cases decision <;> rfl)))

private def secondPrefix : ActualReturn.SuccessPrefix .One 5#usize guard 1#usize 1#usize
    false captures 8#usize (completion true) 2#usize where
  collected := collected
  afterCollect := 3#usize
  decision := false
  selected := selection true
  collectedReturned := collect_returned _ _ rfl
  guardReturned := by simp [guard, vav_core.core.evaluate]
  selectedReturned := selected_returned true
  completedReturned := finish_returned true _ _ rfl

private def second : ClosedContinuation.Packet := ClosedContinuation.Packet.ofPrefix secondPrefix

private theorem second_linked :
    second.call = ActualPacketContext.nextCall (first true).completion (first true).after := rfl

private def extended : LawfulPackets ActualPacketContext.context :=
  ActualPacketContext.extend (first true) second second_linked
    (ActualPacketContext.one_one_same_root (first true) second second_linked rfl)

/-- The native pair retains both whole completions, their actual children, and the exact allowance handoff. -/
theorem native_returns_keep_whole_packets :
    dependent_sequential.Program.run_pair (first true).call.program (first true).call.head
        (first true).call.before =
      ok (.Ok ((first true).completion, .Ok second.completion), second.after) ∧
      (first true).call.before = 14#usize ∧ (first true).after = 8#usize ∧
      second.call.before = (first true).after ∧ second.after = 2#usize ∧
      PacketContinuation.actualOrdinal (first true) = (⟨(1 : Fin 3), (1 : Fin 3)⟩ : Packet .ordinal) ∧
      PacketContinuation.actualOrdinal second = (⟨(1 : Fin 3), (2 : Fin 3)⟩ : Packet .ordinal) ∧
      extended.root = PacketContinuation.descriptor (first true) ∧
      extended.lookup .ordinal 0 .root rfl = PacketContinuation.actualOrdinal (first true) ∧
      extended.lookup .ordinal 1 .root rfl = PacketContinuation.actualOrdinal second ∧
      HEq (extended.take PacketContinuation.context.length).packets
        (CompletedPacketContext.snapshot (first true)).packets := by
  exact ⟨run_pair_of_packets _ _ second_linked, rfl, rfl, rfl, rfl, rfl,
    ActualPacketContext.one_one_next_ordinal _ _ second_linked rfl,
    ActualPacketContext.extend_root _ _ _ _, ActualPacketContext.extend_first _ _ _ _,
    ActualPacketContext.extend_second _ _ _ _, ActualPacketContext.extend_prefix_data _ _ _ _⟩

private def crossingCompletion : Completion := ⟨collected, .Two .Zero, .Two .One⟩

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

private def crossing : ClosedContinuation.Packet := ClosedContinuation.Packet.ofPrefix crossingPrefix

private theorem crossing_linked :
    crossing.call = ActualPacketContext.nextCall (first false).completion (first false).after := rfl

/-- Genuine native success can cross descriptors and therefore fail the old-root append obligation. -/
theorem native_crossing_rejects_old_root_append :
    dependent_sequential.Program.run_pair (first false).call.program (first false).call.head
        (first false).call.before =
      ok (.Ok ((first false).completion, .Ok crossing.completion), crossing.after) ∧
      PacketContinuation.actualOrdinal (first false) = (⟨(1 : Fin 3), (2 : Fin 3)⟩ : Packet .ordinal) ∧
      PacketContinuation.actualOrdinal crossing = (⟨(2 : Fin 3), (1 : Fin 4)⟩ : Packet .ordinal) ∧
      PacketContinuation.descriptor crossing ≠ PacketContinuation.descriptor (first false) ∧
      (PacketContinuation.actualOrdinal crossing).1 ≠ cast (domain_interpret .ordinal)
        ((CompletedPacketContext.snapshot (first false)).eval
          (.root : Has PacketContinuation.context .root (.read Family.ordinal.domain))) := by
  have different : PacketContinuation.descriptor crossing ≠ PacketContinuation.descriptor (first false) := by
    intro same
    have values := congrArg Fin.val same
    cases values
  exact ⟨run_pair_of_packets _ _ crossing_linked, rfl, rfl, different,
    fun agrees => different ((ActualPacketContext.append_agreement_iff _ _).mp agrees)⟩

/-- Eight units suffice for actual generated admission, including arbitrary selector magnitudes. -/
theorem admission_at_exact_eight (index : Usize) :
    dependent_sequential.Program.new
        (ActualReturn.source .One 5#usize (.Parameter 0#usize) index index) captures 8#usize =
      ok (.Ok ⟨ActualReturn.source .One 5#usize (.Parameter 0#usize) index index, captures⟩, 0#usize) ∧
      _root_.DependentPayload.Sequential.sourceHeight
        (ActualReturn.source .One 5#usize (.Parameter 0#usize) index index) = 4 ∧
      _root_.DependentPayload.Sequential.sourceNodes
        (ActualReturn.source .One 5#usize (.Parameter 0#usize) index index) = 8 := by
  obtain ⟨after, returned, cost⟩ := next_source_admitted index 8#usize (by decide)
  have zero : after = 0#usize := UScalar.eq_of_val_eq (by
    change after.val = 0
    change after.val + 8 = 8 at cost
    omega)
  subst after
  exact ⟨returned, next_source_height index, next_source_nodes index⟩

private def largeCall : ClosedContinuation.Call :=
  ⟨.One, 5#usize, guard, 100#usize, 100#usize, false, captures, 8#usize⟩

private def largePrefix : ActualReturn.RefusalPrefix .One 5#usize guard 100#usize 100#usize
    false captures 8#usize (.Selection collected 100#usize) 3#usize :=
  .select collected 3#usize false _ (collect_returned _ _ rfl)
    (by simp [guard, vav_core.core.evaluate]) rfl

/-- Successful admission does not assert that the selector exists in the actual collected rows. -/
theorem large_selector_admitted_then_refused :
    dependent_sequential.Program.new largeCall.program.source largeCall.captures 8#usize =
        ok (.Ok largeCall.program, 0#usize) ∧
      dependent_sequential.Program.run largeCall.program largeCall.head largeCall.before =
        ok (.Err (.Effect (.Selection collected 100#usize)), 3#usize) ∧
      dependent_sequential.Program.run_pair largeCall.program largeCall.head largeCall.before =
        ok (.Err (.Effect (.Selection collected 100#usize)), 3#usize) ∧
      ¬∃ packet : ClosedContinuation.Packet, packet.call = largeCall := by
  have returned := ActualReturn.refusal_prefix_program largePrefix
  exact ⟨(admission_at_exact_eight 100#usize).1, returned, run_pair_first_refusal returned⟩

private def refusedCall : ClosedContinuation.Call :=
  ⟨.One, 0#usize, guard, 0#usize, 0#usize, false, captures, 0#usize⟩

private def refusedPrefix : ActualReturn.RefusalPrefix .One 0#usize guard 0#usize 0#usize
    false captures 0#usize (.Collection .Capacity) 0#usize :=
  .collect _ _ (by
    rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact]
    rfl)

theorem native_first_refusal_bypasses_second :
    dependent_sequential.Program.run_pair refusedCall.program refusedCall.head refusedCall.before =
      ok (.Err (.Effect (.Collection .Capacity)), 0#usize) ∧
      Nonempty (ActualReturn.RefusalPrefix refusedCall.input refusedCall.capacity refusedCall.guard
        refusedCall.left refusedCall.right refusedCall.head refusedCall.captures refusedCall.before
          (.Collection .Capacity) 0#usize) ∧
      ¬∃ packet : ClosedContinuation.Packet, packet.call = refusedCall := by
  have returned := ActualReturn.refusal_prefix_program refusedPrefix
  have stopped := run_pair_first_refusal (call := refusedCall) returned
  exact ⟨stopped.1, ⟨refusedPrefix⟩, stopped.2⟩

private def shortFirst : ClosedContinuation.Packet :=
  ClosedContinuation.Packet.ofPrefix
    (firstPrefix true 8#usize 3#usize 2#usize
      (collect_returned _ _ rfl) (finish_returned false _ _ rfl))

private def shortagePrefix : ActualReturn.RefusalPrefix .One 5#usize guard 1#usize 1#usize
    false captures 2#usize (.Collection .Work) 2#usize :=
  .collect _ _ (by
    rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact]
    rfl)

theorem native_second_collection_refusal_keeps_first :
    dependent_sequential.Program.run shortFirst.call.program shortFirst.call.head shortFirst.call.before =
      ok (.Ok shortFirst.completion, 2#usize) ∧
      dependent_sequential.Program.run_pair shortFirst.call.program shortFirst.call.head shortFirst.call.before =
        ok (.Ok (shortFirst.completion, .Err (.Effect (.Collection .Work))), 2#usize) ∧
      Nonempty (ActualReturn.RefusalPrefix
        (ActualPacketContext.nextCall shortFirst.completion shortFirst.after).input
        (ActualPacketContext.nextCall shortFirst.completion shortFirst.after).capacity
        (ActualPacketContext.nextCall shortFirst.completion shortFirst.after).guard
        (ActualPacketContext.nextCall shortFirst.completion shortFirst.after).left
        (ActualPacketContext.nextCall shortFirst.completion shortFirst.after).right
        (ActualPacketContext.nextCall shortFirst.completion shortFirst.after).head
        (ActualPacketContext.nextCall shortFirst.completion shortFirst.after).captures
        (ActualPacketContext.nextCall shortFirst.completion shortFirst.after).before (.Collection .Work) 2#usize) ∧
      ¬∃ packet : ClosedContinuation.Packet,
        packet.call = ActualPacketContext.nextCall shortFirst.completion shortFirst.after := by
  have returned := ActualReturn.refusal_prefix_program shortagePrefix
  have stopped := run_pair_second_refusal shortFirst returned
  exact ⟨shortFirst.program_return, stopped.1, ⟨shortagePrefix⟩, stopped.2⟩

private def tailFirst : ClosedContinuation.Packet :=
  ClosedContinuation.Packet.ofPrefix
    (firstPrefix true 11#usize 6#usize 5#usize
      (collect_returned _ _ rfl) (finish_returned false _ _ rfl))

private def tailPrefix : ActualReturn.RefusalPrefix .One 5#usize guard 1#usize 1#usize
    false captures 5#usize (.Tail collected (.One true)) 0#usize :=
  .finish collected 0#usize false (selection true) _ 0#usize
    (collect_returned _ _ rfl) (by simp [guard, vav_core.core.evaluate]) (selected_returned true)
    (by
      rw [Selection.finish, _root_.DependentPayload.Continuation.advance_exact]
      rfl)

theorem native_second_tail_refusal_keeps_actual_selection :
    dependent_sequential.Program.run tailFirst.call.program tailFirst.call.head tailFirst.call.before =
      ok (.Ok tailFirst.completion, 5#usize) ∧
      dependent_payload.continuation.collect .One 5#usize 5#usize = ok (.Ok collected, 0#usize) ∧
      dependent_payload.continuation.select collected 1#usize = ok (.Ok (selection true)) ∧
      Selection.finish (selection true) 0#usize = ok (.Err (.Tail collected (.One true)), 0#usize) ∧
      dependent_sequential.Program.run_pair tailFirst.call.program tailFirst.call.head tailFirst.call.before =
        ok (.Ok (tailFirst.completion, .Err (.Effect (.Tail collected (.One true)))), 0#usize) ∧
      ¬∃ packet : ClosedContinuation.Packet,
        packet.call = ActualPacketContext.nextCall tailFirst.completion tailFirst.after := by
  have returned := ActualReturn.refusal_prefix_program tailPrefix
  have stopped := run_pair_second_refusal tailFirst returned
  refine ⟨tailFirst.program_return, collect_returned _ _ rfl, selected_returned true, ?_, stopped⟩
  rw [Selection.finish, _root_.DependentPayload.Continuation.advance_exact]
  rfl

/-- Conditional outer failures retain no normal final remainder and manufacture no completed packet. -/
theorem native_outer_results_have_no_normal_residual (call : ClosedContinuation.Call)
    (first : ClosedContinuation.Packet) :
    (((∃ error, dependent_sequential.Program.run call.program call.head call.before = fail error) ∨
        dependent_sequential.Program.run call.program call.head call.before = div) →
      (∀ result after, dependent_sequential.Program.run_pair call.program call.head call.before ≠
        ok (result, after)) ∧
        ¬∃ packet : ClosedContinuation.Packet, packet.call = call) ∧
    (((∃ error, dependent_sequential.Program.run
          (ActualPacketContext.nextCall first.completion first.after).program
          (ActualPacketContext.nextCall first.completion first.after).head
          (ActualPacketContext.nextCall first.completion first.after).before = fail error) ∨
        dependent_sequential.Program.run (ActualPacketContext.nextCall first.completion first.after).program
          (ActualPacketContext.nextCall first.completion first.after).head
          (ActualPacketContext.nextCall first.completion first.after).before = div) →
      (∀ result after, dependent_sequential.Program.run_pair first.call.program first.call.head
        first.call.before ≠ ok (result, after)) ∧
        ¬∃ packet : ClosedContinuation.Packet,
          packet.call = ActualPacketContext.nextCall first.completion first.after) := by
  constructor
  · rintro (⟨error, failed⟩ | diverged)
    · exact (run_pair_first_failure failed).2
    · exact (run_pair_first_divergence diverged).2
  · rintro (⟨error, failed⟩ | diverged)
    · exact (run_pair_second_failure first failed).2
    · exact (run_pair_second_divergence first diverged).2

end Minerva.Verification.DependentPayload.Sequential.NativePacketPairExamples

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPairExamples.native_returns_keep_whole_packets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPairExamples.native_returns_keep_whole_packets
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPairExamples.native_crossing_rejects_old_root_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPairExamples.native_crossing_rejects_old_root_append
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPairExamples.admission_at_exact_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPairExamples.admission_at_exact_eight
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPairExamples.large_selector_admitted_then_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPairExamples.large_selector_admitted_then_refused
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPairExamples.native_first_refusal_bypasses_second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPairExamples.native_first_refusal_bypasses_second
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPairExamples.native_second_collection_refusal_keeps_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPairExamples.native_second_collection_refusal_keeps_first
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPairExamples.native_second_tail_refusal_keeps_actual_selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPairExamples.native_second_tail_refusal_keeps_actual_selection
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPairExamples.native_outer_results_have_no_normal_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPairExamples.native_outer_results_have_no_normal_residual
