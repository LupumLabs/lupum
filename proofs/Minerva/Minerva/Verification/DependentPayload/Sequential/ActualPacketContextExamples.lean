import Minerva.Verification.DependentPayload.Sequential.ActualPacketContext

/-! Concrete two-call returns, separate root agreement, and stop boundaries.
The second generated call starts a fresh collection. No native chronology,
effectful bits result, dependent capture or restoration callback is asserted. -/

namespace Minerva.Verification.DependentPayload.Sequential.ActualPacketContextExamples

open Aeneas Aeneas.Std Result
open dependent_payload.continuation
open Minerva.Affect.DependentCode
open ActualPacketContext

private def captures : Slice Bool := ⟨[], by simp⟩
private def guard : dependent_sequential.dispatcher.core.Term := .Parameter 0#usize
private def collected : dependent_payload.collection.Collection :=
  ⟨.One, _root_.DependentPayload.Collection.vector .One⟩
private def selection (value : Bool) : Selection := ⟨collected, .One value⟩
private def completion (value : Bool) : Completion :=
  ⟨collected, .One value, .One (if value then .Two else .One)⟩

private theorem collect_14 : dependent_payload.continuation.collect .One 5#usize 14#usize =
    ok (.Ok collected, 9#usize) := by
  rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact]
  rfl

private theorem collect_8 : dependent_payload.continuation.collect .One 5#usize 8#usize =
    ok (.Ok collected, 3#usize) := by
  rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact]
  rfl

private theorem collect_11 : dependent_payload.continuation.collect .One 5#usize 11#usize =
    ok (.Ok collected, 6#usize) := by
  rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact]
  rfl

private theorem selected_returned (value : Bool) :
    dependent_payload.continuation.select collected (if value then 1#usize else 0#usize) =
      ok (.Ok (selection value)) := by
  cases value <;> rfl

private theorem finish_9 (value : Bool) : Selection.finish (selection value) 9#usize =
    ok (.Ok (completion value), 8#usize) := by
  rw [Selection.finish, _root_.DependentPayload.Continuation.advance_exact]
  cases value <;> rfl

private theorem finish_3 (value : Bool) : Selection.finish (selection value) 3#usize =
    ok (.Ok (completion value), 2#usize) := by
  rw [Selection.finish, _root_.DependentPayload.Continuation.advance_exact]
  cases value <;> rfl

private theorem finish_6 (value : Bool) : Selection.finish (selection value) 6#usize =
    ok (.Ok (completion value), 5#usize) := by
  rw [Selection.finish, _root_.DependentPayload.Continuation.advance_exact]
  cases value <;> rfl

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
    (firstPrefix decision 14#usize 9#usize 8#usize collect_14 (finish_9 (!decision)))

private def secondPrefix : ActualReturn.SuccessPrefix .One 5#usize guard 1#usize 1#usize
    false captures 8#usize (completion true) 2#usize where
  collected := collected
  afterCollect := 3#usize
  decision := false
  selected := selection true
  collectedReturned := collect_8
  guardReturned := by simp [guard, vav_core.core.evaluate]
  selectedReturned := selected_returned true
  completedReturned := finish_3 true

private def second : ClosedContinuation.Packet := ClosedContinuation.Packet.ofPrefix secondPrefix

private theorem second_linked : second.call = nextCall (first true).completion (first true).after := rfl

private def extended : LawfulPackets ActualPacketContext.context :=
  extend (first true) second second_linked (one_one_same_root (first true) second second_linked rfl)

private def twoSelection : Selection := ⟨collected, .Two .Zero⟩
private def twoCompletion : Completion := ⟨collected, .Two .Zero, .Two .One⟩

private def crossingPrefix : ActualReturn.SuccessPrefix .One 5#usize guard 2#usize 2#usize
    false captures 8#usize twoCompletion 2#usize where
  collected := collected
  afterCollect := 3#usize
  decision := false
  selected := twoSelection
  collectedReturned := collect_8
  guardReturned := by simp [guard, vav_core.core.evaluate]
  selectedReturned := by rfl
  completedReturned := by
    rw [Selection.finish, _root_.DependentPayload.Continuation.advance_exact]
    rfl

private def crossing : ClosedContinuation.Packet := ClosedContinuation.Packet.ofPrefix crossingPrefix
private theorem crossing_linked : crossing.call = nextCall (first false).completion (first false).after := rfl

/-- Different actual advanced children produce different second sources, with exact fixed captures. -/
theorem child_drives_second_source :
    (PacketContinuation.actualOrdinal (first true)).2.val = 1 ∧
      (PacketContinuation.actualOrdinal (first false)).2.val = 2 ∧
      (nextCall (first true).completion (first true).after).left = 1#usize ∧
      (nextCall (first false).completion (first false).after).left = 2#usize ∧
      (nextCall (first true).completion (first true).after).program.source ≠
        (nextCall (first false).completion (first false).after).program.source ∧
      (nextCall (first true).completion (first true).after).head = false ∧
      (nextCall (first true).completion (first true).after).captures.val = [] := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  intro same
  have tail := dependent_sequential.Source.Sequence.inj same |>.2
  have branch := dependent_sequential.Source.Sequence.inj tail |>.1
  have select := dependent_sequential.Source.Branch.inj branch |>.2.1
  have index := dependent_sequential.Source.Select.inj select
  have values := congrArg (fun value : Usize => value.val) index
  cases values

/-- Both generated equations ground One1 to One2 and the allowance handoff 14 to 8 to 2. -/
theorem two_actual_returns_keep_whole_packets :
    dependent_sequential.Program.run (first true).call.program (first true).call.head (first true).call.before =
      ok (.Ok (first true).completion, (first true).after) ∧
      dependent_sequential.Program.run second.call.program second.call.head second.call.before =
        ok (.Ok second.completion, second.after) ∧
      second.call = nextCall (first true).completion (first true).after ∧
      run (first true).call = ok (.Ok ((first true).completion, .Ok second.completion), second.after) ∧
      (first true).call.before = 14#usize ∧ (first true).after = 8#usize ∧
      second.call.before = (first true).after ∧ second.after = 2#usize ∧
      PacketContinuation.actualOrdinal (first true) = (⟨(1 : Fin 3), (1 : Fin 3)⟩ : Packet .ordinal) ∧
      PacketContinuation.actualOrdinal second = (⟨(1 : Fin 3), (2 : Fin 3)⟩ : Packet .ordinal) ∧
      PacketContinuation.descriptor second = PacketContinuation.descriptor (first true) :=
  ⟨(first true).program_return, second.program_return, second_linked,
    run_of_packets (first true) second second_linked, rfl, rfl, rfl, rfl, rfl,
    one_one_next_ordinal (first true) second second_linked rfl,
    one_one_same_root (first true) second second_linked rfl⟩

theorem two_actual_returns_keep_prefix :
    extended.root = PacketContinuation.descriptor (first true) ∧
      extended.lookup .ordinal 0 .root rfl = PacketContinuation.actualOrdinal (first true) ∧
      extended.lookup .ordinal 1 .root rfl = PacketContinuation.actualOrdinal second ∧
      HEq (extended.take PacketContinuation.context.length).packets
        (CompletedPacketContext.snapshot (first true)).packets ∧
      extended.eval (PacketContinuation.originTyping.weaken_append [⟨.ordinal, .root⟩]) =
        PacketContinuation.actualOrdinal (first true) :=
  ⟨extend_root _ _ _ _, extend_first _ _ _ _, extend_second _ _ _ _, extend_prefix_data _ _ _ _,
    (extend_eval_old _ _ _ _ PacketContinuation.originTyping).trans (PacketContinuation.origin_actual _)⟩

/-- Another actual packet cannot replace the second call or its returned whole completion. -/
theorem foreign_second_call_rejected :
    (first true).call ≠ nextCall (first true).completion (first true).after ∧
      dependent_sequential.Program.run (nextCall (first true).completion (first true).after).program
        (nextCall (first true).completion (first true).after).head
        (nextCall (first true).completion (first true).after).before ≠
          ok (.Ok (first true).completion, second.after) := by
  constructor
  · intro same
    have slots := congrArg (fun call : ClosedContinuation.Call => call.left.val) same
    cases slots
  · have actual := second.program_return
    rw [second_linked] at actual
    intro foreign
    rw [actual] at foreign
    cases foreign

/-- Genuine second-call success can change the descriptor and prevent append at the original root. -/
theorem second_crosses_descriptor_cannot_append :
    dependent_sequential.Program.run (first false).call.program (first false).call.head (first false).call.before =
      ok (.Ok (first false).completion, (first false).after) ∧
      dependent_sequential.Program.run crossing.call.program crossing.call.head crossing.call.before =
        ok (.Ok crossing.completion, crossing.after) ∧
      crossing.call = nextCall (first false).completion (first false).after ∧
      run (first false).call = ok (.Ok ((first false).completion, .Ok crossing.completion), crossing.after) ∧
      PacketContinuation.actualOrdinal (first false) = (⟨(1 : Fin 3), (2 : Fin 3)⟩ : Packet .ordinal) ∧
      PacketContinuation.actualOrdinal crossing = (⟨(2 : Fin 3), (1 : Fin 4)⟩ : Packet .ordinal) ∧
      (PacketContinuation.descriptor crossing ≠ PacketContinuation.descriptor (first false)) ∧
      (PacketContinuation.actualOrdinal crossing).1 ≠ cast (domain_interpret .ordinal)
        ((CompletedPacketContext.snapshot (first false)).eval
          (.root : Has PacketContinuation.context .root (.read Family.ordinal.domain))) := by
  have different : PacketContinuation.descriptor crossing ≠ PacketContinuation.descriptor (first false) := by
    intro same
    have values := congrArg Fin.val same
    cases values
  exact ⟨(first false).program_return, crossing.program_return, crossing_linked,
    run_of_packets (first false) crossing crossing_linked, rfl, rfl, different,
    fun agrees => different ((append_agreement_iff (first false) crossing).mp agrees)⟩

private def refusedCall : ClosedContinuation.Call :=
  ⟨.One, 0#usize, guard, 0#usize, 0#usize, false, captures, 0#usize⟩

private def refusedPrefix : ActualReturn.RefusalPrefix .One 0#usize guard 0#usize 0#usize
    false captures 0#usize (.Collection .Capacity) 0#usize :=
  .collect _ _ (by
    rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact]
    rfl)

/-- A first collection refusal returns through the first-error branch before any second call. -/
theorem first_normal_refusal_bypasses_second :
    dependent_sequential.Program.run refusedCall.program refusedCall.head refusedCall.before =
      ok (.Err (.Effect (.Collection .Capacity)), 0#usize) ∧
      run refusedCall = ok (.Err (.Effect (.Collection .Capacity)), 0#usize) ∧
      Nonempty (ActualReturn.RefusalPrefix refusedCall.input refusedCall.capacity refusedCall.guard
        refusedCall.left refusedCall.right refusedCall.head refusedCall.captures refusedCall.before
          (.Collection .Capacity) 0#usize) ∧
      ¬∃ packet : ClosedContinuation.Packet, packet.call = refusedCall := by
  have returned := ActualReturn.refusal_prefix_program refusedPrefix
  exact ⟨returned, first_effect_refusal returned⟩

private def shortFirst : ClosedContinuation.Packet :=
  ClosedContinuation.Packet.ofPrefix
    (firstPrefix true 8#usize 3#usize 2#usize collect_8 (finish_3 false))

private def shortagePrefix : ActualReturn.RefusalPrefix .One 5#usize guard 1#usize 1#usize
    false captures 2#usize (.Collection .Work) 2#usize :=
  .collect _ _ (by
    rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact]
    rfl)

/-- The first packet survives a second collection refusal; no completed second packet is manufactured. -/
theorem insufficient_second_residual_keeps_first_only :
    dependent_sequential.Program.run shortFirst.call.program shortFirst.call.head shortFirst.call.before =
      ok (.Ok shortFirst.completion, 2#usize) ∧
      (nextCall shortFirst.completion shortFirst.after).before = 2#usize ∧
      dependent_sequential.Program.run (nextCall shortFirst.completion shortFirst.after).program
        (nextCall shortFirst.completion shortFirst.after).head
        (nextCall shortFirst.completion shortFirst.after).before =
          ok (.Err (.Effect (.Collection .Work)), 2#usize) ∧
      run shortFirst.call = ok (.Ok (shortFirst.completion, .Err (.Effect (.Collection .Work))), 2#usize) ∧
      Nonempty (ActualReturn.RefusalPrefix (nextCall shortFirst.completion shortFirst.after).input
        (nextCall shortFirst.completion shortFirst.after).capacity (nextCall shortFirst.completion shortFirst.after).guard
        (nextCall shortFirst.completion shortFirst.after).left (nextCall shortFirst.completion shortFirst.after).right
        (nextCall shortFirst.completion shortFirst.after).head (nextCall shortFirst.completion shortFirst.after).captures
        (nextCall shortFirst.completion shortFirst.after).before (.Collection .Work) 2#usize) ∧
      ¬∃ packet : ClosedContinuation.Packet, packet.call = nextCall shortFirst.completion shortFirst.after := by
  have returned := ActualReturn.refusal_prefix_program shortagePrefix
  exact ⟨shortFirst.program_return, rfl, returned, second_effect_refusal shortFirst returned⟩

private def tailFirst : ClosedContinuation.Packet :=
  ClosedContinuation.Packet.ofPrefix
    (firstPrefix true 11#usize 6#usize 5#usize collect_11 (finish_6 false))

private def tailPrefix : ActualReturn.RefusalPrefix .One 5#usize guard 1#usize 1#usize
    false captures 5#usize (.Tail collected (.One true)) 0#usize :=
  .finish collected 0#usize false (selection true) _ 0#usize
    (by
      rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact]
      rfl)
    (by simp [guard, vav_core.core.evaluate]) (selected_returned true)
    (by
      rw [Selection.finish, _root_.DependentPayload.Continuation.advance_exact]
      rfl)

theorem second_tail_refusal_keeps_actual_selection :
    dependent_sequential.Program.run tailFirst.call.program tailFirst.call.head tailFirst.call.before =
      ok (.Ok tailFirst.completion, 5#usize) ∧
      dependent_payload.continuation.collect .One 5#usize 5#usize = ok (.Ok collected, 0#usize) ∧
      dependent_payload.continuation.select collected 1#usize = ok (.Ok (selection true)) ∧
      Selection.finish (selection true) 0#usize = ok (.Err (.Tail collected (.One true)), 0#usize) ∧
      dependent_sequential.Program.run (nextCall tailFirst.completion tailFirst.after).program
        (nextCall tailFirst.completion tailFirst.after).head (nextCall tailFirst.completion tailFirst.after).before =
          ok (.Err (.Effect (.Tail collected (.One true))), 0#usize) ∧
      run tailFirst.call = ok (.Ok (tailFirst.completion, .Err (.Effect (.Tail collected (.One true)))), 0#usize) ∧
      ¬∃ packet : ClosedContinuation.Packet, packet.call = nextCall tailFirst.completion tailFirst.after := by
  have returned := ActualReturn.refusal_prefix_program tailPrefix
  refine ⟨tailFirst.program_return, ?_, selected_returned true, ?_, returned,
    (second_refusal tailFirst returned).1, (second_refusal tailFirst returned).2⟩
  · rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact]
    rfl
  · rw [Selection.finish, _root_.DependentPayload.Continuation.advance_exact]
    rfl

/-- Conditional outer failure/divergence supplies neither normal final work nor a completed packet. -/
theorem outer_results_cannot_fabricate_normal_residual (call : ClosedContinuation.Call)
    (first : ClosedContinuation.Packet) :
    (((∃ error, dependent_sequential.Program.run call.program call.head call.before = fail error) ∨
        dependent_sequential.Program.run call.program call.head call.before = div) →
      (∀ result after, run call ≠ ok (result, after)) ∧
        ¬∃ packet : ClosedContinuation.Packet, packet.call = call) ∧
    (((∃ error, dependent_sequential.Program.run (nextCall first.completion first.after).program
          (nextCall first.completion first.after).head (nextCall first.completion first.after).before = fail error) ∨
        dependent_sequential.Program.run (nextCall first.completion first.after).program
          (nextCall first.completion first.after).head (nextCall first.completion first.after).before = div) →
      (∀ result after, run first.call ≠ ok (result, after)) ∧
        ¬∃ packet : ClosedContinuation.Packet, packet.call = nextCall first.completion first.after) := by
  constructor
  · rintro (⟨error, failed⟩ | diverged)
    · exact (first_failure failed).2
    · exact (first_divergence diverged).2
  · rintro (⟨error, failed⟩ | diverged)
    · exact (second_failure first failed).2
    · exact (second_divergence first diverged).2

end Minerva.Verification.DependentPayload.Sequential.ActualPacketContextExamples

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContextExamples.child_drives_second_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContextExamples.child_drives_second_source

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContextExamples.two_actual_returns_keep_whole_packets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContextExamples.two_actual_returns_keep_whole_packets

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContextExamples.two_actual_returns_keep_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContextExamples.two_actual_returns_keep_prefix

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContextExamples.foreign_second_call_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContextExamples.foreign_second_call_rejected

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContextExamples.second_crosses_descriptor_cannot_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContextExamples.second_crosses_descriptor_cannot_append

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContextExamples.first_normal_refusal_bypasses_second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContextExamples.first_normal_refusal_bypasses_second

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContextExamples.insufficient_second_residual_keeps_first_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContextExamples.insufficient_second_residual_keeps_first_only

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContextExamples.second_tail_refusal_keeps_actual_selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContextExamples.second_tail_refusal_keeps_actual_selection

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContextExamples.outer_results_cannot_fabricate_normal_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContextExamples.outer_results_cannot_fabricate_normal_residual
