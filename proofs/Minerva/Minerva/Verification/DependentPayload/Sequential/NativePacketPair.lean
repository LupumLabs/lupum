import Minerva.Verification.DependentPayload.Sequential.ActualPacketContext
import DependentPayload.Sequential.Bounds

/-! The generated pair uses the first returned advanced child and exact remainder.
Its fixed second source is admitted for every selector with validation charge eight.
Admission establishes source formation, independently of later selection success.
Call linkage and logical packet-origin agreement remain separate obligations. -/

namespace Minerva.Verification.DependentPayload.Sequential.NativePacketPair

open Aeneas Aeneas.Std Result
open dependent_payload.continuation

/-- The generated helper reads the actual advanced child, not the requested slot. -/
theorem next_index_eq (completed : Completion) :
    dependent_sequential.next_index completed.advanced =
      ok (ActualPacketContext.nextIndex completed) := by
  rcases completed with ⟨collected, selected, advanced⟩
  cases advanced with
  | Zero bit =>
    cases bit <;> rfl
  | One trit =>
    cases trit <;> rfl
  | Two quart =>
    cases quart <;> rfl

/-- The generated constructor retains every fixed source field and both supplied selectors. -/
theorem next_source_eq (index : Usize) :
    dependent_sequential.next_source index =
      ok (ActualReturn.source .One 5#usize (.Parameter 0#usize) index index) := rfl

theorem next_source_height (index : Usize) :
    _root_.DependentPayload.Sequential.sourceHeight
      (ActualReturn.source .One 5#usize (.Parameter 0#usize) index index) = 4 := rfl

theorem next_source_nodes (index : Usize) :
    _root_.DependentPayload.Sequential.sourceNodes
      (ActualReturn.source .One 5#usize (.Parameter 0#usize) index index) = 8 := rfl

/-- Both branches validate for every Usize selector, using only the available validation allowance. -/
theorem next_source_admitted (index before : Usize) (enough : 8 ≤ before.val) :
    ∃ after,
      dependent_sequential.Program.new
          (ActualReturn.source .One 5#usize (.Parameter 0#usize) index index)
          (⟨[], by simp⟩ : Slice Bool) before =
        ok (.Ok ⟨ActualReturn.source .One 5#usize (.Parameter 0#usize) index index,
          (⟨[], by simp⟩ : Slice Bool)⟩, after) ∧
      after.val + 8 = before.val := by
  have represented : ∃ command : _root_.DependentPayload.RetainedSource.Command 1 .start .advanced,
      _root_.DependentPayload.Sequential.Represents
        (ActualReturn.source .One 5#usize (.Parameter 0#usize) index index) command := by
    refine ⟨_, .sequence (.collect .One 5#usize)
      (.sequence (.branch (.parameter 0#usize (by decide)) (.select index) (.select index)) .advance)⟩
  obtain ⟨command, represented⟩ := represented
  obtain ⟨after, returned, cost⟩ := _root_.DependentPayload.Sequential.new_complete
    (⟨[], by simp⟩ : Slice Bool) represented before
    (by rw [next_source_height]; decide) (by rw [next_source_nodes]; exact enough)
  exact ⟨after, returned, by simpa only [next_source_nodes] using cost⟩

/-- Exact correspondence includes first refusal and outer failure or divergence. -/
theorem run_pair_eq (call : ClosedContinuation.Call) :
    dependent_sequential.Program.run_pair call.program call.head call.before =
      ActualPacketContext.run call := by
  rw [dependent_sequential.Program.run_pair, ActualPacketContext.run]
  cases first : dependent_sequential.Program.run call.program call.head call.before with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨outcome, middle⟩
    cases outcome with
    | Err _ => rfl
    | Ok completed =>
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
        dependent_sequential.continuation.Completion.impl.advanced, next_index_eq, next_source_eq]
      rfl

theorem run_pair_of_packets (first second : ClosedContinuation.Packet)
    (linked : second.call = ActualPacketContext.nextCall first.completion first.after) :
    dependent_sequential.Program.run_pair first.call.program first.call.head first.call.before =
      ok (.Ok (first.completion, .Ok second.completion), second.after) := by
  rw [run_pair_eq]
  exact ActualPacketContext.run_of_packets first second linked

theorem run_pair_first_refusal {call : ClosedContinuation.Call} {error : dependent_sequential.ExecutionError}
    {after : Usize}
    (refused : dependent_sequential.Program.run call.program call.head call.before =
      ok (.Err error, after)) :
    dependent_sequential.Program.run_pair call.program call.head call.before = ok (.Err error, after) ∧
      ¬∃ packet : ClosedContinuation.Packet, packet.call = call := by
  rw [run_pair_eq]
  exact ActualPacketContext.first_refusal refused

theorem run_pair_second_refusal (first : ClosedContinuation.Packet)
    {error : dependent_sequential.ExecutionError} {after : Usize}
    (refused : dependent_sequential.Program.run
        (ActualPacketContext.nextCall first.completion first.after).program
        (ActualPacketContext.nextCall first.completion first.after).head
        (ActualPacketContext.nextCall first.completion first.after).before = ok (.Err error, after)) :
    dependent_sequential.Program.run_pair first.call.program first.call.head first.call.before =
        ok (.Ok (first.completion, .Err error), after) ∧
      ¬∃ packet : ClosedContinuation.Packet,
        packet.call = ActualPacketContext.nextCall first.completion first.after := by
  rw [run_pair_eq]
  exact ActualPacketContext.second_refusal first refused

theorem run_pair_first_failure {call : ClosedContinuation.Call} {error : Aeneas.Std.Error}
    (failed : dependent_sequential.Program.run call.program call.head call.before = fail error) :
    dependent_sequential.Program.run_pair call.program call.head call.before = fail error ∧
      (∀ result after, dependent_sequential.Program.run_pair call.program call.head call.before ≠
        ok (result, after)) ∧
      ¬∃ packet : ClosedContinuation.Packet, packet.call = call := by
  simp only [run_pair_eq]
  exact ActualPacketContext.first_failure failed

theorem run_pair_first_divergence {call : ClosedContinuation.Call}
    (diverged : dependent_sequential.Program.run call.program call.head call.before = div) :
    dependent_sequential.Program.run_pair call.program call.head call.before = div ∧
      (∀ result after, dependent_sequential.Program.run_pair call.program call.head call.before ≠
        ok (result, after)) ∧
      ¬∃ packet : ClosedContinuation.Packet, packet.call = call := by
  simp only [run_pair_eq]
  exact ActualPacketContext.first_divergence diverged

theorem run_pair_second_failure (first : ClosedContinuation.Packet) {error : Aeneas.Std.Error}
    (failed : dependent_sequential.Program.run
        (ActualPacketContext.nextCall first.completion first.after).program
        (ActualPacketContext.nextCall first.completion first.after).head
        (ActualPacketContext.nextCall first.completion first.after).before = fail error) :
    dependent_sequential.Program.run_pair first.call.program first.call.head first.call.before = fail error ∧
      (∀ result after, dependent_sequential.Program.run_pair first.call.program first.call.head
        first.call.before ≠ ok (result, after)) ∧
      ¬∃ packet : ClosedContinuation.Packet,
        packet.call = ActualPacketContext.nextCall first.completion first.after := by
  simp only [run_pair_eq]
  exact ActualPacketContext.second_failure first failed

theorem run_pair_second_divergence (first : ClosedContinuation.Packet)
    (diverged : dependent_sequential.Program.run
        (ActualPacketContext.nextCall first.completion first.after).program
        (ActualPacketContext.nextCall first.completion first.after).head
        (ActualPacketContext.nextCall first.completion first.after).before = div) :
    dependent_sequential.Program.run_pair first.call.program first.call.head first.call.before = div ∧
      (∀ result after, dependent_sequential.Program.run_pair first.call.program first.call.head
        first.call.before ≠ ok (result, after)) ∧
      ¬∃ packet : ClosedContinuation.Packet,
        packet.call = ActualPacketContext.nextCall first.completion first.after := by
  simp only [run_pair_eq]
  exact ActualPacketContext.second_divergence first diverged

end Minerva.Verification.DependentPayload.Sequential.NativePacketPair

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPair.next_index_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPair.next_index_eq
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPair.next_source_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPair.next_source_eq
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPair.next_source_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPair.next_source_height
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPair.next_source_nodes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPair.next_source_nodes
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPair.next_source_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPair.next_source_admitted
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPair.run_pair_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPair.run_pair_eq
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPair.run_pair_of_packets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPair.run_pair_of_packets
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPair.run_pair_first_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPair.run_pair_first_refusal
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPair.run_pair_second_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPair.run_pair_second_refusal
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPair.run_pair_first_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPair.run_pair_first_failure
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPair.run_pair_first_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPair.run_pair_first_divergence
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPair.run_pair_second_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPair.run_pair_second_failure
/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePacketPair.run_pair_second_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePacketPair.run_pair_second_divergence
