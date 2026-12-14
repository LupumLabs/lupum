import Minerva.Verification.DependentPayload.WriterModel

/-! Closed phase controls with packets checked by actual generated continuations. -/

namespace Minerva.Verification.DependentPayload.WriterModel.Examples

open Aeneas Aeneas.Std Result
open dependent_payload.collection dependent_payload.continuation
open dependent_writer (Packet)

private def falseCompletion : Completion :=
  ⟨⟨.One, _root_.DependentPayload.Collection.vector .One⟩, .One false, .One .One⟩

private def trueCompletion : Completion :=
  ⟨⟨.One, _root_.DependentPayload.Collection.vector .One⟩, .One true, .One .Two⟩

private def falsePacket : Packet := ⟨0#usize, falseCompletion⟩
private def truePacket : Packet := ⟨1#usize, trueCompletion⟩

/-- This packet preserves the numeral but changes the actual selected slot. -/
private def swappedPacket : Packet := ⟨0#usize, trueCompletion⟩

private theorem run_false : run .One 5#usize 0#usize 8#usize =
    ok (.Ok falseCompletion, 2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem run_true : run .One 5#usize 1#usize 8#usize =
    ok (.Ok trueCompletion, 2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem false_checked : Checked .One falsePacket :=
  _root_.DependentPayload.Continuation.formed run_false

private theorem true_checked : Checked .One truePacket :=
  _root_.DependentPayload.Continuation.formed run_true

/-- Equal dimensions retain different actual children and numeric source slots. -/
theorem same_descriptor_distinct_child :
    Checked .One falsePacket ∧ Checked .One truePacket ∧
    (_root_.DependentPayload.Collection.decode falsePacket.completion.selected).1 =
      (_root_.DependentPayload.Collection.decode truePacket.completion.selected).1 ∧
    falsePacket.index = 0#usize ∧ truePacket.index = 1#usize ∧
    (numeral falsePacket.completion).val = 1 ∧
    (numeral truePacket.completion).val = 2 :=
  ⟨false_checked, true_checked, rfl, rfl, rfl, rfl, rfl⟩

/-- A matching numeral does not permit changing the complete packet or its slot. -/
theorem exact_packet_swaps_rejected :
    numeral swappedPacket.completion = numeral truePacket.completion ∧
    ¬ Checked .One swappedPacket ∧
    ¬ Step (.pending truePacket 9#u32) (.write swappedPacket) (.written swappedPacket) ∧
    ¬ Step (.pending truePacket 9#u32) (.write truePacket) (.written swappedPacket) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro checked
    have selected := checked_slot checked
    change (some (.One false) : Option Payload) = some (.One true) at selected
    cases selected
  · intro step
    have same := congrArg (fun packet => packet.index.val) (step_packet step).2
    change (0 : Nat) = 1 at same
    omega
  · intro step
    have same := congrArg (fun packet => packet.index.val) (step_packet step).1
    change (0 : Nat) = 1 at same
    omega

/-- All three prefixes are genuine histories; the completed word is ordered. -/
theorem full_ordered_word :
    Run (.pending truePacket 9#u32) [] (.pending truePacket 9#u32) ∧
    Run (.pending truePacket 9#u32) [.write truePacket] (.written truePacket) ∧
    Run (.pending truePacket 9#u32) [.write truePacket, .release truePacket]
      (.released truePacket) ∧
    writeCount [.write truePacket, .release truePacket] = 1 ∧
    (∀ word last, Run (.pending truePacket 9#u32) word last →
      (word = [] ∧ last = .pending truePacket 9#u32) ∨
      (word = [.write truePacket] ∧ last = .written truePacket) ∨
      (word = [.write truePacket, .release truePacket] ∧ last = .released truePacket)) := by
  refine ⟨.nil _, .cons (.write truePacket 9#u32) (.nil _),
    complete truePacket 9#u32, rfl, ?_⟩
  intro word last history
  exact (run_pending_iff truePacket 9#u32 word last).mp history

/-- Writing replaces a nonzero old store; release preserves that exact value. -/
theorem store_and_unfinished_release :
    (State.pending truePacket 9#u32).store = 9#u32 ∧
    (State.written truePacket).store = 2#u32 ∧
    (State.released truePacket).store = 2#u32 ∧
    (State.pending truePacket 9#u32).obligation = some (.write truePacket) ∧
    (State.written truePacket).obligation = some (.release truePacket) ∧
    (State.released truePacket).obligation = none ∧
    Enabled (.written truePacket) ∧ ¬ Terminal (.written truePacket) ∧
    Terminal (.released truePacket) ∧ Final (.released truePacket) := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, written_enabled truePacket,
    written_not_terminal truePacket, ?_, ⟨truePacket, rfl⟩⟩
  · apply UScalar.eq_of_val_eq
    rfl
  · apply UScalar.eq_of_val_eq
    rfl
  · exact (terminal_iff_final (.released truePacket)).mpr ⟨truePacket, rfl⟩

/-- Neither duplicate writes nor premature or repeated releases are transitions. -/
theorem invalid_ordering_rejected :
    (∀ last, ¬ Run (.pending truePacket 9#u32)
      [.write truePacket, .write truePacket] last) ∧
    (∀ last, ¬ Run (.pending truePacket 9#u32) [.release truePacket] last) ∧
    (∀ last, ¬ Step (.released truePacket) (.release truePacket) last) := by
  refine ⟨?_, ?_, ?_⟩
  · intro last history
    cases history with
    | cons step rest =>
        cases step
        cases rest with
        | cons step _ => cases step
  · intro last history
    cases history with
    | cons step _ => cases step
  · intro last step
    cases step

/-- Actual checked source association and complete packet survive both phases. -/
theorem checked_slot_and_store_preserved :
    Checked .One (State.released truePacket).packet ∧
    (State.released truePacket).packet.index = 1#usize ∧
    (State.released truePacket).packet.completion.collected.values.val[1]? =
      some (.One true) ∧
    (State.released truePacket).packet.completion.advanced = .One .Two ∧
    (State.released truePacket).store.val = true_checked.value.val ∧
    (∀ event : Event, event ∈ [.write truePacket, .release truePacket] →
      event.packet = truePacket) ∧
    writeCount [.write truePacket, .release truePacket] ≤ 1 := by
  have history := complete truePacket 9#u32
  refine ⟨run_checked (first := .pending truePacket 9#u32) true_checked history,
    rfl, checked_slot true_checked, rfl,
    checked_numeral true_checked, run_events history, write_once history⟩

end Minerva.Verification.DependentPayload.WriterModel.Examples

/--
info: 'Minerva.Verification.DependentPayload.WriterModel.Examples.same_descriptor_distinct_child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.Examples.same_descriptor_distinct_child

/--
info: 'Minerva.Verification.DependentPayload.WriterModel.Examples.exact_packet_swaps_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.Examples.exact_packet_swaps_rejected

/--
info: 'Minerva.Verification.DependentPayload.WriterModel.Examples.full_ordered_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.Examples.full_ordered_word

/--
info: 'Minerva.Verification.DependentPayload.WriterModel.Examples.store_and_unfinished_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.Examples.store_and_unfinished_release

/--
info: 'Minerva.Verification.DependentPayload.WriterModel.Examples.invalid_ordering_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.Examples.invalid_ordering_rejected

/--
info: 'Minerva.Verification.DependentPayload.WriterModel.Examples.checked_slot_and_store_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.Examples.checked_slot_and_store_preserved
