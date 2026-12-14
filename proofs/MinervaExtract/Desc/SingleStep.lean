import Desc.Evaluation

open Aeneas Aeneas.Std Result ControlFlow WP
open affectio

namespace Desc

private theorem first_index : 0#usize + 1#usize = ok 1#usize := by
  obtain ⟨next, call, value⟩ := spec_imp_exists
    (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have same : next = 1#usize := UScalar.eq_of_val_eq (by simpa using value)
  simpa [same] using call

/-- A stopped singleton needs no extra room in the original state's prefix. -/
theorem run_single_stopped (program : desc.Program) (env : Slice Bool)
    (before : desc.State) (step : desc.Step) (outcome : desc.Outcome)
    (single : program.steps.val = [step])
    (primitive : desc.primitive step env (initialPacket before) before =
      ok (.Stopped outcome)) :
    desc.run_admitted program env before = ok outcome := by
  have index : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice desc.Step)
      program.steps 0#usize = ok step := by
    simpa [single] using vec_index program.steps 0#usize (by simp [single])
  have start : 0#usize < alloc.vec.Vec.len program.steps := by scalar_tac
  obtain ⟨trace, ht, htv⟩ := append_all_spec (alloc.vec.Vec.new desc.Event)
    outcome.trace.deref (by simpa [deref_val] using outcome.trace.property)
  have sameTrace : trace = outcome.trace := Subtype.ext (by simpa [deref_val] using htv)
  subst trace
  obtain ⟨history, hh, hhv⟩ := append_packets_spec (alloc.vec.Vec.new desc.Packet)
    outcome.history.deref (by simpa [deref_val] using outcome.history.property)
  have sameHistory : history = outcome.history := Subtype.ext (by simpa [deref_val] using hhv)
  subst history
  simp only [initialPacket] at primitive
  simp only [desc.run_admitted, state_clone, bind_tc_ok]
  unfold desc.run_admitted_loop
  rw [loop.eq_1]
  simp [desc.run_admitted_loop.body, start,
    core.option.Option.is_none, index, state_clone, primitive, ht, hh,
    first_index]
  rw [loop.eq_1]
  simp

theorem run_single_returned (program : desc.Program) (env : Slice Bool)
    (before : desc.State) (step : desc.Step) (packet : desc.Packet) (after : desc.State)
    (single : program.steps.val = [step])
    (primitive : desc.primitive step env (initialPacket before) before =
      ok (.Returned packet after)) :
    ∃ outcome, desc.run_admitted program env before = ok outcome ∧
      outcome.tag = .Ok ∧ outcome.history.val = [packet] ∧
      outcome.resource = some after ∧ outcome.trace.val = [.Write after.key packet.value] := by
  have index : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice desc.Step)
      program.steps 0#usize = ok step := by
    simpa [single] using vec_index program.steps 0#usize (by simp [single])
  have start : 0#usize < alloc.vec.Vec.len program.steps := by scalar_tac
  obtain ⟨trace, ht, htv⟩ := vec_push (alloc.vec.Vec.new desc.Event)
    (.Write after.key packet.value) (by scalar_tac)
  obtain ⟨history, hh, hhv⟩ := vec_push (alloc.vec.Vec.new desc.Packet) packet (by scalar_tac)
  refine ⟨{ tag := .Ok, history, resource := some after, trace }, ?_, rfl,
    by simpa using hhv, rfl, by simpa using htv⟩
  simp only [initialPacket] at primitive
  simp only [desc.run_admitted, state_clone, bind_tc_ok]
  unfold desc.run_admitted_loop
  rw [loop.eq_1]
  simp [desc.run_admitted_loop.body, start,
    core.option.Option.is_none, index, state_clone, primitive, ht, packet_clone, hh,
    first_index]
  rw [loop.eq_1]
  simp [single]

end Desc

/-- info: 'Desc.run_single_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.run_single_stopped

/-- info: 'Desc.run_single_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.run_single_returned
