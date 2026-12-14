import Desc.Judgment

open Aeneas Aeneas.Std Result ControlFlow WP
open affectio

namespace Desc.JudgmentExamples

def appendProgram (bit tag : Bool) : desc.Program :=
  { arity := 0#usize,
    steps := ⟨[{ kind := .Append, term := .Constant bit, tag }], by scalar_tac⟩ }

theorem append_admitted (bit tag : Bool) :
    desc.Program.new (appendProgram bit tag).arity (appendProgram bit tag).steps =
      ok (.Ok (appendProgram bit tag)) := by
  unfold desc.Program.new desc.Program.new_loop
  rw [loop.eq_1]
  dsimp only
  rw [new_body _ _ _ (by simp [appendProgram])]
  simp only [appendProgram, scopeError]
  have hi : 0#usize + 1#usize = ok 1#usize := by
    obtain ⟨next, hnext, hval⟩ := spec_imp_exists
      (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have heq : next = 1#usize := UScalar.eq_of_val_eq (by simpa using hval)
    simpa [heq] using hnext
  rw [hi, bind_tc_ok]
  dsimp only
  rw [loop.eq_1]
  simp [desc.Program.new_loop.body]

/-- The continuation uses the returned receipt and current immutable allowance. -/
def afterReceipt (outcome : desc.Outcome) (state : desc.State) : Request :=
  let bit := (outcome.history.val.getLast?.map (fun packet => packet.witness.bit)).getD false
  let tag := state.allowance == 0#u64
  { program := appendProgram bit tag, env := Slice.new Bool,
    admitted := append_admitted bit tag, environment := rfl }

theorem actual_return_selects_source {program : desc.Program} {env : Slice Bool}
    {before after : desc.Store} {origin handle : desc.Handle} {state : desc.State} {outcome : desc.Outcome}
    (call : desc.Store.run before program origin env = ok (.Ok (outcome, some handle), after))
    (success : outcome.tag = .Ok) (returned : outcome.resource = some state) :
    thenRun (desc.Store.run before program origin env) (runNext afterReceipt) =
      desc.Store.run after (afterReceipt outcome state).program handle (Slice.new Bool) := by
  rw [call, thenRun_success _ _ _ success]
  simp only [runNext, returned]
  rfl

theorem refusal_keeps_current_packet {program : desc.Program} {env : Slice Bool}
    {before after : desc.Store} {origin : desc.Handle} {renewed : Option desc.Handle} {outcome : desc.Outcome}
    (call : desc.Store.run before program origin env = ok (.Ok (outcome, renewed), after))
    (refusal : outcome.tag = .Refusal) :
    thenRun (desc.Store.run before program origin env) (runNext afterReceipt) =
      ok (.Ok (outcome, renewed), after) := by
  rw [call, thenRun_stopped _ _ _ (Or.inl refusal)]

theorem fault_does_not_enter_continuation (outcome : desc.Outcome) (after : desc.Store)
    (fault : outcome.tag = .Fault) :
    thenRun (ok (.Ok (outcome, none), after)) (fun _ _ _ => fail .panic) =
      ok (.Ok (outcome, none), after) := thenRun_stopped _ _ _ (Or.inr fault) _

theorem malformed_success_is_rejected (outcome : desc.Outcome) (after : desc.Store)
    (success : outcome.tag = .Ok) :
    thenRun (ok (.Ok (outcome, none), after)) (runNext afterReceipt) = fail .assertionFailure := by
  rw [thenRun_success _ _ _ success]
  cases hr : outcome.resource <;> simp [runNext, hr]

theorem predicted_state_is_not_returned {outcome : desc.Outcome} {renewed : Option desc.Handle}
    (packet : Returned outcome renewed) {state : desc.State}
    (actual : outcome.resource = some state) : packet.claim.state = state :=
  Option.some.inj (packet.resource.symm.trans actual)

theorem receipt_changes_continuation (state : desc.State) (packet : desc.Packet) :
    (afterReceipt
      { tag := .Ok, history := ⟨[{ packet with witness := { packet.witness with bit := true } }],
          by scalar_tac⟩,
        resource := some state, trace := alloc.vec.Vec.new desc.Event } state).program ≠
    (afterReceipt
      { tag := .Ok, history := ⟨[{ packet with witness := { packet.witness with bit := false } }],
          by scalar_tac⟩,
        resource := some state, trace := alloc.vec.Vec.new desc.Event } state).program := by
  intro same
  have sameSteps := congrArg (fun p : desc.Program => p.steps.val) same
  simp [afterReceipt, appendProgram] at sameSteps

theorem combined_writes_reach_returned_state {program : desc.Program} {env : Slice Bool} {origin : Claim}
    {frame : List Claim} {before after : desc.Store} {r : RunComputation}
    (h : RunSequence program env origin frame before afterReceipt r)
    {outcome : desc.Outcome} {renewed : Option desc.Handle} {state : desc.State}
    (call : r = ok (.Ok (outcome, renewed), after)) (returned : outcome.resource = some state) :
    ∃ events, after.trace.val = before.trace.val ++ events ∧
      state.prefix.val = origin.state.prefix.val ++ writeBits events ∧
      SequencePath program env origin.state afterReceipt outcome events := by
  obtain ⟨events, _, _, trace, path⟩ := h.accepted call
  exact ⟨events, trace, (path.returned_replay returned).prefix_eq, path⟩

end Desc.JudgmentExamples

/-- info: 'Desc.JudgmentExamples.appendProgram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.JudgmentExamples.appendProgram

/-- info: 'Desc.JudgmentExamples.append_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.JudgmentExamples.append_admitted

/-- info: 'Desc.JudgmentExamples.afterReceipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.JudgmentExamples.afterReceipt

/-- info: 'Desc.JudgmentExamples.actual_return_selects_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.JudgmentExamples.actual_return_selects_source

/-- info: 'Desc.JudgmentExamples.refusal_keeps_current_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.JudgmentExamples.refusal_keeps_current_packet

/-- info: 'Desc.JudgmentExamples.fault_does_not_enter_continuation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.JudgmentExamples.fault_does_not_enter_continuation

/-- info: 'Desc.JudgmentExamples.malformed_success_is_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.JudgmentExamples.malformed_success_is_rejected

/-- info: 'Desc.JudgmentExamples.predicted_state_is_not_returned' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.JudgmentExamples.predicted_state_is_not_returned

/-- info: 'Desc.JudgmentExamples.receipt_changes_continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.JudgmentExamples.receipt_changes_continuation

/-- info: 'Desc.JudgmentExamples.combined_writes_reach_returned_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.JudgmentExamples.combined_writes_reach_returned_state
