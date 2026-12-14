import Desc.SourceDependent

open Aeneas Aeneas.Std Result
open affectio vav_core

namespace Desc.SourceExamples

open Source SourceDependent

def program (firstBit : Bool) : owned.Program :=
  { arity := 0#u8, first := .Append, argument := .Constant firstBit,
    «then» := .Append, body := .CursorParity }

def checked (firstBit : Bool) : Checked (Vav.Owned.quote (program firstBit)) :=
  ⟨program firstBit, Vav.Owned.admit_quote _ (by simp [program, Vav.Owned.Scoped,
    Vav.Owned.PureScoped, Vav.Owned.BodyScoped])⟩

def inputs (firstBit : Bool) : Inputs (checked firstBit).program := Fin.elim0

theorem first_argument (firstBit : Bool) :
    (first (checked firstBit) (inputs firstBit)).program = primitive .Append firstBit := rfl

theorem actual_cursor_selects_the_second_bit (firstBit : Bool) (outcome : desc.Outcome)
    (state : desc.State) (one : state.prefix.val.length = 1) :
    (next (checked firstBit) (inputs firstBit) outcome state).program = primitive .Append true := by
  simp [next, checked, program, bodyValue, request, one]

theorem duplicated_input_is_rejected (firstBit : Bool) :
    owned.Program.admit
      { Vav.Owned.quote (program firstBit) with
        «then» := ⟨.Input, .Append, .CursorParity .AfterFirst⟩ } =
      ok (.Err (.Owner .Then)) := by
  simp [owned.Program.admit, owned.pure, program, Vav.Owned.quote, Vav.Owned.quotePure,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem mismatched_return_is_rejected (firstBit : Bool) :
    owned.Program.admit { Vav.Owned.quote (program firstBit) with cursor := .AfterFirst } =
      ok (.Err (.Support .Return)) := by
  simp [owned.Program.admit, owned.pure, program, Vav.Owned.quote, Vav.Owned.quotePure, Vav.Owned.quoteBody,
    core.result.Result.Insts.CoreOpsTry.branch]

/-- Fresh allocation inhabits the ownership and capacity premises of the source interpreter. -/
theorem allocated_ready (firstBit : Bool) (identity : Std.U32) :
    ∃ origin before,
      desc.Store.allocate
        { identity, resources := alloc.vec.Vec.new desc.State,
          leases := alloc.vec.Vec.new Std.U64, trace := alloc.vec.Vec.new desc.Event }
        2#u64 = ok (origin.handle, before) ∧
      origin.state = freshState 0#usize 2#u64 ∧
      Ready (checked firstBit) (inputs firstBit) before origin [] := by
  obtain ⟨handle, before, call, allocated, invariant⟩ :=
    (StoreInvariant.empty identity).allocate 2#u64 (by scalar_tac)
  let origin : Claim := ⟨handle, freshState 0#usize 2#u64⟩
  have owns : Owns before [origin] := by
    refine ⟨invariant, by simp, ?_⟩
    intro claim member
    simp only [List.mem_singleton] at member
    subst claim
    exact allocated.view (StoreInvariant.empty identity).shape
  refine ⟨origin, before, call, rfl, Ready.ofBounds _ _ owns ?_ ?_⟩
  · simp [origin, freshState]; scalar_tac
  · rw [allocated.trace]
    scalar_tac

theorem allocated_execution_returns (firstBit : Bool) (identity : Std.U32) :
    ∃ origin before, ∃ ready : Ready (checked firstBit) (inputs firstBit) before origin [],
      ∃ result after events, execute ready = ok (result, after) ∧ Owns after [] ∧
        after.trace.val = before.trace.val ++ events := by
  obtain ⟨origin, before, _, _, ready⟩ := allocated_ready firstBit identity
  exact ⟨origin, before, ready, execute_total ready⟩

end Desc.SourceExamples

/-- info: 'Desc.SourceExamples.program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceExamples.program

/-- info: 'Desc.SourceExamples.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceExamples.checked

/-- info: 'Desc.SourceExamples.inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceExamples.inputs

/-- info: 'Desc.SourceExamples.first_argument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceExamples.first_argument

/-- info: 'Desc.SourceExamples.actual_cursor_selects_the_second_bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceExamples.actual_cursor_selects_the_second_bit

/-- info: 'Desc.SourceExamples.duplicated_input_is_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceExamples.duplicated_input_is_rejected

/-- info: 'Desc.SourceExamples.mismatched_return_is_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceExamples.mismatched_return_is_rejected

/-- info: 'Desc.SourceExamples.allocated_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceExamples.allocated_ready

/-- info: 'Desc.SourceExamples.allocated_execution_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceExamples.allocated_execution_returns
