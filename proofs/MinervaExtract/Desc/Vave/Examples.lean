import Desc.Vave.Support
import Desc.SourceExamples

open Aeneas Aeneas.Std Result affectio vav_core
open MinervaExtract.ResultModel

namespace Desc.Vave.Examples

open Source

def nearLimit (identity : Std.U32) : desc.Store :=
  { identity, resources := ⟨[freshState 0#usize 2#u64], by scalar_tac⟩,
    leases := ⟨[18446744073709551614#u64], by scalar_tac⟩,
    trace := alloc.vec.Vec.new desc.Event }

def origin (identity : Std.U32) : Claim :=
  ⟨⟨identity, 0#usize, 18446744073709551614#u64⟩, freshState 0#usize 2#u64⟩

theorem nearLimit_owns (identity : Std.U32) : Owns (nearLimit identity) [origin identity] := by
  have invariant : StoreInvariant (nearLimit identity) := by
    refine ⟨rfl, ?_⟩
    intro index bound
    have zero : index = 0 := by simpa [nearLimit] using bound
    subst index
    rfl
  refine ⟨invariant, by simp, ?_⟩
  intro entry member
  simp only [List.mem_singleton] at member
  subst entry
  exact view_live invariant.shape ⟨rfl, rfl⟩ rfl

theorem nearLimit_ready (bit : Bool) (identity : Std.U32) :
    Ready (SourceExamples.checked bit) (SourceExamples.inputs bit)
      (nearLimit identity) (origin identity) [] :=
  Ready.ofBounds _ _ (nearLimit_owns identity)
    (by simp [origin, freshState]; scalar_tac) (by simp [nearLimit]; scalar_tac)

private theorem fresh_append_cannot_stop (bit : Bool) {index : Nat} {state : desc.State}
    {prior : desc.Packet} {history : List desc.Packet} {trace : List desc.Event} {outcome : desc.Outcome}
    (path : ExecutionPrefix (primitive .Append bit) (Slice.new Bool) (freshState 0#usize 2#u64)
      index state prior history trace (some outcome)) : False := by
  cases path with
  | stopped previous bound step =>
    simp only [primitive, List.length_singleton, Nat.lt_one_iff] at bound
    cases bound
    cases previous
    have notMax : 0#u64 ≠ core.num.U64.MAX := by decide
    simp [PrimitiveTrace, primitive, freshState, kind, notMax] at step

private theorem fresh_append_succeeds (bit : Bool) {outcome : desc.Outcome}
    (path : RunProvenance (primitive .Append bit) (Slice.new Bool) (freshState 0#usize 2#u64) outcome) :
    outcome.tag = .Ok := by
  obtain ⟨index, state, prior, stopped, path, complete⟩ := path
  cases stopped with
  | none => exact complete.2.1
  | some terminal => exact (fresh_append_cannot_stop bit path).elim

/-- The first call can consume the final available generation after committing its write. -/
theorem exhausted_continuation_retains_write (bit : Bool) (identity : Std.U32) :
    ∃ endpoint after,
      vave.Prepared.run (prepare (SourceExamples.checked bit) (SourceExamples.inputs bit))
        (nearLimit identity) (origin identity).handle = ok (.Interrupted .Exhausted endpoint, after) ∧
      Owns after [claim endpoint] ∧ endpoint.owner.lease.val = U64.max ∧
      endpoint.state.prefix.val.length = 1 ∧
      after.trace.val = endpoint.observation.trace.val ∧ after.trace.val.length = 1 := by
  let checked := SourceExamples.checked bit
  let values := SourceExamples.inputs bit
  let ready := nearLimit_ready bit identity
  have owns := nearLimit_owns identity
  obtain ⟨outcome, evaluated, shape, traceBound, _, _, path⟩ :=
    run_admitted_bounded (primitive .Append bit) (Slice.new Bool) (origin identity).state
      (by simp [primitive, ScopedTerm])
      ⟨by simp [primitive, origin, freshState]; scalar_tac, by simp [primitive]; scalar_tac⟩
  have tag := fresh_append_succeeds bit path
  have present : outcome.resource.isSome = true := by simpa [OutcomeShape, tag] using shape
  obtain ⟨state, resource⟩ := Option.isSome_iff_exists.mp present
  have current : Current (nearLimit identity) (origin identity).handle := ⟨rfl, rfl⟩
  obtain ⟨lease, leaseValue, trace, traceValue, call, _⟩ := run_ok owns.invariant.shape current rfl
    (program := primitive .Append bit) (env := Slice.new Bool) rfl
    (by simp [origin]; scalar_tac) evaluated (by simp [nearLimit] at traceBound ⊢; scalar_tac)
  specialize call state resource
  let after : desc.Store := { nearLimit identity with
    resources := (nearLimit identity).resources.set 0#usize state,
    leases := (nearLimit identity).leases.set 0#usize lease, trace }
  let endpoint : vave.Endpoint := ⟨⟨identity, 0#usize, lease⟩, state, ⟨outcome.history, outcome.trace⟩⟩
  have outcomeEq : endpointOutcome endpoint .Ok = outcome := by
    cases outcome
    simp_all [endpointOutcome, endpoint]
  change desc.Store.run (nearLimit identity) (first checked values).program (origin identity).handle
    (Slice.new Bool) = ok (.Ok (outcome, some endpoint.owner), after) at call
  rw [← outcomeEq] at call
  have judgment := owns.run_judgment _ (Slice.new Bool) (admitted_scoped (first checked values).admitted)
    ready.firstRoom
  rw [call] at judgment
  change RunPost _ _ _ _ _ _ _ _ at judgment
  have retained := (judgment.returned_owns (returned endpoint .Ok)).1
  have exhausted : endpoint.owner.lease.val = U64.max := by
    simpa [endpoint, origin, U64.max_eq] using leaseValue
  have second := invoke_startup (run_exhausted retained.head
    (program := (next checked values (endpointOutcome endpoint .Ok) endpoint.state).program)
    (env := Slice.new Bool) rfl exhausted)
  have firstCall := invoke_returned endpoint call
  have selected := select_eq checked values endpoint (endpointOutcome endpoint .Ok)
  have lengths := successful_lengths judgment.provenance rfl (returned endpoint .Ok).resource
  simp only [first, request, primitive, List.length_singleton, returned, claim, endpointOutcome] at lengths
  refine ⟨endpoint, after, ?_, retained, exhausted, ?_, ?_, ?_⟩
  · change vave.Prepared.run (prepare checked values) (nearLimit identity) (origin identity).handle = _
    change vave.invoke after
      (next checked values (endpointOutcome endpoint .Ok) endpoint.state).program endpoint.owner = _ at second
    simp only [vave.Prepared.run, prepare, firstCall, bind_tc_ok, uncurry, selected, second]
  · simpa [origin, freshState] using lengths.2
  · simpa [nearLimit, endpointOutcome] using judgment.trace
  · rw [judgment.trace]
    simpa [nearLimit, endpointOutcome] using lengths.1

/-- Equal executions do not reconstruct data discarded by result projection. -/
theorem erased_return_does_not_determine_data
    {request : Desc.Request} {origin : Desc.Claim} {frame : List Desc.Claim}
    {before : desc.Store} {r : Desc.RunComputation}
    (judgment : Desc.RunJudgment request.program request.env origin frame before r)
    (subject : Desc.RunResult.Success) (after : desc.Store)
    (returned : Desc.RunResult.normalize r = ok (.Ok subject, after)) :
    let left := Desc.DependentResult.interpret (P := fun _ => Bool) judgment (fun _ _ => false)
    let right := Desc.DependentResult.interpret (P := fun _ => Bool) judgment (fun _ _ => true)
    State.mapValue Sigma.fst left = State.mapValue Sigma.fst right ∧ left ≠ right := by
  dsimp only
  constructor
  · simp only [Desc.DependentResult.interpret, Desc.DependentResult.certify_project]
  · change Desc.DependentResult.certify (fun _ => Bool) r (fun _ _ _ => false) ≠
      Desc.DependentResult.certify (fun _ => Bool) r (fun _ _ _ => true)
    rw [Desc.DependentResult.certify_return _ _ _ subject after returned,
      Desc.DependentResult.certify_return _ _ _ subject after returned]
    simp

end Desc.Vave.Examples

/-- info: 'Desc.Vave.Examples.nearLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Examples.nearLimit

/-- info: 'Desc.Vave.Examples.origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Examples.origin

/-- info: 'Desc.Vave.Examples.nearLimit_owns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Examples.nearLimit_owns

/-- info: 'Desc.Vave.Examples.nearLimit_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Examples.nearLimit_ready

/-- info: 'Desc.Vave.Examples.exhausted_continuation_retains_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Examples.exhausted_continuation_retains_write

/-- info: 'Desc.Vave.Examples.erased_return_does_not_determine_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Examples.erased_return_does_not_determine_data
