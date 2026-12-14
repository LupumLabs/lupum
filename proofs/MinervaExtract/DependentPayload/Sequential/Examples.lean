import DependentPayload.Sequential.Bounds
import DependentPayload.Sequential.Rewrite
import DependentPayload.ContinuationExamples

/-! Complete generated calls distinguish stage admission, retained refusals, and both budgets. -/

namespace DependentPayload.Sequential.Examples

open Aeneas Aeneas.Std Result dependent_sequential
open MinervaExtract.ResultModel.State

def empty : Slice Bool := ⟨[], by simp⟩

def caller (input : dependent_payload.collection.Input) (capacity index : Usize) : Source :=
  .Sequence (.Sequence (.Collect input capacity) (.Select index)) .Advance

theorem caller_represents {arity : Nat} (input : dependent_payload.collection.Input) (capacity index : Usize) :
    Represents (caller input capacity index) (RetainedSource.caller (arity := arity) input capacity index) :=
  .sequence (.sequence (.collect input capacity) (.select index)) .advance

theorem caller_admitted (input : dependent_payload.collection.Input) (capacity index : Usize) :
    Program.new (caller input capacity index) empty 5#usize =
      ok (.Ok ⟨caller input capacity index, empty⟩, 0#usize) := by
  rw [new_exact]
  rfl

theorem caller_observes (input : dependent_payload.collection.Input) (capacity index remaining : Usize) (head : Bool) :
    Chronological.map Continuation.observe id (Program.run ⟨caller input capacity index, empty⟩ head remaining) =
      Chronological.map Continuation.observe ExecutionError.Effect
        (dependent_payload.continuation.run input capacity index remaining) := by
  rw [program_executes empty (caller_represents input capacity index), Chronological.map_comp]
  simp only [RetainedSource.observe_eraseAdvanced, id_eq]
  have same := congrArg (Chronological.map id ExecutionError.Effect)
    (RetainedSource.caller_interprets (arity := 1) (head, Dispatcher.captureEnv empty) input capacity index remaining)
  simpa only [Chronological.map_comp, id_eq, empty, List.length_nil, Nat.zero_add] using same

theorem last_fibre (head : Bool) :
    Chronological.map Continuation.observe id (Program.run ⟨caller .Two 5#usize 4#usize, empty⟩ head 8#usize) =
      ok (.Ok ⟨⟨.Two, Collection.vector .Two⟩, .Two .Two, ⟨2, by decide⟩, ⟨3, by decide⟩⟩, 2#usize) := by
  rw [caller_observes, Continuation.Examples.last_fibre]
  rfl

theorem tail_refusal (head : Bool) :
    Chronological.map Continuation.observe id (Program.run ⟨caller .Two 5#usize 4#usize, empty⟩ head 5#usize) =
      ok (.Err (.Effect (.Tail ⟨.Two, Collection.vector .Two⟩ (.Two .Two))), 0#usize) := by
  rw [caller_observes, Continuation.Examples.tail_refusal_keeps_selection]
  rfl

theorem complete_last_fibre (head : Bool) :
    Chronological.map Continuation.observe id (run (caller .Two 5#usize 4#usize) head empty 5#usize 8#usize) =
      ok (.Ok ⟨⟨.Two, Collection.vector .Two⟩, .Two .Two, ⟨2, by decide⟩, ⟨3, by decide⟩⟩, 0#usize, 2#usize) := by
  rw [run_after_admission (caller_admitted .Two 5#usize 4#usize)]
  have observed := last_fibre head
  cases result : Program.run ⟨caller .Two 5#usize 4#usize, empty⟩ head 8#usize with
  | fail | div => simp [result, Chronological.map] at observed
  | ok pair =>
      rcases pair with ⟨r, s⟩
      cases r <;> simp_all [Chronological.map, recordValidation]

theorem identity_admitted (input : dependent_payload.collection.Input) (capacity index : Usize) :
    Program.new (.Sequence .Identity (caller input capacity index)) empty 7#usize =
      ok (.Ok ⟨.Sequence .Identity (caller input capacity index), empty⟩, 0#usize) := by
  rw [new_exact]; rfl

theorem base_admitted_with_surplus (input : dependent_payload.collection.Input) (capacity index : Usize) :
    Program.new (caller input capacity index) empty 7#usize =
      ok (.Ok ⟨caller input capacity index, empty⟩, 2#usize) := by
  rw [new_exact]; rfl

theorem invalid_first_stage (head : Bool) (work : Usize) :
    run (.Select 0#usize) head empty 5#usize work =
      ok (.Err (.Admission (.Transition .Collected .Start)), 4#usize, work) := by
  apply admission_preserves_work
  rw [new_exact]
  rfl

theorem invalid_unselected_stage (head : Bool) (work : Usize) :
    run (.Branch (.Literal true) (caller .Zero 1#usize 0#usize) .Advance) head empty 8#usize work =
      ok (.Err (.Admission (.Transition .Selected .Start)), 0#usize, work) := by
  apply admission_preserves_work
  rw [new_exact]
  rfl

theorem mismatched_branch_outputs (head : Bool) (work : Usize) :
    run (.Branch (.Literal true) .Identity (.Collect .Zero 1#usize)) head empty 4#usize work =
      ok (.Err (.Admission (.Branches .Start .Collected)), 0#usize, work) := by
  apply admission_preserves_work
  rw [new_exact]
  rfl

theorem insufficient_validation (head : Bool) (work : Usize) :
    run (caller .Zero 1#usize 0#usize) head empty 4#usize work =
      ok (.Err (.Admission (.Validation .Work)), 0#usize, work) := by
  apply admission_preserves_work
  rw [new_exact]
  rfl

theorem source_identity_rewrite (head : Bool) (work : Usize) :
    Program.run ⟨.Sequence .Identity (caller .Zero 1#usize 0#usize), empty⟩ head work =
      Program.run ⟨caller .Zero 1#usize 0#usize, empty⟩ head work := by
  exact rewrite_execution empty (.sequence .identity (caller_represents _ _ _))
    (caller_represents _ _ _) (.single (.identity_left _)) head work

end DependentPayload.Sequential.Examples

/-- info: 'DependentPayload.Sequential.Examples.empty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Examples.empty

/-- info: 'DependentPayload.Sequential.Examples.caller' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Examples.caller

/-- info: 'DependentPayload.Sequential.Examples.caller_represents' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Examples.caller_represents

/-- info: 'DependentPayload.Sequential.Examples.caller_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Examples.caller_admitted

/-- info: 'DependentPayload.Sequential.Examples.caller_observes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Examples.caller_observes

/-- info: 'DependentPayload.Sequential.Examples.last_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Examples.last_fibre

/-- info: 'DependentPayload.Sequential.Examples.tail_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Examples.tail_refusal

/-- info: 'DependentPayload.Sequential.Examples.complete_last_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Examples.complete_last_fibre

/-- info: 'DependentPayload.Sequential.Examples.identity_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Examples.identity_admitted

/-- info: 'DependentPayload.Sequential.Examples.base_admitted_with_surplus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Examples.base_admitted_with_surplus

/-- info: 'DependentPayload.Sequential.Examples.invalid_first_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Examples.invalid_first_stage

/-- info: 'DependentPayload.Sequential.Examples.invalid_unselected_stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Examples.invalid_unselected_stage

/-- info: 'DependentPayload.Sequential.Examples.mismatched_branch_outputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Examples.mismatched_branch_outputs

/-- info: 'DependentPayload.Sequential.Examples.insufficient_validation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Examples.insufficient_validation

/-- info: 'DependentPayload.Sequential.Examples.source_identity_rewrite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Examples.source_identity_rewrite
