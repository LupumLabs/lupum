import DependentPayload.Dispatcher.Admission
import DependentPayload.CollectionRewriteExecution

/-! Constructor-derived semantics for the extracted borrowed dispatcher. -/

namespace DependentPayload.Dispatcher

open Aeneas Aeneas.Std Result dependent_dispatcher Vav.Indexed

namespace Source

def forget : dependent_dispatcher.Source → Collection.Rewrite.Source
  | .Collect input => .collect input
  | .Branch c y n => .branch c (forget y) (forget n)

def indexed {arity : Nat} : (source : dependent_dispatcher.Source) → Scoped arity source →
    Collection.Rewrite.Program arity
  | .Collect input, _ => .collect input
  | .Branch c y n, scope => .branch (ofScoped c scope.1) (indexed y scope.2.1) (indexed n scope.2.2)

theorem represents {arity : Nat} (source : dependent_dispatcher.Source) (scope : Scoped arity source) :
    Collection.Rewrite.Represents (forget source) (indexed source scope) := by
  induction source with
  | Collect => exact .collect _
  | Branch c y n ihy ihn => exact .branch (ofScoped_encodes c scope.1) (ihy scope.2.1) (ihn scope.2.2)

def selected (source : dependent_dispatcher.Source) (values : Nat → Bool) : dependent_payload.collection.Input :=
  match source with
  | .Collect input => input
  | .Branch c y n => if Vav.targetMeaning c values then selected y values else selected n values

theorem selected_indexed {arity : Nat} (source : dependent_dispatcher.Source)
    (scope : Scoped arity source) (values : Nat → Bool) :
    Collection.Rewrite.selected (indexed source scope) (Env.ofInputs arity values) =
      selected source values := by
  induction source with
  | Collect => rfl
  | Branch c y n ihy ihn =>
      simp only [indexed, Collection.Rewrite.selected, ofScoped_meaning, selected, ihy, ihn]

end Source

def captureEnv (captures : Slice Bool) : Env captures.val.length :=
  Env.ofInputs captures.val.length (fun i => captures.val[i]?.getD false)

theorem captures_agree (captures : Slice Bool) : Vav.Evaluation.Captures (captureEnv captures) captures := by
  refine ⟨rfl, fun slot => ?_⟩
  simp [captureEnv, lookup_ofInputs]

def inputs (head : Bool) (captures : Slice Bool) : Nat → Bool
  | 0 => head
  | i + 1 => captures.val[i]?.getD false

theorem inputs_env (head : Bool) (captures : Slice Bool) :
    Env.ofInputs (captures.val.length + 1) (inputs head captures) = (head, captureEnv captures) := rfl

theorem execute_forget (source : dependent_dispatcher.Source) (head : Bool)
    (captures : Slice Bool) (capacity remaining : Usize) :
    execute source head captures capacity remaining =
      Collection.Rewrite.execute (Source.forget source) head captures capacity remaining := by
  induction source with
  | Collect => rw [execute]; rfl
  | Branch c y n ihy ihn =>
      simp only [execute, Source.forget, Collection.Rewrite.execute, ihy, ihn]

theorem execute_model (source : dependent_dispatcher.Source) (head : Bool)
    (captures : Slice Bool) (scope : Scoped (captures.val.length + 1) source)
    (capacity remaining : Usize) :
    execute source head captures capacity remaining =
      ok (Collection.model (Source.selected source (inputs head captures)) capacity remaining) := by
  rw [execute_forget, Collection.Rewrite.execute_represents (Source.represents source scope)
    (captureEnv captures) captures (captures_agree captures) head,
    Collection.Rewrite.run_selected, ← inputs_env, Source.selected_indexed, Collection.collect_exact]

/-- The model preserves admission and collection refusals and both returned budgets. -/
def runModel (source : dependent_dispatcher.Source) (head : Bool) (captures : Slice Bool)
    (capacity validation work : Usize) :
    (core.result.Result dependent_payload.collection.Collection dependent_dispatcher.Error) × Usize × Usize :=
  match validateModel source (Slice.len captures) 32#usize validation with
  | (.Err error, after) => (.Err (.Admission error), after, work)
  | (.Ok _, after) =>
      match Collection.model (Source.selected source (inputs head captures)) capacity work with
      | (.Err error, rest) => (.Err (.Collection error), after, rest)
      | (.Ok result, rest) => (.Ok result, after, rest)

theorem run_exact (source : dependent_dispatcher.Source) (head : Bool) (captures : Slice Bool)
    (capacity validation work : Usize) :
    dependent_dispatcher.run source head captures capacity validation work =
      ok (runModel source head captures capacity validation work) := by
  rw [dependent_dispatcher.run, new_exact]
  rcases h : validateModel source (Slice.len captures) 32#usize validation with ⟨r, after⟩
  cases r with
  | Err e => simp [newModel, h, andThen, runModel]
  | Ok u =>
      have scopeProof := validate_scoped source (Slice.len captures) 32#usize validation after h
      rcases hc : Collection.model (Source.selected source (inputs head captures)) capacity work with ⟨r, rest⟩
      cases r <;> simp [newModel, h, andThen, Program.run,
        execute_model source head captures scopeProof, runModel, hc]

theorem admission_preserves_work {source : dependent_dispatcher.Source} {head : Bool}
    {captures : Slice Bool} {capacity validation work after : Usize} {error : AdmissionError}
    (refused : validateModel source (Slice.len captures) 32#usize validation = (.Err error, after)) :
    dependent_dispatcher.run source head captures capacity validation work =
      ok (.Err (.Admission error), after, work) := by
  rw [run_exact]
  simp [runModel, refused]

theorem admitted_execution {source : dependent_dispatcher.Source} {captures : Slice Bool}
    {validation after : Usize} {program : dependent_dispatcher.Program}
    (accepted : dependent_dispatcher.Program.new source captures validation = ok (.Ok program, after))
    (head : Bool) (capacity work : Usize) :
    dependent_dispatcher.Program.run program head capacity work =
      ok (Collection.model (Source.selected source (inputs head captures)) capacity work) := by
  obtain ⟨validated, rfl⟩ := (new_success_iff _ _ _ _ _).mp accepted
  exact execute_model source head captures
    (validate_scoped source (Slice.len captures) 32#usize validation after validated) capacity work

/-- Rewriting preserves execution after admission; source validation has its own cost. -/
theorem rewrite_execution {left right : dependent_dispatcher.Program}
    (leftChecked : Checked left) (rightChecked : Checked right)
    (sameCaptures : left.captures = right.captures)
    (steps : Collection.Rewrite.Steps (Source.indexed left.source leftChecked)
      (Source.indexed right.source (sameCaptures ▸ rightChecked)))
    (head : Bool) (capacity work : Usize) :
    dependent_dispatcher.Program.run left head capacity work =
      dependent_dispatcher.Program.run right head capacity work := by
  rcases left with ⟨left, captures⟩
  rcases right with ⟨right, other⟩
  cases sameCaptures
  simp only [Program.run, execute_forget]
  exact Collection.Rewrite.execute_rewrite (Source.represents left leftChecked)
    (Source.represents right rightChecked) steps (captureEnv captures) captures
    (captures_agree captures) head capacity work

theorem run_success_iff (source : dependent_dispatcher.Source) (head : Bool) (captures : Slice Bool)
    (capacity validation work after rest : Usize) (result : dependent_payload.collection.Collection) :
    dependent_dispatcher.run source head captures capacity validation work = ok (.Ok result, after, rest) ↔
      validateModel source (Slice.len captures) 32#usize validation = (.Ok (), after) ∧
      Collection.model (Source.selected source (inputs head captures)) capacity work = (.Ok result, rest) := by
  rw [run_exact]
  rcases h : validateModel source (Slice.len captures) 32#usize validation with ⟨r, middle⟩
  rcases hc : Collection.model (Source.selected source (inputs head captures)) capacity work with ⟨v, tail⟩
  cases r <;> cases v <;> simp [runModel, h, hc, and_comm, and_left_comm]

theorem returned_checked {source : dependent_dispatcher.Source} {head : Bool} {captures : Slice Bool}
    {capacity validation work after rest : Usize} {result : dependent_payload.collection.Collection}
    (returned : dependent_dispatcher.run source head captures capacity validation work =
      ok (.Ok result, after, rest)) :
    Collection.Checked (Source.selected source (inputs head captures)) result := by
  have resultModel := ((run_success_iff _ _ _ _ _ _ _ _ _).mp returned).2
  apply Collection.formed (capacity := capacity) (remaining := work) (after := rest)
  rw [Collection.collect_exact, resultModel]

theorem returned_rows {source : dependent_dispatcher.Source} {head : Bool} {captures : Slice Bool}
    {capacity validation work after rest : Usize} {result : dependent_payload.collection.Collection}
    (returned : dependent_dispatcher.run source head captures capacity validation work =
      ok (.Ok result, after, rest)) :
    Collection.decoded result = MinervaExtract.ResultModel.FiniteCollection.Examples.substitutedRows
      (Collection.inputValue (Source.selected source (inputs head captures))) :=
  Collection.checked_rows (returned_checked returned)

end DependentPayload.Dispatcher

/-- info: 'DependentPayload.Dispatcher.Source.forget' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Source.forget

/-- info: 'DependentPayload.Dispatcher.Source.indexed' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Source.indexed

/-- info: 'DependentPayload.Dispatcher.Source.represents' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Source.represents

/-- info: 'DependentPayload.Dispatcher.Source.selected' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Source.selected

/-- info: 'DependentPayload.Dispatcher.Source.selected_indexed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Source.selected_indexed

/-- info: 'DependentPayload.Dispatcher.captureEnv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.captureEnv

/-- info: 'DependentPayload.Dispatcher.captures_agree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.captures_agree

/-- info: 'DependentPayload.Dispatcher.inputs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.inputs

/-- info: 'DependentPayload.Dispatcher.inputs_env' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.inputs_env

/-- info: 'DependentPayload.Dispatcher.execute_forget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.execute_forget

/-- info: 'DependentPayload.Dispatcher.execute_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.execute_model

/-- info: 'DependentPayload.Dispatcher.runModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.runModel

/-- info: 'DependentPayload.Dispatcher.run_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.run_exact

/-- info: 'DependentPayload.Dispatcher.admission_preserves_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.admission_preserves_work

/-- info: 'DependentPayload.Dispatcher.admitted_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.admitted_execution

/-- info: 'DependentPayload.Dispatcher.rewrite_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.rewrite_execution

/-- info: 'DependentPayload.Dispatcher.run_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.run_success_iff

/-- info: 'DependentPayload.Dispatcher.returned_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.returned_checked

/-- info: 'DependentPayload.Dispatcher.returned_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.returned_rows
