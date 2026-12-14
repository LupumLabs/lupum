import DependentPayload.Sequential.Admission
import DependentPayload.RetainedSourceNative
import DependentPayload.Dispatcher.Execution

/-! Constructor-derived representation eliminates stage faults and preserves complete outcomes. -/

namespace DependentPayload.Sequential

open Aeneas Aeneas.Std Result dependent_sequential
open MinervaExtract.ResultModel.State Vav.Indexed

def eraseHistory : {i : RetainedSource.Stage} → RetainedSource.History i → History
  | .start, _ => .Start
  | .collected, h => .Collected h.val
  | .selected, h => .Selected (RetainedSource.eraseSelected h)
  | .advanced, h => .Advanced (RetainedSource.eraseAdvanced h)

private theorem chain_map {A B C D E F S : Type} (r : Computation A E S)
    (f : A → B) (g : C → D) (error : E → F)
    (k : A → S → Computation C E S) (native : B → S → Computation D F S)
    (agree : ∀ a s, native (f a) s = Chronological.map g error (k a s)) :
    chain (Chronological.map f error r) native = Chronological.map g error (chain r k) := by
  cases r with
  | fail | div => rfl
  | ok pair => rcases pair with ⟨r, s⟩; cases r <;> simp [Chronological.map, chain_return, chain_refusal, agree]

theorem execute_sequence (p q : Source) (h : History) (head : Bool) (captures : Slice Bool) (remaining : Usize) :
    execute (.Sequence p q) h head captures remaining =
      chain (execute p h head captures remaining) (fun h s => execute q h head captures s) := by
  rw [execute]
  cases execute p h head captures remaining with
  | fail | div => rfl
  | ok pair => rcases pair with ⟨r, s⟩; cases r <;> simp [chain_return, chain_refusal, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem execute_collect (input : dispatcher.collection.Input) (capacity remaining : Usize)
    (head : Bool) (captures : Slice Bool) :
    execute (.Collect input capacity) .Start head captures remaining =
      Chronological.map (fun h : RetainedSource.Collected => History.Collected h.val) ExecutionError.Effect
        (RetainedSource.collect input capacity remaining) := by
  rw [execute, continuation.collect, RetainedSource.collect_native]
  cases RetainedSource.collect input capacity remaining with
  | fail | div => rfl
  | ok pair => rcases pair with ⟨r, s⟩; cases r <;> rfl

theorem execute_select (h : RetainedSource.Collected) (index remaining : Usize)
    (head : Bool) (captures : Slice Bool) :
    execute (.Select index) (.Collected h.val) head captures remaining =
      Chronological.map (fun h => History.Selected (RetainedSource.eraseSelected h)) ExecutionError.Effect
        (RetainedSource.select index h remaining) := by
  have dispatch : execute (.Select index) (.Collected h.val) head captures remaining =
      Chronological.map History.Selected ExecutionError.Effect
        (do let r ← dependent_payload.continuation.select h.val index; ok (r, remaining)) := by
    rw [execute, continuation.select]
    cases dependent_payload.continuation.select h.val index with
    | fail | div => rfl
    | ok r => cases r <;> rfl
  rw [dispatch, RetainedSource.select_native]
  cases RetainedSource.select index h remaining with
  | fail | div => rfl
  | ok pair => rcases pair with ⟨r, s⟩; cases r <;> rfl

theorem execute_advance (h : RetainedSource.Selected) (remaining : Usize)
    (head : Bool) (captures : Slice Bool) :
    execute .Advance (.Selected (RetainedSource.eraseSelected h)) head captures remaining =
      Chronological.map (fun h => History.Advanced (RetainedSource.eraseAdvanced h)) ExecutionError.Effect
        (RetainedSource.advance h remaining) := by
  rw [execute, continuation.Selection.finish, RetainedSource.finish_native]
  cases RetainedSource.advance h remaining with
  | fail | div => rfl
  | ok pair => rcases pair with ⟨r, s⟩; cases r <;> rfl

theorem execute_represents {arity : Nat} {i j : RetainedSource.Stage} {source : Source}
    {p : RetainedSource.Command (arity + 1) i j} (rep : Represents source p)
    (env : Env arity) (captures : Slice Bool) (agree : Vav.Evaluation.Captures env captures)
    (head : Bool) (h : RetainedSource.History i) (remaining : Usize) :
    execute source (eraseHistory h) head captures remaining =
      Chronological.map (@eraseHistory j) ExecutionError.Effect
        (RetainedSource.execute (arity := arity + 1) (head, env) p h remaining) := by
  induction rep generalizing remaining with
  | identity => rw [execute]; rfl
  | collect input capacity => exact execute_collect input capacity remaining head captures
  | select index => exact execute_select h index remaining head captures
  | advance => exact execute_advance h remaining head captures
  | sequence hp hq ihp ihq =>
      rw [execute_sequence, ihp h remaining]
      exact chain_map _ _ _ _ _ _ ihq
  | branch encoded hp hq ihp ihq =>
      rw [execute]
      simp only [dispatcher.core.evaluate, Vav.Evaluation.evaluate encoded env captures agree head]
      simp only [bind_tc_ok, RetainedSource.execute, MinervaExtract.ResultModel.State.Source.execute]
      split <;> first | exact ihp h remaining | exact ihq h remaining

theorem program_executes {source : Source} (captures : Slice Bool)
    {p : RetainedSource.Command (captures.val.length + 1) .start .advanced}
    (rep : Represents source p) (head : Bool) (remaining : Usize) :
    Program.run ⟨source, captures⟩ head remaining =
      Chronological.map RetainedSource.eraseAdvanced ExecutionError.Effect
        (RetainedSource.execute (arity := captures.val.length + 1) (head, Dispatcher.captureEnv captures) p () remaining) := by
  have executed := execute_represents rep (Dispatcher.captureEnv captures) captures
    (Dispatcher.captures_agree captures) head () remaining
  rw [Program.run]
  change execute source .Start head captures remaining = _ at executed
  rw [executed]
  cases RetainedSource.execute (arity := captures.val.length + 1) (head, Dispatcher.captureEnv captures) p () remaining with
  | fail | div => rfl
  | ok pair => rcases pair with ⟨r, s⟩; cases r <;> rfl

def recordValidation (validation : Usize) :
    Computation dependent_payload.continuation.Completion ExecutionError Usize →
    Result (core.result.Result dependent_payload.continuation.Completion dependent_sequential.Error × Usize × Usize)
  | .ok (.Ok c, remaining) => ok (.Ok c, validation, remaining)
  | .ok (.Err e, remaining) => ok (.Err (.Execution e), validation, remaining)
  | .fail e => fail e
  | .div => div

theorem run_after_admission {source : Source} {captures : Slice Bool} {validation after : Usize}
    {program : Program} (accepted : Program.new source captures validation = ok (.Ok program, after))
    (head : Bool) (remaining : Usize) :
    run source head captures validation remaining = recordValidation after (Program.run program head remaining) := by
  rw [run, accepted]
  simp only [bind_tc_ok]
  change (do
    let (r, s) ← Program.run program head remaining
    match r with
    | .Ok c => ok (.Ok c, after, s)
    | .Err e => ok (.Err (.Execution e), after, s)) =
    recordValidation after (Program.run program head remaining)
  cases Program.run program head remaining with
  | fail | div => rfl
  | ok pair => rcases pair with ⟨r, s⟩; cases r <;> rfl

theorem admission_preserves_work {source : Source} {captures : Slice Bool} {validation after : Usize}
    {e : AdmissionError} (refused : Program.new source captures validation = ok (.Err e, after))
    (head : Bool) (remaining : Usize) :
    run source head captures validation remaining = ok (.Err (.Admission e), after, remaining) := by
  rw [run, refused]; rfl

/-- Successful construction supplies the source term and the whole generated execution equation. -/
theorem constructed_execution {source : Source} {captures : Slice Bool} {validation after : Usize}
    {program : Program} (accepted : Program.new source captures validation = ok (.Ok program, after))
    (head : Bool) (remaining : Usize) :
    ∃ p : RetainedSource.Command (program.captures.val.length + 1) .start .advanced,
      Represents program.source p ∧
      run source head captures validation remaining = recordValidation after
        (Chronological.map RetainedSource.eraseAdvanced ExecutionError.Effect
          (RetainedSource.execute (arity := program.captures.val.length + 1) (head, Dispatcher.captureEnv program.captures) p () remaining)) := by
  obtain ⟨p, rep⟩ := formed accepted
  refine ⟨p, rep, ?_⟩
  rw [run_after_admission accepted]
  exact congrArg (recordValidation after) (program_executes program.captures rep head remaining)

theorem admitted_no_stage_fault (program : Program) (checked : Checked program)
    (head : Bool) (remaining after : Usize) (expected actual : Stage) :
    Program.run program head remaining ≠ ok (.Err (.Stage expected actual), after) := by
  obtain ⟨p, rep⟩ := checked
  rw [program_executes program.captures rep]
  cases RetainedSource.execute (arity := program.captures.val.length + 1) (head, Dispatcher.captureEnv program.captures) p () remaining with
  | fail | div => simp [Chronological.map]
  | ok pair => rcases pair with ⟨r, s⟩; cases r <;> simp [Chronological.map]

theorem rewrite_execution (captures : Slice Bool) {left right : Source}
    {p q : RetainedSource.Command (captures.val.length + 1) .start .advanced}
    (leftRep : Represents left p) (rightRep : Represents right q) (steps : Vav.Sequential.Steps p q)
    (head : Bool) (remaining : Usize) :
    Program.run ⟨left, captures⟩ head remaining = Program.run ⟨right, captures⟩ head remaining := by
  rw [program_executes captures leftRep, program_executes captures rightRep]
  exact congrArg (Chronological.map RetainedSource.eraseAdvanced ExecutionError.Effect)
    (MinervaExtract.ResultModel.State.Source.steps_execute @RetainedSource.atom (arity := captures.val.length + 1)
      (head, Dispatcher.captureEnv captures) steps () remaining)

end DependentPayload.Sequential

/-- info: 'DependentPayload.Sequential.eraseHistory' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.eraseHistory

/-- info: 'DependentPayload.Sequential.execute_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.execute_sequence

/-- info: 'DependentPayload.Sequential.execute_collect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.execute_collect

/-- info: 'DependentPayload.Sequential.execute_select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.execute_select

/-- info: 'DependentPayload.Sequential.execute_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.execute_advance

/-- info: 'DependentPayload.Sequential.execute_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.execute_represents

/-- info: 'DependentPayload.Sequential.program_executes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.program_executes

/-- info: 'DependentPayload.Sequential.recordValidation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.recordValidation

/-- info: 'DependentPayload.Sequential.run_after_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.run_after_admission

/-- info: 'DependentPayload.Sequential.admission_preserves_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.admission_preserves_work

/-- info: 'DependentPayload.Sequential.constructed_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.constructed_execution

/-- info: 'DependentPayload.Sequential.admitted_no_stage_fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.admitted_no_stage_fault

/-- info: 'DependentPayload.Sequential.rewrite_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.rewrite_execution
