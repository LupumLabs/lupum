import Petri.ClientSelection
import Petri.FusionHistory

/-! Complete generated returns for the finite client, without a native invocation-count claim. -/

namespace Petri.Client

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open Fusion

structure Admitted (prepared : vave.petri.Prepared) (code : Vav.Indexed.Term 1) : Prop where
  source : Vav.VectorView.Realizes prepared.source code
  first : ∀ value, RequestValid (choose prepared.first value)
  tail : ∀ value, RequestValid (choose prepared.«then» value)

def selectedRequest (choice : vave.petri.Choice) (valid : ∀ value, RequestValid (choose choice value))
    (selection : vave.petri.Selection) : Fusion.Request := ⟨choose choice selection.value, valid _⟩

inductive Run (prepared : vave.petri.Prepared) (code : Vav.Indexed.Term 1)
    (valid : Admitted prepared code) (source : ValidState) (commit nextCommit : Bool) :
    ValidState → vave.petri.State → Type where
  | notSelected (selected : vave.petri.select prepared.source prepared.first_index = ok none) :
      Run prepared code valid source commit nextCommit source .NotSelected
  | stopped (selection : vave.petri.Selection)
      (selected : vave.petri.select prepared.source prepared.first_index = ok (some selection))
      (first : Returned source (selectedRequest prepared.first valid.first selection) commit)
      (stopped : ∀ retired, first.outcome ≠ .Committed retired) :
      Run prepared code valid source commit nextCommit first.target (.Stopped selection first.record)
  | selectionRefused (selection : vave.petri.Selection)
      (selected : vave.petri.select prepared.source prepared.first_index = ok (some selection))
      (first : Returned source (selectedRequest prepared.first valid.first selection) commit)
      (retired : affine.AffineContent) (committed : first.outcome = .Committed retired)
      (outside : vave.petri.select prepared.source (continuationIndex retired) = ok none) :
      Run prepared code valid source commit nextCommit first.target
        (.SelectionRefused selection first.record (continuationIndex retired))
  | continued (selection : vave.petri.Selection)
      (selected : vave.petri.select prepared.source prepared.first_index = ok (some selection))
      (first : Returned source (selectedRequest prepared.first valid.first selection) commit)
      (retired : affine.AffineContent) (committed : first.outcome = .Committed retired)
      (next : vave.petri.Selection)
      (selectedNext : vave.petri.select prepared.source (continuationIndex retired) = ok (some next))
      (tail : Returned first.target (selectedRequest prepared.«then» valid.tail next) nextCommit) :
      Run prepared code valid source commit nextCommit tail.target
        (.Continued selection first.record next tail.record)

variable {prepared : vave.petri.Prepared} {code : Vav.Indexed.Term 1}
  {valid : Admitted prepared code} {source target : ValidState} {commit nextCommit : Bool}
  {state : vave.petri.State}

theorem Run.state_returned (run : Run prepared code valid source commit nextCommit target state) :
    vave.petri.Prepared.run_state prepared source.owner commit nextCommit =
      ok (target.owner, state) := by
  cases run with
  | notSelected selected => simp [vave.petri.Prepared.run_state, selected]
  | stopped selection selected first stopped =>
    have actual := first.returned
    change fusion.Execution.execute source.owner (choose prepared.first selection.value) commit =
      ok (first.target.owner, first.record) at actual
    cases outcome : first.outcome with
    | Committed retired => exact False.elim (stopped retired outcome)
    | Refused error | Cancelled =>
      simp [vave.petri.Prepared.run_state, selected, choose_eq,
        actual, fusion.Record.retired, Returned.record, outcome]
  | selectionRefused selection selected first retired committed outside =>
    have actual := first.returned
    change fusion.Execution.execute source.owner (choose prepared.first selection.value) commit =
      ok (first.target.owner, first.record) at actual
    simp [vave.petri.Prepared.run_state, selected, choose_eq,
      actual, fusion.Record.retired, Returned.record, committed, continuation_index_eq, outside]
  | continued selection selected first retired committed next selectedNext tail =>
    have actual := first.returned
    change fusion.Execution.execute source.owner (choose prepared.first selection.value) commit =
      ok (first.target.owner, first.record) at actual
    have actualTail := tail.returned
    change fusion.Execution.execute first.target.owner (choose prepared.«then» next.value) nextCommit =
      ok (tail.target.owner, tail.record) at actualTail
    simp [vave.petri.Prepared.run_state, selected, choose_eq,
      actual, fusion.Record.retired, Returned.record, committed, continuation_index_eq,
      selectedNext, actualTail]

theorem Run.returned (run : Run prepared code valid source commit nextCommit target state) :
    vave.petri.Prepared.run prepared source.owner commit nextCommit =
      ok (target.owner, ⟨prepared, commit, nextCommit, state⟩) := by
  simp [vave.petri.Prepared.run, run.state_returned]

theorem run_supported (prepared : vave.petri.Prepared) (code : Vav.Indexed.Term 1)
    (valid : Admitted prepared code) (source : ValidState) (commit nextCommit : Bool) :
    ∃ target state, Nonempty (Run prepared code valid source commit nextCommit target state) := by
  obtain ⟨selection, selected⟩ := select_supported prepared.source code valid.source prepared.first_index
  cases selection with
  | none => exact ⟨_, _, ⟨.notSelected selected⟩⟩
  | some selection =>
    obtain ⟨first⟩ := execute_supported source (selectedRequest prepared.first valid.first selection) commit
    cases outcome : first.outcome with
    | Refused error | Cancelled =>
      exact ⟨_, _, ⟨.stopped selection selected first (by simp [outcome])⟩⟩
    | Committed retired =>
      obtain ⟨next, selectedNext⟩ := select_supported prepared.source code valid.source (continuationIndex retired)
      cases next with
      | none => exact ⟨_, _, ⟨.selectionRefused selection selected first retired outcome selectedNext⟩⟩
      | some next =>
        obtain ⟨tail⟩ := execute_supported first.target (selectedRequest prepared.«then» valid.tail next) nextCommit
        exact ⟨_, _, ⟨.continued selection selected first retired outcome next selectedNext tail⟩⟩

theorem run_result (prepared : vave.petri.Prepared) (code : Vav.Indexed.Term 1)
    (valid : Admitted prepared code) (source : ValidState) (commit nextCommit : Bool)
    (owner : fusion.Execution) (report : vave.petri.Report)
    (returned : vave.petri.Prepared.run prepared source.owner commit nextCommit = ok (owner, report)) :
    ∃ target state, Nonempty (Run prepared code valid source commit nextCommit target state) ∧
      owner = target.owner ∧ report = ⟨prepared, commit, nextCommit, state⟩ := by
  obtain ⟨target, state, ⟨run⟩⟩ := run_supported prepared code valid source commit nextCommit
  have actual := Result.ok.inj (returned.symm.trans run.returned)
  exact ⟨target, state, ⟨run⟩, (Prod.mk.inj actual).1, (Prod.mk.inj actual).2⟩

def records : vave.petri.State → List fusion.Record
  | .NotSelected => []
  | .Stopped _ first | .SelectionRefused _ first _ => [first]
  | .Continued _ first _ tail => [first, tail]

def Run.history (run : Run prepared code valid source commit nextCommit target state) :
    History source target :=
  match run with
  | .notSelected _ => .nil source
  | .stopped _ _ first _ | .selectionRefused _ _ first _ _ _ => .cons first (.nil _)
  | .continued _ _ first _ _ _ _ tail => .cons first (.cons tail (.nil _))

theorem Run.history_records (run : Run prepared code valid source commit nextCommit target state) :
    run.history.records = records state := by
  cases run <;> rfl

theorem Run.record_bound (run : Run prepared code valid source commit nextCommit target state) :
    run.history.records.length ≤ 2 := by
  cases run <;> simp [history, History.records]

theorem Run.budget (run : Run prepared code valid source commit nextCommit target state) :
    target.owner.inner.state.remaining.val +
      ((records state).map fun record => firings record.request record.outcome).sum =
      source.owner.inner.state.remaining.val := by
  rw [← run.history_records]
  exact run.history.budget

end Petri.Client

/-- info: 'Petri.Client.Run.state_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.state_returned

/-- info: 'Petri.Client.Run.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.returned

/-- info: 'Petri.Client.run_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.run_supported

/-- info: 'Petri.Client.run_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.run_result

/-- info: 'Petri.Client.Run.history_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.history_records

/-- info: 'Petri.Client.Run.record_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.record_bound

/-- info: 'Petri.Client.Run.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.budget
