import Petri.CallFrameMeaning
import Petri.ClientCalls

/-! Actual generated call returns interpret every path of the finite client. -/

namespace Petri.Client

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open Fusion CallFrame

/-- The returned constructor identifies a path within this one invocation. -/
def profile : vave.petri.State → Observation
  | .NotSelected => bodyPaths[0]
  | .Stopped _ _ => bodyPaths[1]
  | .SelectionRefused _ _ _ => bodyPaths[2]
  | .Continued _ _ _ _ => bodyPaths[3]

variable {prepared : vave.petri.Prepared} {code : Vav.Indexed.Term 1}
  {valid : Admitted prepared code} {source target : ValidState} {commit nextCommit : Bool}
  {state : vave.petri.State}

def Run.callValues (run : Run prepared code valid source commit nextCommit target state) : List Datum :=
  match run with
  | .notSelected _ => [.absent]
  | .stopped selection _ first _ =>
    [.present (.selection selection), .request (choose prepared.first selection.value),
      .pair (.owner first.target.owner) (.record first.record), .absent]
  | .selectionRefused selection _ first retired _ _ =>
    [.present (.selection selection), .request (choose prepared.first selection.value),
      .pair (.owner first.target.owner) (.record first.record), .present (.content retired),
      .index (continuationIndex retired), .absent]
  | .continued selection _ first retired _ next _ tail =>
    [.present (.selection selection), .request (choose prepared.first selection.value),
      .pair (.owner first.target.owner) (.record first.record), .present (.content retired),
      .index (continuationIndex retired), .present (.selection next),
      .request (choose prepared.«then» next.value), .pair (.owner tail.target.owner) (.record tail.record)]

theorem Run.profile_executes (run : Run prepared code valid source commit nextCommit target state) :
    Executes Reflected.body initial (profile state) := by
  apply (body_executes_iff _).mpr
  cases run <;> simp [profile, bodyPaths]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem Run.calls_meaning (run : Run prepared code valid source commit nextCommit target state) :
    Calls (inputValues prepared source.owner commit nextCommit) [] (profile state).calls run.callValues := by
  cases run with
  | notSelected selected =>
    simp [profile, bodyPaths, bodyCalls, member, selectionValue, payload, coordinate,
      CallFrame.client, CallFrame.execute, CallFrame.retired, Run.callValues, Calls, callMeaning, decode, decodeValues,
      inputValues, projectDatum, invoke, CallFrame.optional, selected]
    rfl
  | stopped selection selected first stopped =>
    have actual := first.returned
    change fusion.Execution.execute source.owner (choose prepared.first selection.value) commit =
      ok (first.target.owner, first.record) at actual
    cases outcome : first.outcome with
    | Committed retired => exact False.elim (stopped retired outcome)
    | Refused error | Cancelled =>
      simp [profile, bodyPaths, bodyCalls, member, selectionValue, payload, coordinate,
      CallFrame.client, CallFrame.execute, CallFrame.retired, Run.callValues, Calls, callMeaning, decode, decodeValues,
        inputValues, projectDatum, invoke, CallFrame.optional, selected, choose_eq, actual,
        fusion.Record.retired, Returned.record, outcome]
      all_goals repeat' constructor
  | selectionRefused selection selected first retired committed outside =>
    have actual := first.returned
    change fusion.Execution.execute source.owner (choose prepared.first selection.value) commit =
      ok (first.target.owner, first.record) at actual
    simp [profile, bodyPaths, bodyCalls, member, selectionValue, payload, coordinate,
      CallFrame.client, CallFrame.execute, CallFrame.retired, Run.callValues, Calls, callMeaning, decode, decodeValues,
      inputValues, projectDatum, invoke, CallFrame.optional, selected, choose_eq, actual,
      fusion.Record.retired, Returned.record, committed, continuation_index_eq, outside]
    all_goals repeat' constructor
  | continued selection selected first retired committed next selectedNext tail =>
    have actual := first.returned
    change fusion.Execution.execute source.owner (choose prepared.first selection.value) commit =
      ok (first.target.owner, first.record) at actual
    have actualTail := tail.returned
    change fusion.Execution.execute first.target.owner (choose prepared.«then» next.value) nextCommit =
      ok (tail.target.owner, tail.record) at actualTail
    simp [profile, bodyPaths, bodyCalls, member, selectionValue, payload, coordinate,
      CallFrame.client, CallFrame.execute, CallFrame.retired, Run.callValues, Calls, callMeaning, decode, decodeValues,
      inputValues, projectDatum, invoke, CallFrame.optional, selected, choose_eq, actual,
      fusion.Record.retired, Returned.record, committed, continuation_index_eq, selectedNext, actualTail]
    all_goals repeat' constructor

theorem Run.gates_meaning (run : Run prepared code valid source commit nextCommit target state) :
    ∀ gate ∈ (profile state).gates,
      gateMeaning (inputValues prepared source.owner commit nextCommit) run.callValues gate := by
  cases run <;>
    simp [profile, bodyPaths, Run.callValues, gateMeaning, decode, branchValue]

set_option maxRecDepth 4096 in
theorem Run.result_meaning (run : Run prepared code valid source commit nextCommit target state) :
    decode (inputValues prepared source.owner commit nextCommit) run.callValues (profile state).returned =
      some (.pair (.owner target.owner) (.state state)) := by
  cases run <;>
    simp [profile, bodyPaths, Run.callValues, CallFrame.returned, coordinate, payload,
      CallFrame.client, decode, decodeValues, inputValues, projectDatum, constructDatum]

def Run.meaning (run : Run prepared code valid source commit nextCommit target state) :
    Meaning (inputValues prepared source.owner commit nextCommit) (profile state)
      (.pair (.owner target.owner) (.state state)) :=
  ⟨run.callValues, run.calls_meaning, run.gates_meaning, run.result_meaning⟩

def Run.wrapper_meaning (run : Run prepared code valid source commit nextCommit target state) :
    Meaning (inputValues prepared source.owner commit nextCommit) wrapperPaths[0]
      (.pair (.owner target.owner) (.report ⟨prepared, commit, nextCommit, state⟩)) := by
  refine ⟨[.pair (.owner target.owner) (.state state)], ?_, ?_, ?_⟩
  · simp [wrapperPaths, CallFrame.client, Calls, callMeaning, decode, decodeValues,
      inputValues, invoke, run.state_returned]
    rfl
  · simp [wrapperPaths]
  · simp [wrapperPaths, CallFrame.client, coordinate, decode, decodeValues,
      inputValues, projectDatum, constructDatum]

/-- Complete primitive returns, ordered by their reflected instructions. -/
def primitiveReturns (observation : Observation) (values : List Datum) : List (fusion.Execution × fusion.Record) :=
  (observation.calls.zip values).filterMap fun (call, value) =>
    if call.name == CallFrame.execute then
      match value with
      | .pair (.owner owner) (.record record) => some (owner, record)
      | _ => none
    else none

def CallFrames.returns {source target : ValidState} {sites : List vave.Stage} :
    CallFrames source sites target → List (fusion.Execution × fusion.Record)
  | .nil _ => []
  | .cons _ step tail => (step.target.owner, step.record) :: tail.returns

theorem Run.primitive_returns (run : Run prepared code valid source commit nextCommit target state) :
    primitiveReturns (profile state) run.meaning.results = run.callFrames.returns := by
  cases run <;> rfl

theorem Run.meaning_unique (run : Run prepared code valid source commit nextCommit target state)
    (returned : Datum)
    (meaning : Meaning (inputValues prepared source.owner commit nextCommit) (profile state) returned) :
    returned = .pair (.owner target.owner) (.state state) := meaning.unique run.meaning

/-- Actual call results select exactly one of the reflected body paths. -/
theorem Run.body_meaning_exact (run : Run prepared code valid source commit nextCommit target state)
    (observation : Observation) (returned : Datum)
    (execution : Executes Reflected.body initial observation)
    (meaning : Meaning (inputValues prepared source.owner commit nextCommit) observation returned) :
    observation = profile state ∧ returned = .pair (.owner target.owner) (.state state) := by
  have member := (body_executes_iff observation).mp execution
  simp only [bodyPaths, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> cases state
  · exact ⟨rfl, meaning.unique run.meaning⟩
  · have impossible := meaning.branch_agrees run.meaning 0 false true rfl
      (by simp) (by simp [profile, bodyPaths])
    cases impossible
  · have impossible := meaning.branch_agrees run.meaning 0 false true rfl
      (by simp) (by simp [profile, bodyPaths])
    cases impossible
  · have impossible := meaning.branch_agrees run.meaning 0 false true rfl
      (by simp) (by simp [profile, bodyPaths])
    cases impossible
  · have impossible := meaning.branch_agrees run.meaning 0 true false rfl
      (by simp) (by simp [profile, bodyPaths])
    cases impossible
  · exact ⟨rfl, meaning.unique run.meaning⟩
  · have impossible := meaning.branch_agrees run.meaning 3 false true rfl
      (by simp) (by simp [profile, bodyPaths])
    cases impossible
  · have impossible := meaning.branch_agrees run.meaning 3 false true rfl
      (by simp) (by simp [profile, bodyPaths])
    cases impossible
  · have impossible := meaning.branch_agrees run.meaning 0 true false rfl
      (by simp) (by simp [profile, bodyPaths])
    cases impossible
  · have impossible := meaning.branch_agrees run.meaning 3 true false rfl
      (by simp) (by simp [profile, bodyPaths])
    cases impossible
  · exact ⟨rfl, meaning.unique run.meaning⟩
  · have impossible := meaning.branch_agrees run.meaning 5 false true rfl
      (by simp) (by simp [profile, bodyPaths])
    cases impossible
  · have impossible := meaning.branch_agrees run.meaning 0 true false rfl
      (by simp) (by simp [profile, bodyPaths])
    cases impossible
  · have impossible := meaning.branch_agrees run.meaning 3 true false rfl
      (by simp) (by simp [profile, bodyPaths])
    cases impossible
  · have impossible := meaning.branch_agrees run.meaning 5 true false rfl
      (by simp) (by simp [profile, bodyPaths])
    cases impossible
  · exact ⟨rfl, meaning.unique run.meaning⟩

theorem body_meaning_result (prepared : vave.petri.Prepared) (code : Vav.Indexed.Term 1)
    (valid : Admitted prepared code) (source : ValidState) (commit nextCommit : Bool)
    (observation : Observation) (returned : Datum)
    (execution : Executes Reflected.body initial observation)
    (meaning : Meaning (inputValues prepared source.owner commit nextCommit) observation returned) :
    ∃ target state, ∃ run : Run prepared code valid source commit nextCommit target state,
      observation = profile state ∧ returned = .pair (.owner target.owner) (.state state) ∧
      primitiveReturns observation meaning.results = run.callFrames.returns ∧
      vave.petri.Prepared.run_state prepared source.owner commit nextCommit = ok (target.owner, state) := by
  obtain ⟨target, state, ⟨run⟩⟩ := run_supported prepared code valid source commit nextCommit
  obtain ⟨path, result⟩ := run.body_meaning_exact observation returned execution meaning
  have values : meaning.results = run.meaning.results := by
    apply Calls.deterministic meaning.calls
    rw [path]
    exact run.meaning.calls
  exact ⟨target, state, run, path, result, by rw [values, path, run.primitive_returns], run.state_returned⟩

theorem run_reflected (prepared : vave.petri.Prepared) (code : Vav.Indexed.Term 1)
    (valid : Admitted prepared code) (source : ValidState) (commit nextCommit : Bool)
    (owner : fusion.Execution) (report : vave.petri.Report)
    (returned : vave.petri.Prepared.run prepared source.owner commit nextCommit = ok (owner, report)) :
    ∃ target state, ∃ run : Run prepared code valid source commit nextCommit target state,
      owner = target.owner ∧ report = ⟨prepared, commit, nextCommit, state⟩ ∧
      Executes Reflected.body initial (profile state) ∧
      Nonempty (Meaning (inputValues prepared source.owner commit nextCommit) (profile state)
        (.pair (.owner owner) (.state state))) ∧
      Executes Reflected.wrapper initial wrapperPaths[0] ∧
      Nonempty (Meaning (inputValues prepared source.owner commit nextCommit) wrapperPaths[0]
        (.pair (.owner owner) (.report report))) ∧
      primitiveReturns (profile state) run.meaning.results = run.callFrames.returns := by
  obtain ⟨target, state, ⟨run⟩, rfl, rfl⟩ := run_result prepared code valid source commit nextCommit owner report returned
  exact ⟨target, state, run, rfl, rfl, run.profile_executes, ⟨run.meaning⟩,
    (wrapper_executes_iff _).mpr (by simp [wrapperPaths]), ⟨run.wrapper_meaning⟩, run.primitive_returns⟩

end Petri.Client

/-- info: 'Petri.Client.Run.profile_executes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.profile_executes

/-- info: 'Petri.Client.Run.calls_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.calls_meaning

/-- info: 'Petri.Client.Run.gates_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.gates_meaning

/-- info: 'Petri.Client.Run.result_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.result_meaning

/-- info: 'Petri.Client.Run.primitive_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.primitive_returns

/-- info: 'Petri.Client.Run.meaning_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.meaning_unique

/-- info: 'Petri.Client.Run.body_meaning_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.body_meaning_exact

/-- info: 'Petri.Client.body_meaning_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.body_meaning_result

/-- info: 'Petri.Client.run_reflected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.run_reflected

/-- info: 'Petri.Client.Run.meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.meaning

/-- info: 'Petri.Client.Run.wrapper_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.wrapper_meaning
