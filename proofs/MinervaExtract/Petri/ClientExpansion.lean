import Petri.CallExpansion
import Petri.ClientCallMeaning

/-! Recursive helper frames retain the finite client's exact primitive returns. -/

namespace Petri.Client

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open Fusion CallFrame

variable {prepared : vave.petri.Prepared} {code : Vav.Indexed.Term 1}
  {valid : Admitted prepared code} {source target : ValidState} {commit nextCommit : Bool}
  {state : vave.petri.State}

theorem Run.expansion (run : Run prepared code valid source commit nextCommit target state) :
    Nonempty (ExpandedCalls (inputValues prepared source.owner commit nextCommit) []
      (profile state).calls run.meaning.results) := run.meaning.calls.expand

/-- The leading zero identifies the wrapper's single body invocation. -/
def primitiveSites : vave.petri.State → List (List Nat)
  | .NotSelected => []
  | .Stopped _ _ | .SelectionRefused _ _ _ => [[0, 2]]
  | .Continued _ _ _ _ => [[0, 2], [0, 7]]

theorem Run.expanded_entries (run : Run prepared code valid source commit nextCommit target state)
    (expanded : ExpandedCalls (inputValues prepared source.owner commit nextCommit) []
      (profile state).calls run.meaning.results) :
    expanded.entries [0] 0 = (primitiveSites state).zip run.callFrames.returns := by
  rw [ExpandedCalls.entries_exact]
  cases run <;> rfl

theorem Run.expanded_returns (run : Run prepared code valid source commit nextCommit target state)
    (expanded : ExpandedCalls (inputValues prepared source.owner commit nextCommit) []
      (profile state).calls run.meaning.results) :
    (expanded.entries [0] 0).map Prod.snd = run.callFrames.returns := by
  rw [run.expanded_entries]
  cases run <;> rfl

theorem Run.expanded_sites (run : Run prepared code valid source commit nextCommit target state)
    (expanded : ExpandedCalls (inputValues prepared source.owner commit nextCommit) []
      (profile state).calls run.meaning.results) :
    (expanded.entries [0] 0).map Prod.fst = primitiveSites state := by
  rw [run.expanded_entries]
  cases run <;> rfl

theorem Run.expanded_sites_unique (run : Run prepared code valid source commit nextCommit target state)
    (expanded : ExpandedCalls (inputValues prepared source.owner commit nextCommit) []
      (profile state).calls run.meaning.results) :
    ((expanded.entries [0] 0).map Prod.fst).Nodup := by
  rw [run.expanded_sites]
  cases state <;> simp [primitiveSites]

theorem Run.expanded_bound (run : Run prepared code valid source commit nextCommit target state)
    (expanded : ExpandedCalls (inputValues prepared source.owner commit nextCommit) []
      (profile state).calls run.meaning.results) :
    (expanded.entries [0] 0).length ≤ 2 := by
  rw [run.expanded_entries]
  cases run <;> simp [primitiveSites, Run.callFrames, CallFrames.returns]

theorem run_expanded (prepared : vave.petri.Prepared) (code : Vav.Indexed.Term 1)
    (valid : Admitted prepared code) (source : ValidState) (commit nextCommit : Bool)
    (owner : fusion.Execution) (report : vave.petri.Report)
    (returned : vave.petri.Prepared.run prepared source.owner commit nextCommit = ok (owner, report)) :
    ∃ target state, ∃ run : Run prepared code valid source commit nextCommit target state,
      ∃ expanded : ExpandedCalls (inputValues prepared source.owner commit nextCommit) []
        (profile state).calls run.meaning.results,
      owner = target.owner ∧ report = ⟨prepared, commit, nextCommit, state⟩ ∧
      Executes Reflected.wrapper initial wrapperPaths[0] ∧
      Nonempty (Meaning (inputValues prepared source.owner commit nextCommit) wrapperPaths[0]
        (.pair (.owner owner) (.report report))) ∧
      Executes Reflected.body initial (profile state) ∧
      expanded.entries [0] 0 = (primitiveSites state).zip run.callFrames.returns := by
  obtain ⟨target, state, ⟨run⟩, rfl, rfl⟩ := run_result prepared code valid source commit nextCommit owner report returned
  obtain ⟨expanded⟩ := run.expansion
  exact ⟨target, state, run, expanded, rfl, rfl,
    (wrapper_executes_iff _).mpr (by simp [wrapperPaths]), ⟨run.wrapper_meaning⟩,
    run.profile_executes, run.expanded_entries expanded⟩

end Petri.Client

/-- info: 'Petri.Client.Run.expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.expansion

/-- info: 'Petri.Client.Run.expanded_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.expanded_entries

/-- info: 'Petri.Client.Run.expanded_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.expanded_returns

/-- info: 'Petri.Client.Run.expanded_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.expanded_sites

/-- info: 'Petri.Client.Run.expanded_sites_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.expanded_sites_unique

/-- info: 'Petri.Client.Run.expanded_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.Run.expanded_bound

/-- info: 'Petri.Client.run_expanded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.run_expanded
