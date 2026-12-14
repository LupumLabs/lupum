import Desc.Vave.Ownership

open Aeneas Aeneas.Std Result affectio vav_core
open MinervaExtract.ResultModel

namespace Desc.Vave

open Source

def success (endpoint : vave.Endpoint) : RunResult.Success :=
  ⟨endpointOutcome endpoint .Ok, claim endpoint, rfl, rfl⟩

def packet (endpoint : vave.Endpoint) : Sigma Cursor :=
  ⟨success endpoint, Source.cursor (success endpoint)⟩

theorem endpoint_cursor (endpoint : vave.Endpoint) :
    ∃ index, vave.Endpoint.cursor endpoint = ok index ∧ index.val = (packet endpoint).2.index.val := by
  exact ⟨alloc.vec.Vec.len endpoint.state.prefix, rfl, by simp [packet, success, claim, Source.cursor]⟩

theorem selected_packet {source : owned.Source} (checked : Checked source)
    (values : Inputs checked.program) (endpoint : vave.Endpoint) :
    vave.Continuation.select (continuation checked values) endpoint =
      ok (SourceDependent.selected checked values (packet endpoint)).program := by
  rw [SourceDependent.selected_eq_next]
  exact select_eq checked values endpoint (endpointOutcome endpoint .Ok)

theorem run_dependent_erases {source : owned.Source} {checked : Checked source}
    {values : Inputs checked.program} {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked values before origin frame) :
    erase (vave.Prepared.run (prepare checked values) before origin.handle) =
      RunResult.restore (State.mapValue Sigma.fst (SourceDependent.execute ready)) :=
  (run_erases ready).trans (SourceDependent.execute_erases ready).symm

/-- The terminal-cursor family has one inhabitant at each exact successful endpoint. -/
theorem cursor_unique (subject : RunResult.Success) (left right : Cursor subject) : left = right := by
  rcases left with ⟨left, leftTerminal⟩
  rcases right with ⟨right, rightTerminal⟩
  have same : left = right := Fin.ext (leftTerminal.trans rightTerminal.symm)
  cases same
  rfl

theorem run_dependent_return {source : owned.Source} {checked : Checked source}
    {values : Inputs checked.program} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked values before origin frame) (endpoint : vave.Endpoint)
    (call : vave.Prepared.run (prepare checked values) before origin.handle = ok (.Returned endpoint, after)) :
    SourceDependent.execute ready = ok (.Ok (packet endpoint), after) := by
  have projected : State.mapValue Sigma.fst (SourceDependent.execute ready) =
      ok (.Ok (success endpoint), after) := by
    rw [← RunResult.normalize_restore (State.mapValue Sigma.fst (SourceDependent.execute ready)),
      ← run_dependent_erases ready, call]
    exact RunResult.normalize_success (success endpoint) after
  cases actual : SourceDependent.execute ready with
  | fail error => simp [actual, State.mapValue, State.chain_fail] at projected
  | div => simp [actual, State.mapValue, State.chain_div] at projected
  | ok pair =>
    rcases pair with ⟨result, final⟩
    cases result with
    | Err reason => simp [actual, State.mapValue, State.chain_refusal] at projected
    | Ok returnedPacket =>
      rcases returnedPacket with ⟨subject, cursor⟩
      simp only [actual, State.mapValue, State.chain_return] at projected
      cases projected
      have same := cursor_unique (success endpoint) cursor (packet endpoint).2
      cases same
      rfl

end Desc.Vave

/-- info: 'Desc.Vave.success' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.success

/-- info: 'Desc.Vave.packet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.packet

/-- info: 'Desc.Vave.endpoint_cursor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.endpoint_cursor

/-- info: 'Desc.Vave.selected_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.selected_packet

/-- info: 'Desc.Vave.run_dependent_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.run_dependent_erases

/-- info: 'Desc.Vave.cursor_unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.cursor_unique

/-- info: 'Desc.Vave.run_dependent_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.run_dependent_return
