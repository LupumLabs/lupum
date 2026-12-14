import Desc.Vave.Execution

open Aeneas Aeneas.Std Result affectio vav_core

namespace Desc.Vave

open Source

/-- Retained tokens are interpreted against the returned store, including interrupted execution. -/
def Authority (before after : desc.Store) (origin : Claim) (frame : List Claim) : vave.Execution → Prop
  | .NotStarted _ attempted => attempted = origin.handle ∧ after = before ∧ Owns after (origin :: frame)
  | .Interrupted _ endpoint | .Returned endpoint | .Refused _ endpoint =>
      Owns after (claim endpoint :: frame) ∧ resourceId endpoint.owner = resourceId origin.handle
  | .Faulted _ _ => Owns after frame

theorem ExecutionDerivation.authority {source : owned.Source} {checked : Checked source}
    {values : Inputs checked.program} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {execution : vave.Execution}
    (derivation : ExecutionDerivation checked values before origin frame execution after)
    (owns : Owns before (origin :: frame)) : Authority before after origin frame execution := by
  cases derivation with
  | notStarted => exact ⟨rfl, rfl, owns⟩
  | refused endpoint _ _ post => exact post.returned_owns (returned endpoint .Refusal)
  | faulted _ _ _ post => exact post.frame
  | continued intermediate middle result after _ firstPost _ secondPost =>
    have firstOwns := firstPost.returned_owns (returned intermediate .Ok)
    cases result with
    | Err reason =>
      have same : after = middle := secondPost
      subst after
      exact firstOwns
    | Ok invocation =>
      cases invocation with
      | Returned endpoint =>
        have secondOwns := secondPost.returned_owns (returned endpoint .Ok)
        exact ⟨secondOwns.1, secondOwns.2.trans firstOwns.2⟩
      | Refused endpoint =>
        have secondOwns := secondPost.returned_owns (returned endpoint .Refusal)
        exact ⟨secondOwns.1, secondOwns.2.trans firstOwns.2⟩
      | Faulted observation => exact secondPost.frame

theorem ExecutionDerivation.interrupted {source : owned.Source} {checked : Checked source}
    {values : Inputs checked.program} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {reason : desc.Refusal} {endpoint : vave.Endpoint}
    (derivation : ExecutionDerivation checked values before origin frame (.Interrupted reason endpoint) after) :
    desc.Store.run before (first checked values).program origin.handle (Slice.new Bool) =
      ok (.Ok (endpointOutcome endpoint .Ok, some endpoint.owner), after) ∧
    RunPost (first checked values).program (Slice.new Bool) origin frame before after
      (endpointOutcome endpoint .Ok) (some endpoint.owner) := by
  generalize same : vave.Execution.Interrupted reason endpoint = execution at derivation
  cases derivation with
  | notStarted => cases same
  | refused => cases same
  | faulted => cases same
  | continued intermediate middle result after firstCall firstPost secondCall secondPost =>
    cases result with
    | Err reason =>
      cases same
      have unchanged : after = middle := secondPost
      subst after
      exact ⟨firstCall, firstPost⟩
    | Ok invocation => cases invocation <;> cases same

theorem run_derivation {source : owned.Source} {checked : Checked source}
    {values : Inputs checked.program} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked values before origin frame) {execution : vave.Execution}
    (call : vave.Prepared.run (prepare checked values) before origin.handle = ok (execution, after)) :
    ExecutionDerivation checked values before origin frame execution after := by
  obtain ⟨actual, final, actualCall, derivation⟩ := run_spec ready
  rw [call] at actualCall
  cases actualCall
  exact derivation

theorem run_authority {source : owned.Source} {checked : Checked source}
    {values : Inputs checked.program} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked values before origin frame) {execution : vave.Execution}
    (call : vave.Prepared.run (prepare checked values) before origin.handle = ok (execution, after)) :
    Authority before after origin frame execution :=
  (run_derivation ready call).authority ready.owns

/-- A second startup rejection leaves the successful producer's exact observation and writes. -/
theorem run_interrupted {source : owned.Source} {checked : Checked source}
    {values : Inputs checked.program} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked values before origin frame) {reason : desc.Refusal} {endpoint : vave.Endpoint}
    (call : vave.Prepared.run (prepare checked values) before origin.handle =
      ok (.Interrupted reason endpoint, after)) :
    Owns after (claim endpoint :: frame) ∧ resourceId endpoint.owner = resourceId origin.handle ∧
    after.trace.val = before.trace.val ++ endpoint.observation.trace.val ∧
    RunState (first checked values).program (Slice.new Bool) origin.state
      (endpointOutcome endpoint .Ok) endpoint.state := by
  have derivation := run_derivation ready call
  have post := derivation.interrupted.2
  exact ⟨(derivation.authority ready.owns).1, (derivation.authority ready.owns).2,
    post.trace, post.returned_state (returned endpoint .Ok)⟩

end Desc.Vave

/-- info: 'Desc.Vave.Authority' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Authority

/-- info: 'Desc.Vave.ExecutionDerivation.authority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ExecutionDerivation.authority

/-- info: 'Desc.Vave.ExecutionDerivation.interrupted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ExecutionDerivation.interrupted

/-- info: 'Desc.Vave.run_derivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.run_derivation

/-- info: 'Desc.Vave.run_authority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.run_authority

/-- info: 'Desc.Vave.run_interrupted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.run_interrupted
