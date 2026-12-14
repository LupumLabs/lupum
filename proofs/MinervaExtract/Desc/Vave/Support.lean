import Desc.Vave.Dependent

/-! Actual returned endpoints support the dependent continuation and its retained prefix. -/

open Aeneas Aeneas.Std Result affectio vav_core

namespace Desc.Vave

open Source

/-- Endpoint data and its source derivation remain separate from ownership. -/
structure Supported (request : Request) (initial : desc.State) where
  endpoint : vave.Endpoint
  step : RunState request.program request.env initial (endpointOutcome endpoint .Ok) endpoint.state

abbrev TwoReturns {source : owned.Source} (checked : Checked source)
    (values : Inputs checked.program) (initial : desc.State) :=
  Sigma fun first : Supported (first checked values) initial =>
    Supported (SourceDependent.selected checked values (packet first.endpoint)) first.endpoint.state

/-- The dependent package is relational evidence for both actual invocations. -/
theorem run_supported_return {source : owned.Source} {checked : Checked source}
    {values : Inputs checked.program} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked values before origin frame) (endpoint : vave.Endpoint)
    (call : vave.Prepared.run (prepare checked values) before origin.handle = ok (.Returned endpoint, after)) :
    ∃ result : TwoReturns checked values origin.state, ∃ middle,
      vave.invoke before (first checked values).program origin.handle =
        ok (.Ok (.Returned result.1.endpoint), middle) ∧
      vave.Continuation.select (continuation checked values) result.1.endpoint =
        ok (SourceDependent.selected checked values (packet result.1.endpoint)).program ∧
      vave.invoke middle
        (SourceDependent.selected checked values (packet result.1.endpoint)).program
        result.1.endpoint.owner = ok (.Ok (.Returned result.2.endpoint), after) ∧
      result.2.endpoint = endpoint ∧
      resourceId result.1.endpoint.owner = resourceId origin.handle ∧
      resourceId result.2.endpoint.owner = resourceId origin.handle ∧
      Owns middle (claim result.1.endpoint :: frame) ∧
      Owns after (claim result.2.endpoint :: frame) ∧
      after.trace.val = before.trace.val ++ result.1.endpoint.observation.trace.val ++
        result.2.endpoint.observation.trace.val ∧
      SourceDependent.execute ready = ok (.Ok (packet endpoint), after) := by
  have derivation := run_derivation ready call
  have dependent := run_dependent_return ready endpoint call
  generalize same : vave.Execution.Returned endpoint = execution at derivation
  cases derivation with
  | notStarted => cases same
  | refused => cases same
  | faulted => cases same
  | continued intermediate middle result after firstCall firstPost secondCall secondPost =>
    cases result with
    | Err reason => cases same
    | Ok invocation =>
      cases invocation with
      | Refused _ => cases same
      | Faulted _ => cases same
      | Returned target =>
        cases same
        have secondStep : RunState
            (SourceDependent.selected checked values (packet intermediate)).program
            (SourceDependent.selected checked values (packet intermediate)).env intermediate.state
            (endpointOutcome endpoint .Ok) endpoint.state := by
          rw [SourceDependent.selected_eq_next]
          exact secondPost.returned_state (returned endpoint .Ok)
        let firstSupport : Supported (first checked values) origin.state :=
          ⟨intermediate, firstPost.returned_state (returned intermediate .Ok)⟩
        let secondSupport : Supported
            (SourceDependent.selected checked values (packet firstSupport.endpoint)) firstSupport.endpoint.state :=
          ⟨endpoint, secondStep⟩
        refine ⟨⟨firstSupport, secondSupport⟩, middle, invoke_returned _ firstCall,
          selected_packet checked values intermediate, ?_, rfl,
          (firstPost.returned_owns (returned intermediate .Ok)).2,
          (secondPost.returned_owns (returned endpoint .Ok)).2.trans
            (firstPost.returned_owns (returned intermediate .Ok)).2,
          (firstPost.returned_owns (returned intermediate .Ok)).1,
          (secondPost.returned_owns (returned endpoint .Ok)).1, ?_, dependent⟩
        · change vave.invoke middle
            (SourceDependent.selected checked values (packet intermediate)).program intermediate.owner =
              ok (.Ok (.Returned endpoint), after)
          rw [SourceDependent.selected_eq_next]
          exact invoke_returned endpoint secondCall
        · exact secondPost.trace.trans (congrArg (· ++ endpoint.observation.trace.val) firstPost.trace)

/-- Second-call startup refusal retains the supported first return and its selected request. -/
theorem run_supported_interrupted {source : owned.Source} {checked : Checked source}
    {values : Inputs checked.program} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked values before origin frame) (endpoint : vave.Endpoint) (reason : desc.Refusal)
    (call : vave.Prepared.run (prepare checked values) before origin.handle =
      ok (.Interrupted reason endpoint, after)) :
    ∃ result : Supported (first checked values) origin.state,
      result.endpoint = endpoint ∧
      vave.invoke before (first checked values).program origin.handle =
        ok (.Ok (.Returned result.endpoint), after) ∧
      vave.Continuation.select (continuation checked values) result.endpoint =
        ok (SourceDependent.selected checked values (packet result.endpoint)).program ∧
      vave.invoke after (SourceDependent.selected checked values (packet result.endpoint)).program
        result.endpoint.owner = ok (.Err reason, after) ∧
      Owns after (claim result.endpoint :: frame) ∧
      resourceId result.endpoint.owner = resourceId origin.handle ∧
      after.trace.val = before.trace.val ++ result.endpoint.observation.trace.val := by
  have derivation := run_derivation ready call
  generalize same : vave.Execution.Interrupted reason endpoint = execution at derivation
  cases derivation with
  | notStarted => cases same
  | refused => cases same
  | faulted => cases same
  | continued intermediate middle result after firstCall firstPost secondCall secondPost =>
    cases result with
    | Ok invocation => cases invocation <;> cases same
    | Err stopped =>
      cases same
      have unchanged : after = middle := secondPost
      subst middle
      let support : Supported (first checked values) origin.state :=
        ⟨endpoint, firstPost.returned_state (returned endpoint .Ok)⟩
      refine ⟨support, rfl, invoke_returned _ firstCall, selected_packet checked values endpoint,
        ?_, (firstPost.returned_owns (returned endpoint .Ok)).1,
        (firstPost.returned_owns (returned endpoint .Ok)).2, firstPost.trace⟩
      change vave.invoke after (SourceDependent.selected checked values (packet endpoint)).program
        endpoint.owner = ok (.Err reason, after)
      rw [SourceDependent.selected_eq_next]
      exact invoke_startup secondCall

end Desc.Vave

/-- info: 'Desc.Vave.Supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Supported

/-- info: 'Desc.Vave.TwoReturns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.TwoReturns

/-- info: 'Desc.Vave.run_supported_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.run_supported_return

/-- info: 'Desc.Vave.run_supported_interrupted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.run_supported_interrupted
