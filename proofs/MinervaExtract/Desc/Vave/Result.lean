import Desc.Vave.Preparation

open Aeneas Aeneas.Std Result WP affectio

namespace Desc.Vave

def endpointOutcome (endpoint : vave.Endpoint) (tag : desc.Tag) : desc.Outcome where
  tag := tag
  history := endpoint.observation.history
  resource := some endpoint.state
  trace := endpoint.observation.trace

def faultOutcome (observation : vave.Observation) : desc.Outcome where
  tag := .Fault
  history := observation.history
  resource := none
  trace := observation.trace

def invocationRaw : vave.Invocation → desc.Outcome × Option desc.Handle
  | .Returned endpoint => (endpointOutcome endpoint .Ok, some endpoint.owner)
  | .Refused endpoint => (endpointOutcome endpoint .Refusal, some endpoint.owner)
  | .Faulted observation => (faultOutcome observation, none)

def invocationResultRaw : core.result.Result vave.Invocation desc.Refusal →
    core.result.Result (desc.Outcome × Option desc.Handle) desc.Refusal
  | .Ok invocation => .Ok (invocationRaw invocation)
  | .Err reason => .Err reason

def executionRaw : vave.Execution → core.result.Result (desc.Outcome × Option desc.Handle) desc.Refusal
  | .NotStarted reason _ | .Interrupted reason _ => .Err reason
  | .Returned endpoint => .Ok (endpointOutcome endpoint .Ok, some endpoint.owner)
  | .Refused _ endpoint => .Ok (endpointOutcome endpoint .Refusal, some endpoint.owner)
  | .Faulted _ observation => .Ok (faultOutcome observation, none)

def erase (result : Result (vave.Execution × desc.Store)) : RunComputation := do
  let (execution, after) ← result
  ok (executionRaw execution, after)

def endpointOf {outcome : desc.Outcome} {renewed : Option desc.Handle}
    (packet : Returned outcome renewed) : vave.Endpoint :=
  ⟨packet.claim.handle, packet.claim.state, ⟨outcome.history, outcome.trace⟩⟩

theorem endpointOf_outcome {outcome : desc.Outcome} {renewed : Option desc.Handle}
    (packet : Returned outcome renewed) (tag : desc.Tag) (same : outcome.tag = tag) :
    endpointOutcome (endpointOf packet) tag = outcome := by
  cases outcome
  cases packet with
  | mk claim resource handle =>
    dsimp only at same resource
    cases same
    cases resource
    rfl

private theorem empty_slice :
    Aeneas.Std.Array.to_slice (Aeneas.Std.Array.empty Bool) = Slice.new Bool := rfl

theorem invoke_startup {before after : desc.Store} {program : desc.Program}
    {owner : desc.Handle} {reason : desc.Refusal}
    (call : desc.Store.run before program owner (Slice.new Bool) = ok (.Err reason, after)) :
    vave.invoke before program owner = ok (.Err reason, after) := by
  simp [vave.invoke, call, lift, empty_slice, uncurry, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem invoke_returned {before after : desc.Store} {program : desc.Program} {owner : desc.Handle}
    (endpoint : vave.Endpoint)
    (call : desc.Store.run before program owner (Slice.new Bool) =
      ok (.Ok (endpointOutcome endpoint .Ok, some endpoint.owner), after)) :
    vave.invoke before program owner = ok (.Ok (.Returned endpoint), after) := by
  simp [vave.invoke, call, endpointOutcome, lift, empty_slice, uncurry,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem invoke_refused {before after : desc.Store} {program : desc.Program} {owner : desc.Handle}
    (endpoint : vave.Endpoint)
    (call : desc.Store.run before program owner (Slice.new Bool) =
      ok (.Ok (endpointOutcome endpoint .Refusal, some endpoint.owner), after)) :
    vave.invoke before program owner = ok (.Ok (.Refused endpoint), after) := by
  simp [vave.invoke, call, endpointOutcome, lift, empty_slice, uncurry,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem invoke_faulted {before after : desc.Store} {program : desc.Program} {owner : desc.Handle}
    (observation : vave.Observation)
    (call : desc.Store.run before program owner (Slice.new Bool) =
      ok (.Ok (faultOutcome observation, none), after)) :
    vave.invoke before program owner = ok (.Ok (.Faulted observation), after) := by
  simp [vave.invoke, call, faultOutcome, lift, empty_slice, uncurry,
    core.result.Result.Insts.CoreOpsTry.branch]

/-- The existing store judgment excludes every malformed classification branch. -/
theorem invoke_spec {before : desc.Store} {program : desc.Program} {origin : Claim} {frame : List Claim}
    (judgment : RunJudgment program (Slice.new Bool) origin frame before
      (desc.Store.run before program origin.handle (Slice.new Bool))) :
    ∃ result after, vave.invoke before program origin.handle = ok (result, after) ∧
      desc.Store.run before program origin.handle (Slice.new Bool) =
        ok (invocationResultRaw result, after) ∧
      RunJudgment program (Slice.new Bool) origin frame before
        (ok (invocationResultRaw result, after)) := by
  cases call : desc.Store.run before program origin.handle (Slice.new Bool) with
  | fail error => simp [call, RunJudgment] at judgment
  | div => simp [call, RunJudgment] at judgment
  | ok pair =>
    rcases pair with ⟨result, after⟩
    have post := judgment
    rw [call] at post
    cases result with
    | Err reason => exact ⟨.Err reason, after, invoke_startup call, rfl, post⟩
    | Ok pair =>
      rcases pair with ⟨outcome, renewed⟩
      change RunPost program (Slice.new Bool) origin frame before after outcome renewed at post
      cases tag : outcome.tag with
      | Ok =>
        let packet := post.returned (Or.inl tag)
        have same : invocationRaw (.Returned (endpointOf packet)) = (outcome, renewed) := by
          change (endpointOutcome (endpointOf packet) .Ok, some packet.claim.handle) = _
          rw [endpointOf_outcome packet .Ok tag]
          exact congrArg (fun handle => (outcome, handle)) packet.handle.symm
        have raw := call
        rw [← same] at raw
        exact ⟨.Ok (.Returned (endpointOf packet)), after, invoke_returned _ raw,
          by simpa only [call, invocationResultRaw] using raw,
          by simpa only [invocationResultRaw, same, RunJudgment] using post⟩
      | Refusal =>
        let packet := post.returned (Or.inr tag)
        have same : invocationRaw (.Refused (endpointOf packet)) = (outcome, renewed) := by
          change (endpointOutcome (endpointOf packet) .Refusal, some packet.claim.handle) = _
          rw [endpointOf_outcome packet .Refusal tag]
          exact congrArg (fun handle => (outcome, handle)) packet.handle.symm
        have raw := call
        rw [← same] at raw
        exact ⟨.Ok (.Refused (endpointOf packet)), after, invoke_refused _ raw,
          by simpa only [call, invocationResultRaw] using raw,
          by simpa only [invocationResultRaw, same, RunJudgment] using post⟩
      | Fault =>
        have resource : outcome.resource = none := by simpa [OutcomeShape, tag] using post.shape
        have noOwner : renewed = none := by
          have owns := post.owns
          cases renewed <;> simp_all [RunOwns]
        let observation : vave.Observation := ⟨outcome.history, outcome.trace⟩
        have same : invocationRaw (.Faulted observation) = (outcome, renewed) := by
          cases outcome
          simp_all [invocationRaw, faultOutcome, observation]
        have raw := call
        rw [← same] at raw
        exact ⟨.Ok (.Faulted observation), after, invoke_faulted _ raw,
          by simpa only [call, invocationResultRaw] using raw,
          by simpa only [invocationResultRaw, same, RunJudgment] using post⟩

end Desc.Vave

/-- info: 'Desc.Vave.endpointOutcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.endpointOutcome

/-- info: 'Desc.Vave.faultOutcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.faultOutcome

/-- info: 'Desc.Vave.invocationRaw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.invocationRaw

/-- info: 'Desc.Vave.invocationResultRaw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.invocationResultRaw

/-- info: 'Desc.Vave.executionRaw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.executionRaw

/-- info: 'Desc.Vave.erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.erase

/-- info: 'Desc.Vave.endpointOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.endpointOf

/-- info: 'Desc.Vave.endpointOf_outcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.endpointOf_outcome

/-- info: 'Desc.Vave.invoke_startup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.invoke_startup

/-- info: 'Desc.Vave.invoke_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.invoke_returned

/-- info: 'Desc.Vave.invoke_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.invoke_refused

/-- info: 'Desc.Vave.invoke_faulted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.invoke_faulted

/-- info: 'Desc.Vave.invoke_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.invoke_spec
