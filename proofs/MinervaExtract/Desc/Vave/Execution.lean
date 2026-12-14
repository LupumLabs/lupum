import Desc.Vave.Result

open Aeneas Aeneas.Std Result affectio vav_core

namespace Desc.Vave

open Source

def claim (endpoint : vave.Endpoint) : Claim := ⟨endpoint.owner, endpoint.state⟩

def returned (endpoint : vave.Endpoint) (tag : desc.Tag) :
    Returned (endpointOutcome endpoint tag) (some endpoint.owner) :=
  ⟨claim endpoint, rfl, rfl⟩

def finish (intermediate : vave.Endpoint) :
    core.result.Result vave.Invocation desc.Refusal → vave.Execution
  | .Err reason => .Interrupted reason intermediate
  | .Ok (.Returned endpoint) => .Returned endpoint
  | .Ok (.Refused endpoint) => .Refused .Then endpoint
  | .Ok (.Faulted observation) => .Faulted .Then observation

/-- Both calls and their ownership judgments remain attached to the actual endpoints. -/
inductive ExecutionDerivation {source : owned.Source} (checked : Checked source)
    (values : Inputs checked.program) (before : desc.Store) (origin : Claim) (frame : List Claim) :
    vave.Execution → desc.Store → Prop
  | notStarted (reason : desc.Refusal)
      (call : desc.Store.run before (first checked values).program origin.handle (Slice.new Bool) =
        ok (.Err reason, before)) :
      ExecutionDerivation checked values before origin frame (.NotStarted reason origin.handle) before
  | refused (endpoint : vave.Endpoint) (after : desc.Store)
      (call : desc.Store.run before (first checked values).program origin.handle (Slice.new Bool) =
        ok (.Ok (endpointOutcome endpoint .Refusal, some endpoint.owner), after))
      (post : RunPost (first checked values).program (Slice.new Bool) origin frame before after
        (endpointOutcome endpoint .Refusal) (some endpoint.owner)) :
      ExecutionDerivation checked values before origin frame (.Refused .First endpoint) after
  | faulted (observation : vave.Observation) (after : desc.Store)
      (call : desc.Store.run before (first checked values).program origin.handle (Slice.new Bool) =
        ok (.Ok (faultOutcome observation, none), after))
      (post : RunPost (first checked values).program (Slice.new Bool) origin frame before after
        (faultOutcome observation) none) :
      ExecutionDerivation checked values before origin frame (.Faulted .First observation) after
  | continued (intermediate : vave.Endpoint) (middle : desc.Store)
      (result : core.result.Result vave.Invocation desc.Refusal) (after : desc.Store)
      (firstCall : desc.Store.run before (first checked values).program origin.handle (Slice.new Bool) =
        ok (.Ok (endpointOutcome intermediate .Ok, some intermediate.owner), middle))
      (firstPost : RunPost (first checked values).program (Slice.new Bool) origin frame before middle
        (endpointOutcome intermediate .Ok) (some intermediate.owner))
      (secondCall : desc.Store.run middle
        (next checked values (endpointOutcome intermediate .Ok) intermediate.state).program
        intermediate.owner (Slice.new Bool) = ok (invocationResultRaw result, after))
      (secondPost : RunJudgment
        (next checked values (endpointOutcome intermediate .Ok) intermediate.state).program
        (Slice.new Bool) (claim intermediate) frame middle (ok (invocationResultRaw result, after))) :
      ExecutionDerivation checked values before origin frame (finish intermediate result) after

theorem run_spec {source : owned.Source} {checked : Checked source} {values : Inputs checked.program}
    {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked values before origin frame) :
    ∃ execution after, vave.Prepared.run (prepare checked values) before origin.handle =
      ok (execution, after) ∧ ExecutionDerivation checked values before origin frame execution after := by
  obtain ⟨result, middle, call, raw, post⟩ := invoke_spec
    (ready.owns.run_judgment _ (Slice.new Bool) (admitted_scoped (first checked values).admitted)
      ready.firstRoom)
  cases result with
  | Err reason =>
    have same : middle = before := post
    subst middle
    exact ⟨.NotStarted reason origin.handle, before,
      by simp [vave.Prepared.run, prepare, call, uncurry], .notStarted reason raw⟩
  | Ok result =>
    cases result with
    | Refused endpoint =>
      exact ⟨.Refused .First endpoint, middle,
        by simp [vave.Prepared.run, prepare, call, uncurry], .refused endpoint middle raw post⟩
    | Faulted observation =>
      exact ⟨.Faulted .First observation, middle,
        by simp [vave.Prepared.run, prepare, call, uncurry], .faulted observation middle raw post⟩
    | Returned endpoint =>
      change RunPost _ _ _ _ _ _ (endpointOutcome endpoint .Ok) (some endpoint.owner) at post
      have owns := (post.returned_owns (returned endpoint .Ok)).1
      have room := ready.nextRoom _ _ middle (returned endpoint .Ok) raw post rfl
      obtain ⟨second, after, secondCall, secondRaw, secondPost⟩ := invoke_spec
        (owns.run_judgment _ (Slice.new Bool)
          (admitted_scoped (next checked values (endpointOutcome endpoint .Ok) endpoint.state).admitted)
          room)
      refine ⟨finish endpoint second, after, ?_,
        .continued endpoint middle second after raw post secondRaw secondPost⟩
      have selected := select_eq checked values endpoint (endpointOutcome endpoint .Ok)
      change vave.invoke middle
        (next checked values (endpointOutcome endpoint .Ok) endpoint.state).program endpoint.owner = _
        at secondCall
      simp only [vave.Prepared.run, prepare, call, bind_tc_ok, uncurry, selected, secondCall]
      cases second with
      | Err reason => rfl
      | Ok invocation => cases invocation <;> rfl

theorem ExecutionDerivation.erases {source : owned.Source} {checked : Checked source}
    {values : Inputs checked.program} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {execution : vave.Execution}
    (derivation : ExecutionDerivation checked values before origin frame execution after) :
    Source.run checked values before origin.handle = ok (executionRaw execution, after) := by
  cases derivation with
  | notStarted reason call =>
    simp only [Source.run, first, request] at call ⊢
    rw [call, thenRun_startup]
    rfl
  | refused endpoint after call post =>
    change thenRun (desc.Store.run before (first checked values).program origin.handle (Slice.new Bool)) _ = _
    rw [call, thenRun_stopped _ _ _ (Or.inl rfl)]
    rfl
  | faulted observation after call post =>
    change thenRun (desc.Store.run before (first checked values).program origin.handle (Slice.new Bool)) _ = _
    rw [call, thenRun_stopped _ _ _ (Or.inr rfl)]
    rfl
  | continued intermediate middle result after firstCall firstPost secondCall secondPost =>
    change thenRun (desc.Store.run before (first checked values).program origin.handle (Slice.new Bool)) _ = _
    rw [firstCall, thenRun_success _ _ _ rfl]
    change desc.Store.run middle
      (next checked values (endpointOutcome intermediate .Ok) intermediate.state).program
      intermediate.owner (Slice.new Bool) = _
    rw [secondCall]
    cases result with
    | Err reason => rfl
    | Ok invocation => cases invocation <;> rfl

theorem run_erases {source : owned.Source} {checked : Checked source} {values : Inputs checked.program}
    {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked values before origin frame) :
    erase (vave.Prepared.run (prepare checked values) before origin.handle) =
      Source.run checked values before origin.handle := by
  obtain ⟨execution, after, call, derivation⟩ := run_spec ready
  rw [call, derivation.erases]
  rfl

end Desc.Vave

/-- info: 'Desc.Vave.claim' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.claim

/-- info: 'Desc.Vave.returned' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.returned

/-- info: 'Desc.Vave.finish' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.finish

/-- info: 'Desc.Vave.ExecutionDerivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ExecutionDerivation

/-- info: 'Desc.Vave.run_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.run_spec

/-- info: 'Desc.Vave.ExecutionDerivation.erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ExecutionDerivation.erases

/-- info: 'Desc.Vave.run_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.run_erases
