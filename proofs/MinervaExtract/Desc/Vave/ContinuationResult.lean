import Desc.Vave.Continuation

/-! Retained views interpret complete records while authority follows the actual stopping point. -/

open Aeneas Aeneas.Std Result affectio vav_core
open MinervaExtract.ResultModel

namespace Desc.Vave.Continuation

open Vav.Indexed RunResult DependentResult

def outcome : vave.continuation.State → vave.continuation.Outcome
  | .NotStarted reason attempted => .NotStarted reason attempted
  | .Refused endpoint => .Refused endpoint
  | .Faulted observation => .Faulted observation
  | .Continued first tail => match tail with
    | .Err reason => .NotStarted reason first.owner
    | .Ok (.Returned endpoint) => .Returned endpoint
    | .Ok (.Refused endpoint) => .Refused endpoint
    | .Ok (.Faulted observation) => .Faulted observation

theorem outcome_eq (execution : vave.continuation.Execution) :
    vave.continuation.Execution.outcome execution = ok (outcome execution.state) := by
  rcases execution with ⟨source, state⟩
  cases state with
  | NotStarted | Refused | Faulted => rfl
  | Continued first tail => cases tail with
    | Err => rfl
    | Ok invocation => cases invocation <;> rfl

theorem stage_eq (execution : vave.continuation.Execution) :
    vave.continuation.Execution.stage execution =
      ok (match execution.state with | .Continued _ _ => .Then | _ => .First) := by
  rcases execution with ⟨source, state⟩
  cases state <;> rfl

theorem retained_eq (execution : vave.continuation.Execution) :
    vave.continuation.Execution.retained execution =
      ok (match execution.state with
        | .Continued endpoint _ => some ⟨execution.source, endpoint⟩
        | _ => none) := by
  rcases execution with ⟨source, state⟩
  cases state <;> rfl

def Authority (before after : desc.Store) (origin : Claim) (frame : List Claim)
    (execution : vave.continuation.Execution) : Prop :=
  match execution.state with
  | .NotStarted _ attempted => attempted = origin.handle ∧ after = before ∧ Owns after (origin :: frame)
  | .Refused endpoint =>
    Owns after (claim endpoint :: frame) ∧ resourceId endpoint.owner = resourceId origin.handle
  | .Faulted _ => Owns after frame
  | .Continued first tail => match tail with
    | .Err _ => Owns after (claim first :: frame) ∧ resourceId first.owner = resourceId origin.handle
    | .Ok (.Returned endpoint) | .Ok (.Refused endpoint) =>
      Owns after (claim endpoint :: frame) ∧ resourceId endpoint.owner = resourceId origin.handle
    | .Ok (.Faulted _) => Owns after frame

theorem Derivation.authority {source : owned.continuation.Captured} {checked : Checked source}
    {bit : Bool} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {execution : vave.continuation.Execution}
    (derivation : Derivation checked bit before origin frame execution after)
    (owns : Owns before (origin :: frame)) : Authority before after origin frame execution := by
  cases derivation with
  | notStarted => exact ⟨rfl, rfl, owns⟩
  | refused endpoint _ _ post => exact post.returned_owns (returned endpoint .Refusal)
  | faulted _ _ _ post => exact post.frame
  | continued first middle tail after _ firstPost _ tailPost =>
    have firstOwns := firstPost.returned_owns (returned first .Ok)
    cases tail with
    | Err reason =>
      have same : after = middle := tailPost
      subst after
      exact firstOwns
    | Ok invocation =>
      cases invocation with
      | Returned endpoint =>
        have secondOwns := tailPost.returned_owns (returned endpoint .Ok)
        exact ⟨secondOwns.1, secondOwns.2.trans firstOwns.2⟩
      | Refused endpoint =>
        have secondOwns := tailPost.returned_owns (returned endpoint .Refusal)
        exact ⟨secondOwns.1, secondOwns.2.trans firstOwns.2⟩
      | Faulted _ => exact tailPost.frame

theorem retained_interprets {source : owned.continuation.Captured} (checked : Checked source)
    (endpoint : vave.Endpoint) (tail : core.result.Result vave.Invocation desc.Refusal) :
    let binding := checked.binding endpoint
    let expected := (checked.record.realized.checked.code.recordCode checked.record.entry).eval
      checked.values (cursorReadout endpoint)
    vave.continuation.Execution.retained ⟨source, .Continued endpoint tail⟩ =
      ok (some ⟨source, endpoint⟩) ∧
    vave.continuation.Retained.record ⟨source, endpoint⟩ = ok binding.record ∧
    binding.bit = checked.record.cases.eval expected ∧
    binding.record.label = Vav.Indexed.eval checked.record.realized.checked.code.condition
      (cursorReadout endpoint, checked.values) ∧
    binding.record.witness = endpoint ∧ binding.record.length.val = expected.1 ∧
    ∀ index : Usize, get_record binding.record index =
      if h : index.val < expected.1 then ok (some (expected.2 ⟨index.val, h⟩)) else ok none := by
  obtain ⟨view, record⟩ := retained_record source endpoint checked.count (checked.binding endpoint) tail
  exact ⟨view, record, Record.binding_interprets checked.record endpoint checked.values _ checked.agree
    (checked.binding endpoint)⟩

/-- The emitted run and retained view agree with the existing dependent computation. -/
theorem continue_actual_return {source : owned.continuation.Captured} (checked : Checked source)
    (bit : Bool) {before middle : desc.Store} {origin : Claim} {frame : List Claim}
    (endpoint : vave.Endpoint)
    (firstCall : desc.Store.run before (Source.request source.program.first bit).program origin.handle
      (Slice.new Bool) = ok (.Ok (endpointOutcome endpoint .Ok, some endpoint.owner), middle))
    (firstPost : RunPost (Source.request source.program.first bit).program (Slice.new Bool) origin frame
      before middle (endpointOutcome endpoint .Ok) (some endpoint.owner))
    (room : StoreRunRoom middle
      (Source.request source.program.«then» (checked.binding endpoint).bit).program endpoint.state) :
    ∃ (support : Supported (Source.request source.program.first bit) origin.state)
      (binding : Record.Binding source.program.template source.program.consumer support.endpoint
        (alloc.vec.Vec.deref source.captures))
      (ready : Record.Ready binding source.program.«then» middle frame),
      support.endpoint = endpoint ∧
      ∃ tail after,
        vave.continuation.Prepared.run (prepare source bit) before origin.handle =
          ok (⟨source, .Continued endpoint tail⟩, after) ∧
        vave.continuation.Retained.record ⟨source, endpoint⟩ = ok binding.record ∧
        restore (State.mapValue Sigma.fst (Record.execute support binding source.program.«then» ready).2) =
          ok (invocationResultRaw tail, after) := by
  let support : Supported (Source.request source.program.first bit) origin.state :=
    ⟨endpoint, firstPost.returned_state (returned endpoint .Ok)⟩
  let binding := checked.binding endpoint
  let ready : Record.Ready binding source.program.«then» middle frame :=
    ⟨(firstPost.returned_owns (returned endpoint .Ok)).1, room⟩
  obtain ⟨tail, after, tailCall, semantic⟩ := Record.execute_invocation support binding source.program.«then» ready
  exact ⟨support, binding, ready, rfl, tail, after,
    run_continued source bit checked.count endpoint binding before middle after origin.handle tail
      (invoke_returned endpoint firstCall) tailCall,
    (retained_record source endpoint checked.count binding tail).2, semantic⟩

def events (state : vave.continuation.State) : List desc.Event :=
  match state with
  | .NotStarted _ _ => []
  | .Refused endpoint => endpoint.observation.trace.val
  | .Faulted observation => observation.trace.val
  | .Continued first tail => first.observation.trace.val ++ match tail with
    | .Err _ => []
    | .Ok (.Returned endpoint) | .Ok (.Refused endpoint) => endpoint.observation.trace.val
    | .Ok (.Faulted observation) => observation.trace.val

theorem Derivation.trace {source : owned.continuation.Captured} {checked : Checked source}
    {bit : Bool} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {execution : vave.continuation.Execution}
    (derivation : Derivation checked bit before origin frame execution after) :
    after.trace.val = before.trace.val ++ events execution.state := by
  cases derivation with
  | notStarted => simp [events]
  | refused _ _ _ post => exact post.trace
  | faulted _ _ _ post => exact post.trace
  | continued first middle tail after _ firstPost _ tailPost =>
    cases tail with
    | Err reason =>
      have same : after = middle := tailPost
      subst after
      simpa [events, endpointOutcome] using firstPost.trace
    | Ok invocation =>
      cases invocation <;>
        simpa [events, endpointOutcome, faultOutcome, List.append_assoc, firstPost.trace] using tailPost.trace

end Desc.Vave.Continuation

/-- info: 'Desc.Vave.Continuation.Authority' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Authority

/-- info: 'Desc.Vave.Continuation.Derivation.authority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Derivation.authority

/-- info: 'Desc.Vave.Continuation.retained_interprets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.retained_interprets

/-- info: 'Desc.Vave.Continuation.continue_actual_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.continue_actual_return

/-- info: 'Desc.Vave.Continuation.events' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.events

/-- info: 'Desc.Vave.Continuation.Derivation.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Derivation.trace

/-- info: 'Desc.Vave.Continuation.outcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.outcome
/-- info: 'Desc.Vave.Continuation.outcome_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.outcome_eq
/-- info: 'Desc.Vave.Continuation.stage_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.stage_eq
/-- info: 'Desc.Vave.Continuation.retained_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.retained_eq
