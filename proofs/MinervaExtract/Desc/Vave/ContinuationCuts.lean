import Desc.Vave.ContinuationResult

/-! Reached administrative boundaries retain actual data and export only current authority. -/

open Aeneas Aeneas.Std Result affectio vav_core

namespace Desc.Vave.ContinuationCuts

open Continuation

inductive ProducerStop where
  | notStarted (reason : desc.Refusal) (attempted : desc.Handle)
  | refused (endpoint : vave.Endpoint)
  | faulted (observation : vave.Observation)

def ProducerStop.state : ProducerStop → vave.continuation.State
  | .notStarted reason attempted => .NotStarted reason attempted
  | .refused endpoint => .Refused endpoint
  | .faulted observation => .Faulted observation

/-- A ready cut carries actual binding and selection evidence; a raw cut does not. -/
inductive Cut (source : owned.continuation.Captured) where
  | entry
  | firstReturned (stop : ProducerStop)
  | rawReturned (endpoint : vave.Endpoint)
  | ready (endpoint : vave.Endpoint)
      (binding : Record.Binding source.program.template source.program.consumer endpoint
        (alloc.vec.Vec.deref source.captures))
  | tailReturned (endpoint : vave.Endpoint)
      (binding : Record.Binding source.program.template source.program.consumer endpoint
        (alloc.vec.Vec.deref source.captures))
      (tail : core.result.Result vave.Invocation desc.Refusal)

def Cut.completed {source : owned.continuation.Captured} : Cut source → Option vave.continuation.Execution
  | .firstReturned stop => some ⟨source, stop.state⟩
  | .tailReturned endpoint _ tail => some ⟨source, .Continued endpoint tail⟩
  | _ => none

def Cut.producer {source : owned.continuation.Captured} : Cut source → Option vave.Endpoint
  | .rawReturned endpoint | .ready endpoint _ | .tailReturned endpoint _ _ => some endpoint
  | _ => none

def Cut.record {source : owned.continuation.Captured} : Cut source → Option (record.Record vave.Endpoint)
  | .ready _ binding | .tailReturned _ binding _ => some binding.record
  | _ => none

def Cut.argument {source : owned.continuation.Captured} : Cut source → Option Bool
  | .ready _ binding | .tailReturned _ binding _ => some binding.bit
  | _ => none

def Cut.firstOutcome {source : owned.continuation.Captured} :
    Cut source → Option (core.result.Result vave.Invocation desc.Refusal)
  | .entry => none
  | .firstReturned (.notStarted reason _) => some (.Err reason)
  | .firstReturned (.refused endpoint) => some (.Ok (.Refused endpoint))
  | .firstReturned (.faulted observation) => some (.Ok (.Faulted observation))
  | .rawReturned endpoint | .ready endpoint _ | .tailReturned endpoint _ _ => some (.Ok (.Returned endpoint))

def Cut.current {source : owned.continuation.Captured} (origin : Claim) : Cut source → Option Claim
  | .entry | .firstReturned (.notStarted _ _) => some origin
  | .firstReturned (.refused endpoint) | .rawReturned endpoint | .ready endpoint _ => some (claim endpoint)
  | .firstReturned (.faulted _) => none
  | .tailReturned endpoint _ (.Err _) => some (claim endpoint)
  | .tailReturned _ _ (.Ok (.Returned endpoint)) | .tailReturned _ _ (.Ok (.Refused endpoint)) =>
    some (claim endpoint)
  | .tailReturned _ _ (.Ok (.Faulted _)) => none

def Cut.events {source : owned.continuation.Captured} : Cut source → List desc.Event
  | .entry => []
  | .firstReturned stop => Continuation.events stop.state
  | .rawReturned endpoint | .ready endpoint _ => endpoint.observation.trace.val
  | .tailReturned endpoint _ tail => Continuation.events (.Continued endpoint tail)

def Exports (after : desc.Store) (origin : Claim) (frame : List Claim) : Option Claim → Prop
  | none => Owns after frame
  | some owner => Owns after (owner :: frame) ∧ resourceId owner.handle = resourceId origin.handle

/-- Calls use an explicit producer argument; source preparation additionally requires its issuing equation. -/
inductive Reached {source : owned.continuation.Captured} (checked : Checked source) (bit : Bool)
    (before : desc.Store) (origin : Claim) (frame : List Claim) : Cut source → desc.Store → Prop
  | entry : Reached checked bit before origin frame .entry before
  | firstReturned (stop : ProducerStop) (after : desc.Store)
      (derivation : Derivation checked bit before origin frame ⟨source, stop.state⟩ after) :
      Reached checked bit before origin frame (.firstReturned stop) after
  | rawReturned (endpoint : vave.Endpoint) (middle : desc.Store)
      (call : desc.Store.run before (Source.request source.program.first bit).program origin.handle
        (Slice.new Bool) = ok (.Ok (endpointOutcome endpoint .Ok, some endpoint.owner), middle))
      (post : RunPost (Source.request source.program.first bit).program (Slice.new Bool) origin frame
        before middle (endpointOutcome endpoint .Ok) (some endpoint.owner)) :
      Reached checked bit before origin frame (.rawReturned endpoint) middle
  | ready (endpoint : vave.Endpoint)
      (binding : Record.Binding source.program.template source.program.consumer endpoint
        (alloc.vec.Vec.deref source.captures)) (middle : desc.Store)
      (produced : Reached checked bit before origin frame (.rawReturned endpoint) middle) :
      Reached checked bit before origin frame (.ready endpoint binding) middle
  | tailReturned (endpoint : vave.Endpoint)
      (binding : Record.Binding source.program.template source.program.consumer endpoint
        (alloc.vec.Vec.deref source.captures)) (middle : desc.Store)
      (tail : core.result.Result vave.Invocation desc.Refusal) (after : desc.Store)
      (selected : Reached checked bit before origin frame (.ready endpoint binding) middle)
      (call : desc.Store.run middle (Source.request source.program.«then» binding.bit).program
        endpoint.owner (Slice.new Bool) = ok (invocationResultRaw tail, after))
      (post : RunJudgment (Source.request source.program.«then» binding.bit).program (Slice.new Bool)
        (claim endpoint) frame middle (ok (invocationResultRaw tail, after))) :
      Reached checked bit before origin frame (.tailReturned endpoint binding tail) after

theorem Reached.raw_provenance {source : owned.continuation.Captured} {checked : Checked source}
    {bit : Bool} {before middle : desc.Store} {origin : Claim} {frame : List Claim}
    {endpoint : vave.Endpoint}
    (reached : Reached checked bit before origin frame (.rawReturned endpoint) middle) :
    desc.Store.run before (Source.request source.program.first bit).program origin.handle (Slice.new Bool) =
      ok (.Ok (endpointOutcome endpoint .Ok, some endpoint.owner), middle) ∧
    RunPost (Source.request source.program.first bit).program (Slice.new Bool) origin frame before middle
      (endpointOutcome endpoint .Ok) (some endpoint.owner) := by
  cases reached with
  | rawReturned _ _ call post => exact ⟨call, post⟩

/-- First-call provenance includes returned stops, even when no producer record exists. -/
theorem Reached.first_provenance {source : owned.continuation.Captured} {checked : Checked source}
    {bit : Bool} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {cut : Cut source} (reached : Reached checked bit before origin frame cut after) :
    ∀ result, cut.firstOutcome = some result →
      ∃ middle, desc.Store.run before (Source.request source.program.first bit).program
          origin.handle (Slice.new Bool) = ok (invocationResultRaw result, middle) ∧
        RunJudgment (Source.request source.program.first bit).program (Slice.new Bool)
          origin frame before (ok (invocationResultRaw result, middle)) := by
  induction reached with
  | entry => intro result observed; cases observed
  | firstReturned stop after derivation =>
    intro result observed
    cases stop with
    | notStarted reason attempted =>
      cases derivation with
      | notStarted reason call =>
        have same := Option.some.inj observed
        subst result
        exact ⟨before, call, rfl⟩
    | refused endpoint =>
      cases derivation with
      | refused endpoint after call post =>
        have same := Option.some.inj observed
        subst result
        exact ⟨after, call, post⟩
    | faulted observation =>
      cases derivation with
      | faulted observation after call post =>
        have same := Option.some.inj observed
        subst result
        exact ⟨after, call, post⟩
  | rawReturned endpoint middle call post =>
    intro result observed
    have same := Option.some.inj observed
    subst result
    exact ⟨middle, call, post⟩
  | ready endpoint binding middle produced ih => exact ih
  | tailReturned endpoint binding middle tail after selected call post ih => exact ih

theorem completed_first {source : owned.continuation.Captured} (cut : Cut source)
    (execution : vave.continuation.Execution) (completed : cut.completed = some execution) :
    ∃ result, cut.firstOutcome = some result := by
  cases cut with
  | entry | rawReturned | ready => cases completed
  | firstReturned stop => cases stop <;> exact ⟨_, rfl⟩
  | tailReturned endpoint binding tail => exact ⟨_, rfl⟩

theorem Reached.ready_provenance {source : owned.continuation.Captured} {checked : Checked source}
    {bit : Bool} {before middle : desc.Store} {origin : Claim} {frame : List Claim}
    {endpoint : vave.Endpoint} {binding : Record.Binding source.program.template source.program.consumer
      endpoint (alloc.vec.Vec.deref source.captures)}
    (reached : Reached checked bit before origin frame (.ready endpoint binding) middle) :
    Reached checked bit before origin frame (.rawReturned endpoint) middle ∧
      vav.owned.continuation.Captured.select source endpoint (cursorReadout endpoint) = ok binding.bit := by
  cases reached with
  | ready _ _ _ produced => exact ⟨produced, selection_eq source endpoint checked.count binding⟩

theorem binding_bit_eq {source : owned.continuation.Captured} (checked : Checked source)
    (endpoint : vave.Endpoint) (binding : Record.Binding source.program.template source.program.consumer
      endpoint (alloc.vec.Vec.deref source.captures)) :
    binding.bit = (checked.binding endpoint).bit := by
  have actual := selection_eq source endpoint checked.count binding
  rw [selection_eq source endpoint checked.count (checked.binding endpoint)] at actual
  exact (Result.ok.inj actual).symm

theorem Reached.completed_derivation {source : owned.continuation.Captured} {checked : Checked source}
    {bit : Bool} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {cut : Cut source} (reached : Reached checked bit before origin frame cut after)
    (execution : vave.continuation.Execution) (completed : cut.completed = some execution) :
    Derivation checked bit before origin frame execution after := by
  cases reached with
  | entry | rawReturned | ready => cases completed
  | firstReturned stop after derivation =>
    have same := Option.some.inj completed
    subst execution
    exact derivation
  | tailReturned endpoint binding middle tail after selected call post =>
    have same := Option.some.inj completed
    subst execution
    obtain ⟨firstCall, firstPost⟩ := selected.ready_provenance.1.raw_provenance
    rw [binding_bit_eq checked endpoint binding] at call post
    exact .continued endpoint middle tail after firstCall firstPost call post

theorem Reached.exports {source : owned.continuation.Captured} {checked : Checked source}
    {bit : Bool} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {cut : Cut source} (reached : Reached checked bit before origin frame cut after)
    (owns : Owns before (origin :: frame)) : Exports after origin frame (cut.current origin) := by
  induction reached with
  | entry => exact ⟨owns, rfl⟩
  | firstReturned stop after derivation =>
    have authority := derivation.authority owns
    cases stop with
    | notStarted => exact ⟨authority.2.2, rfl⟩
    | refused => exact authority
    | faulted => exact authority
  | rawReturned endpoint middle call post => exact post.returned_owns (returned endpoint .Ok)
  | ready endpoint binding middle produced ih => exact ih
  | tailReturned endpoint binding middle tail after selected call post ih =>
    cases tail with
    | Err reason =>
      have same : after = middle := post
      subst after
      exact ih
    | Ok invocation =>
      cases invocation with
      | Returned target =>
        have targetOwns := post.returned_owns (returned target .Ok)
        exact ⟨targetOwns.1, targetOwns.2.trans ih.2⟩
      | Refused target =>
        have targetOwns := post.returned_owns (returned target .Refusal)
        exact ⟨targetOwns.1, targetOwns.2.trans ih.2⟩
      | Faulted => exact post.frame

theorem Reached.trace {source : owned.continuation.Captured} {checked : Checked source}
    {bit : Bool} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {cut : Cut source} (reached : Reached checked bit before origin frame cut after) :
    after.trace.val = before.trace.val ++ cut.events := by
  induction reached with
  | entry => simp [Cut.events]
  | firstReturned stop after derivation => exact derivation.trace
  | rawReturned endpoint middle call post => exact post.trace
  | ready endpoint binding middle produced ih => exact ih
  | tailReturned endpoint binding middle tail after selected call post ih =>
    cases tail with
    | Err reason =>
      have same : after = middle := post
      subst after
      simpa [Cut.events, Continuation.events] using ih
    | Ok invocation =>
      have actual := post.trace
      cases invocation <;>
        simpa [Cut.events, Continuation.events, endpointOutcome, faultOutcome, ih, List.append_assoc] using actual

private theorem invoke_of_raw {before after : desc.Store} {program : desc.Program}
    {owner : desc.Handle} (result : core.result.Result vave.Invocation desc.Refusal)
    (call : desc.Store.run before program owner (Slice.new Bool) = ok (invocationResultRaw result, after)) :
    vave.invoke before program owner = ok (result, after) := by
  cases result with
  | Err reason => exact invoke_startup call
  | Ok invocation =>
    cases invocation with
    | Returned endpoint => exact invoke_returned endpoint call
    | Refused endpoint => exact invoke_refused endpoint call
    | Faulted observation => exact invoke_faulted observation call

theorem derivation_runs {source : owned.continuation.Captured} {checked : Checked source}
    {bit : Bool} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {execution : vave.continuation.Execution}
    (derivation : Derivation checked bit before origin frame execution after) :
    vave.continuation.Prepared.run (Continuation.prepare source bit) before origin.handle = ok (execution, after) := by
  cases derivation with
  | notStarted reason call =>
    have invoked := invoke_startup call
    simp only [Source.request] at invoked
    simp [vave.continuation.Prepared.run, vave.continuation.Prepared.run_state, Continuation.prepare, invoked, uncurry]
  | refused endpoint after call post =>
    have invoked := invoke_refused endpoint call
    simp only [Source.request] at invoked
    simp [vave.continuation.Prepared.run, vave.continuation.Prepared.run_state, Continuation.prepare, invoked, uncurry]
  | faulted observation after call post =>
    have invoked := invoke_faulted observation call
    simp only [Source.request] at invoked
    simp [vave.continuation.Prepared.run, vave.continuation.Prepared.run_state, Continuation.prepare, invoked, uncurry]
  | continued endpoint middle tail after firstCall firstPost tailCall tailPost =>
    exact run_continued source bit checked.count endpoint (checked.binding endpoint) before middle after
      origin.handle tail (invoke_returned endpoint firstCall) (invoke_of_raw tail tailCall)

theorem Reached.completed_runs {source : owned.continuation.Captured} {checked : Checked source}
    {bit : Bool} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {cut : Cut source} (reached : Reached checked bit before origin frame cut after)
    (execution : vave.continuation.Execution) (completed : cut.completed = some execution) :
    vave.continuation.Prepared.run (Continuation.prepare source bit) before origin.handle = ok (execution, after) :=
  derivation_runs (reached.completed_derivation execution completed)

/-- The issuing call fixes the producer argument as well as the retained source. -/
theorem Reached.prepared_runs {source : owned.continuation.Captured} {checked : Checked source}
    {bit : Bool} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {cut : Cut source} (reached : Reached checked bit before origin frame cut after)
    (first : first_captured_record source = ok (source.program.first, bit))
    (execution : vave.continuation.Execution) (completed : cut.completed = some execution) :
    ∃ prepared, vave.continuation.Prepared.new source = ok prepared ∧
      vave.continuation.Prepared.run prepared before origin.handle = ok (execution, after) :=
  ⟨Continuation.prepare source bit, Continuation.prepare_eq source bit first, reached.completed_runs execution completed⟩

theorem derivation_reached {source : owned.continuation.Captured} {checked : Checked source}
    {bit : Bool} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {execution : vave.continuation.Execution}
    (derivation : Derivation checked bit before origin frame execution after) :
    ∃ cut, Reached checked bit before origin frame cut after ∧ cut.completed = some execution := by
  cases derivation with
  | notStarted reason call =>
    exact ⟨.firstReturned (.notStarted reason origin.handle),
      .firstReturned _ _ (.notStarted reason call), rfl⟩
  | refused endpoint after call post =>
    exact ⟨.firstReturned (.refused endpoint), .firstReturned _ _ (.refused endpoint after call post), rfl⟩
  | faulted observation after call post =>
    exact ⟨.firstReturned (.faulted observation), .firstReturned _ _ (.faulted observation after call post), rfl⟩
  | continued endpoint middle tail after firstCall firstPost tailCall tailPost =>
    exact ⟨.tailReturned endpoint (checked.binding endpoint) tail,
      .tailReturned endpoint (checked.binding endpoint) middle tail after
        (.ready endpoint (checked.binding endpoint) middle (.rawReturned endpoint middle firstCall firstPost))
        tailCall tailPost, rfl⟩

theorem run_complete {source : owned.continuation.Captured} (checked : Checked source) (bit : Bool)
    {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked bit before origin frame) :
    ∃ cut execution after, vave.continuation.Prepared.run (Continuation.prepare source bit) before origin.handle =
      ok (execution, after) ∧ Reached checked bit before origin frame cut after ∧
      cut.completed = some execution := by
  obtain ⟨execution, after, run, derivation⟩ := Continuation.run_spec checked bit ready
  obtain ⟨cut, reached, completed⟩ := derivation_reached derivation
  exact ⟨cut, execution, after, run, reached, completed⟩

/-- Binding readiness preserves the complete record, including entries not inspected by selection. -/
theorem ready_interprets {source : owned.continuation.Captured} (checked : Checked source)
    (endpoint : vave.Endpoint) (binding : Record.Binding source.program.template source.program.consumer
      endpoint (alloc.vec.Vec.deref source.captures)) :
    let expected := (checked.record.realized.checked.code.recordCode checked.record.entry).eval
      checked.values (cursorReadout endpoint)
    binding.bit = checked.record.cases.eval expected ∧
      binding.record.label = Vav.Indexed.eval checked.record.realized.checked.code.condition
        (cursorReadout endpoint, checked.values) ∧ binding.record.witness = endpoint ∧
      binding.record.length.val = expected.1 ∧
      ∀ index : Usize, get_record binding.record index =
        if h : index.val < expected.1 then ok (some (expected.2 ⟨index.val, h⟩)) else ok none :=
  Record.binding_interprets checked.record endpoint checked.values _ checked.agree binding

theorem tail_retains {source : owned.continuation.Captured} (endpoint : vave.Endpoint)
    (binding : Record.Binding source.program.template source.program.consumer endpoint
      (alloc.vec.Vec.deref source.captures)) (tail : core.result.Result vave.Invocation desc.Refusal) :
    (Cut.tailReturned endpoint binding tail).producer = some endpoint ∧
      (Cut.tailReturned endpoint binding tail).record = some binding.record ∧
      (Cut.tailReturned endpoint binding tail).argument = some binding.bit := ⟨rfl, rfl, rfl⟩

theorem fault_exports_no_owner {source : owned.continuation.Captured} (origin : Claim)
    (endpoint : vave.Endpoint) (binding : Record.Binding source.program.template source.program.consumer
      endpoint (alloc.vec.Vec.deref source.captures)) (observation : vave.Observation) :
    (Cut.tailReturned endpoint binding (.Ok (.Faulted observation))).current origin = none := rfl

theorem raw_has_no_selection {source : owned.continuation.Captured} (endpoint : vave.Endpoint) :
    (Cut.rawReturned (source := source) endpoint).record = none ∧
      (Cut.rawReturned (source := source) endpoint).argument = none ∧
      (Cut.rawReturned (source := source) endpoint).completed = none := ⟨rfl, rfl, rfl⟩

theorem Reached.producer_provenance {source : owned.continuation.Captured} {checked : Checked source}
    {bit : Bool} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {cut : Cut source} (reached : Reached checked bit before origin frame cut after)
    (endpoint : vave.Endpoint) (retained : cut.producer = some endpoint) :
    ∃ middle, Reached checked bit before origin frame (.rawReturned endpoint) middle := by
  cases reached with
  | entry | firstReturned => cases retained
  | rawReturned actual middle call post =>
    have same : actual = endpoint := Option.some.inj retained
    subst endpoint
    exact ⟨_, .rawReturned _ _ call post⟩
  | ready actual binding middle produced =>
    have same : actual = endpoint := Option.some.inj retained
    subst endpoint
    exact ⟨_, produced⟩
  | tailReturned actual binding middle tail after selected call post =>
    cases Option.some.inj retained
    exact ⟨middle, selected.ready_provenance.1⟩

theorem Reached.completed_unique {source : owned.continuation.Captured} {checked : Checked source}
    {bit : Bool} {before firstAfter secondAfter : desc.Store} {origin : Claim} {frame : List Claim}
    {first second : Cut source}
    (firstReached : Reached checked bit before origin frame first firstAfter)
    (secondReached : Reached checked bit before origin frame second secondAfter)
    (firstExecution secondExecution : vave.continuation.Execution)
    (firstComplete : first.completed = some firstExecution)
    (secondComplete : second.completed = some secondExecution) :
    firstExecution = secondExecution ∧ firstAfter = secondAfter := by
  have actual := (firstReached.completed_runs firstExecution firstComplete).symm.trans
    (secondReached.completed_runs secondExecution secondComplete)
  exact Prod.mk.inj (Result.ok.inj actual)

/-- Completing a cut preserves the public retained-record getter, not only a logical projection. -/
theorem completed_record {source : owned.continuation.Captured} (checked : Checked source)
    (cut : Cut source) (execution : vave.continuation.Execution)
    (completed : cut.completed = some execution) :
    (do
      let retained ← vave.continuation.Execution.retained execution
      match retained with
      | none => ok none
      | some retained => do
        let value ← vave.continuation.Retained.record retained
        ok (some value)) = ok cut.record := by
  cases cut with
  | entry | rawReturned | ready => cases completed
  | firstReturned stop =>
    have same := Option.some.inj completed
    subst execution
    cases stop <;> rfl
  | tailReturned endpoint binding tail =>
    have same := Option.some.inj completed
    subst execution
    obtain ⟨retained, record⟩ := retained_record source endpoint checked.count binding tail
    simp [retained, record, Cut.record]

end Desc.Vave.ContinuationCuts

/-- info: 'Desc.Vave.ContinuationCuts.ProducerStop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.ProducerStop

/-- info: 'Desc.Vave.ContinuationCuts.ProducerStop.state' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.ProducerStop.state

/-- info: 'Desc.Vave.ContinuationCuts.Cut' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.Cut

/-- info: 'Desc.Vave.ContinuationCuts.Cut.completed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.Cut.completed

/-- info: 'Desc.Vave.ContinuationCuts.Cut.producer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.Cut.producer

/-- info: 'Desc.Vave.ContinuationCuts.Cut.record' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.Cut.record

/-- info: 'Desc.Vave.ContinuationCuts.Cut.argument' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.Cut.argument

/-- info: 'Desc.Vave.ContinuationCuts.Cut.firstOutcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.Cut.firstOutcome

/-- info: 'Desc.Vave.ContinuationCuts.Cut.current' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.Cut.current

/-- info: 'Desc.Vave.ContinuationCuts.Cut.events' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.Cut.events

/-- info: 'Desc.Vave.ContinuationCuts.Exports' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.Exports

/-- info: 'Desc.Vave.ContinuationCuts.Reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.Reached

/-- info: 'Desc.Vave.ContinuationCuts.Reached.raw_provenance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.Reached.raw_provenance

/-- info: 'Desc.Vave.ContinuationCuts.Reached.first_provenance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.Reached.first_provenance

/-- info: 'Desc.Vave.ContinuationCuts.completed_first' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.completed_first

/-- info: 'Desc.Vave.ContinuationCuts.Reached.ready_provenance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.Reached.ready_provenance

/-- info: 'Desc.Vave.ContinuationCuts.binding_bit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.binding_bit_eq

/-- info: 'Desc.Vave.ContinuationCuts.Reached.completed_derivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.Reached.completed_derivation

/-- info: 'Desc.Vave.ContinuationCuts.Reached.exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.Reached.exports

/-- info: 'Desc.Vave.ContinuationCuts.Reached.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.Reached.trace

/-- info: 'Desc.Vave.ContinuationCuts.derivation_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.derivation_runs

/-- info: 'Desc.Vave.ContinuationCuts.Reached.completed_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.Reached.completed_runs

/-- info: 'Desc.Vave.ContinuationCuts.Reached.prepared_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.Reached.prepared_runs

/-- info: 'Desc.Vave.ContinuationCuts.derivation_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.derivation_reached

/-- info: 'Desc.Vave.ContinuationCuts.run_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.run_complete

/-- info: 'Desc.Vave.ContinuationCuts.ready_interprets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.ready_interprets

/-- info: 'Desc.Vave.ContinuationCuts.tail_retains' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.tail_retains

/-- info: 'Desc.Vave.ContinuationCuts.fault_exports_no_owner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.fault_exports_no_owner

/-- info: 'Desc.Vave.ContinuationCuts.raw_has_no_selection' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.raw_has_no_selection

/-- info: 'Desc.Vave.ContinuationCuts.Reached.producer_provenance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.Reached.producer_provenance

/-- info: 'Desc.Vave.ContinuationCuts.Reached.completed_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.Reached.completed_unique

/-- info: 'Desc.Vave.ContinuationCuts.completed_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationCuts.completed_record
