import Desc.Vave.Caller
import Desc.Vave.ContinuationCuts
import ResultModel.StateRetained

/-! The whole dispatcher realizes retained sequencing over an explicit primitive interface. -/

open Aeneas Aeneas.Std Result affectio vav_core
open MinervaExtract.ResultModel
open Desc.Vave.ContinuationCuts (ProducerStop)

namespace Desc.Vave.Continuation.Compositional

abbrev Primitive := owned.Operation → Bool → desc.Store → desc.Handle →
  State.Computation vave.Invocation desc.Refusal desc.Store

def producer (owner : desc.Handle)
    (call : State.Computation vave.Invocation desc.Refusal desc.Store) :
    State.Computation vave.Endpoint ProducerStop desc.Store :=
  (do
    let (result, after) ← call
    let classified : core.result.Result vave.Endpoint ProducerStop := match result with
      | .Err reason => .Err (.notStarted reason owner)
      | .Ok (.Returned endpoint) => .Ok endpoint
      | .Ok (.Refused endpoint) => .Err (.refused endpoint)
      | .Ok (.Faulted observation) => .Err (.faulted observation)
    ok (classified, after) : Result _)

def observe (computation : State.Computation
    (Σ _ : vave.Endpoint, core.result.Result vave.Invocation desc.Refusal) ProducerStop desc.Store) :
    Result (vave.continuation.State × desc.Store) := do
  let (result, after) ← computation
  let state := match result with
    | .Err stop => stop.state
    | .Ok ⟨endpoint, tail⟩ => .Continued endpoint tail
  ok (state, after)

def execute (primitive : Primitive) (first : owned.Operation) (bit : Bool)
    (tail : owned.Operation) (select : vave.Endpoint → Bool)
    (before : desc.Store) (owner : desc.Handle) : Result (vave.continuation.State × desc.Store) :=
  observe (State.retain (producer owner (primitive first bit before owner))
    (fun endpoint middle => primitive tail (select endpoint) middle endpoint.owner))

def extracted : Primitive :=
  fun operation bit store owner => vave.invoke store (Source.primitive operation bit) owner

def selector {source : owned.continuation.Captured} (checked : Checked source)
    (endpoint : vave.Endpoint) : Bool :=
  checked.record.cases.eval
    ((checked.record.realized.checked.code.recordCode checked.record.entry).eval
      checked.values (cursorReadout endpoint))

theorem selector_eq {source : owned.continuation.Captured} (checked : Checked source)
    (endpoint : vave.Endpoint) : selector checked endpoint = (checked.binding endpoint).bit := rfl

theorem run_state_eq {source : owned.continuation.Captured} (checked : Checked source)
    (bit : Bool) (before : desc.Store) (owner : desc.Handle) :
    vave.continuation.Prepared.run_state (prepare source bit) before owner =
      execute extracted source.program.first bit source.program.«then» (selector checked) before owner := by
  unfold vave.continuation.Prepared.run_state execute
  simp only [prepare, extracted, cursor_readout]
  cases call : vave.invoke before (Source.primitive source.program.first bit) owner with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨result, middle⟩
    cases result with
    | Err reason => rfl
    | Ok invocation =>
      cases invocation with
      | Refused endpoint => rfl
      | Faulted observation => rfl
      | Returned endpoint =>
        cases selected : (checked.binding endpoint).bit <;>
          simp [producer, observe, State.retain, State.chain_return, selector_eq, selected,
            vave.Endpoint.impl.owner, bind_tc_ok, uncurry,
            selection_eq source endpoint checked.count (checked.binding endpoint)]

theorem run_eq {source : owned.continuation.Captured} (checked : Checked source)
    (bit : Bool) (before : desc.Store) (owner : desc.Handle) :
    vave.continuation.Prepared.run (prepare source bit) before owner =
      (do
        let (state, after) ← execute extracted source.program.first bit source.program.«then»
          (selector checked) before owner
        ok (⟨source, state⟩, after)) := by
  unfold vave.continuation.Prepared.run
  rw [run_state_eq checked]
  rfl

theorem caller_eq {request : vave.continuation.caller.Request}
    (formation : Caller.Formation request) (bit : Bool)
    (first : first_captured_record formation.source = ok (formation.source.program.first, bit))
    (slot : Option vave.continuation.Prepared) (before : desc.Store) (owner : desc.Handle) :
    vave.continuation.caller.run request slot before owner =
      (do
        let (state, after) ← execute extracted formation.source.program.first bit
          formation.source.program.«then» (selector formation.checked) before owner
        ok (.Ok ⟨formation.source, state⟩, some (prepare formation.source bit), after)) := by
  have consumerCall := formation.consumerCall
  have programCall := formation.programCall
  have captureCall := formation.captureCall
  change record.continuation.Continuation.new _ _ = _ at consumerCall
  change owned.continuation.Program.new _ _ _ _ _ = _ at programCall
  change owned.continuation.Program.capture _ _ = _ at captureCall
  simp only [vave.continuation.caller.run, vav.record.continuation.Continuation.new,
    vav.owned.continuation.Program.new, vav.owned.continuation.Program.capture,
    consumerCall, programCall, captureCall, prepare_eq formation.source bit first, bind_tc_ok,
    run_eq formation.checked]
  cases execute extracted formation.source.program.first bit formation.source.program.«then»
    (selector formation.checked) before owner with
  | fail _ => rfl
  | div => rfl
  | ok pair => rcases pair with ⟨state, after⟩; rfl

theorem inputs_realize {request : vave.continuation.caller.Request} (inputs : Caller.Inputs request) :
    ∃ formation : Caller.Formation request, ∃ bit, ∀ slot before owner,
      vave.continuation.caller.run request slot before owner =
        (do
          let (state, after) ← execute extracted formation.source.program.first bit
            formation.source.program.«then» (selector formation.checked) before owner
          ok (.Ok ⟨formation.source, state⟩, some (prepare formation.source bit), after)) := by
  obtain ⟨formation, _⟩ := inputs.construct
  obtain ⟨bit, first⟩ := Vav.OwnedContinuation.first_total formation.source
    formation.checked.scope formation.checked.count
  exact ⟨formation, bit, caller_eq formation bit first⟩

end Desc.Vave.Continuation.Compositional

/-- info: 'Desc.Vave.Continuation.Compositional.Primitive' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Compositional.Primitive

/-- info: 'Desc.Vave.Continuation.Compositional.producer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Compositional.producer

/-- info: 'Desc.Vave.Continuation.Compositional.observe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Compositional.observe

/-- info: 'Desc.Vave.Continuation.Compositional.execute' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Compositional.execute

/-- info: 'Desc.Vave.Continuation.Compositional.extracted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Compositional.extracted

/-- info: 'Desc.Vave.Continuation.Compositional.selector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Compositional.selector

/-- info: 'Desc.Vave.Continuation.Compositional.selector_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Compositional.selector_eq

/-- info: 'Desc.Vave.Continuation.Compositional.run_state_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Compositional.run_state_eq

/-- info: 'Desc.Vave.Continuation.Compositional.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Compositional.run_eq

/-- info: 'Desc.Vave.Continuation.Compositional.caller_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Compositional.caller_eq

/-- info: 'Desc.Vave.Continuation.Compositional.inputs_realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Compositional.inputs_realize
