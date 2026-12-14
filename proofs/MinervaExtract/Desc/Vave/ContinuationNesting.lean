import Desc.Vave.ContinuationCuts

/-! Two source sites share the selected middle call and retain both histories through the final outcome. -/

open Aeneas Aeneas.Std Result affectio vav_core

namespace Desc.Vave.ContinuationNesting

open Continuation ContinuationCuts

structure Frame (source : owned.continuation.Captured) where
  endpoint : vave.Endpoint
  binding : Record.Binding source.program.template source.program.consumer endpoint
    (alloc.vec.Vec.deref source.captures)

theorem Frame.record {source : owned.continuation.Captured} (checked : Continuation.Checked source)
    (frame : Frame source) :
    vave.continuation.Retained.record ⟨source, frame.endpoint⟩ = ok frame.binding.record := by
  simp only [vave.continuation.Retained.record, cursor_readout, bind_tc_ok]
  exact binding_eq source frame.endpoint checked.count frame.binding

structure Nested (outer inner : owned.continuation.Captured) where
  first : Frame outer
  current : Cut inner

def Nested.records {outer inner : owned.continuation.Captured} (nested : Nested outer inner) :
    record.Record vave.Endpoint × Option (record.Record vave.Endpoint) :=
  (nested.first.binding.record, nested.current.record)

def Nested.currentOwner {outer inner : owned.continuation.Captured} (nested : Nested outer inner) :
    Option Claim := nested.current.current (claim nested.first.endpoint)

def Nested.events {outer inner : owned.continuation.Captured} (nested : Nested outer inner) :
    List desc.Event := nested.first.endpoint.observation.trace.val ++ nested.current.events

def Nested.completed {outer inner : owned.continuation.Captured} (nested : Nested outer inner) :
    Option (vave.continuation.Retained × vave.continuation.Execution) :=
  nested.current.completed.map fun execution => (⟨outer, nested.first.endpoint⟩, execution)

/-- This splices two existing sites at one actual call; it adds no runtime source constructor. -/
inductive Reached {outer inner : owned.continuation.Captured}
    (outerChecked : Continuation.Checked outer) (innerChecked : Continuation.Checked inner)
    (bit : Bool) (before : desc.Store) (origin : Claim) (frame : List Claim) :
    Nested outer inner → desc.Store → Prop
  | descend (first : Frame outer) (middle : desc.Store) (current : Cut inner) (after : desc.Store)
      (produced : ContinuationCuts.Reached outerChecked bit before origin frame
        (.ready first.endpoint first.binding) middle)
      (outerIssued : first_captured_record outer = ok (outer.program.first, bit))
      (operation : inner.program.first = outer.program.«then»)
      (innerIssued : first_captured_record inner = ok (inner.program.first, first.binding.bit))
      (continued : ContinuationCuts.Reached innerChecked first.binding.bit middle
        (claim first.endpoint) frame current after) :
      Reached outerChecked innerChecked bit before origin frame ⟨first, current⟩ after

theorem Reached.exports {outer inner : owned.continuation.Captured}
    {outerChecked : Continuation.Checked outer} {innerChecked : Continuation.Checked inner}
    {bit : Bool} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {nested : Nested outer inner}
    (reached : Reached outerChecked innerChecked bit before origin frame nested after)
    (owns : Owns before (origin :: frame)) : Exports after origin frame nested.currentOwner := by
  cases reached with
  | descend first middle current after produced outerIssued operation innerIssued continued =>
    have firstOwns := produced.exports owns
    have currentOwns := continued.exports firstOwns.1
    cases selected : current.current (claim first.endpoint) with
    | none => simpa [Nested.currentOwner, Exports, selected] using currentOwns
    | some owner =>
      simp only [Exports, selected] at currentOwns
      simp only [Nested.currentOwner, Exports, selected]
      exact ⟨currentOwns.1, currentOwns.2.trans firstOwns.2⟩

theorem Reached.trace {outer inner : owned.continuation.Captured}
    {outerChecked : Continuation.Checked outer} {innerChecked : Continuation.Checked inner}
    {bit : Bool} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {nested : Nested outer inner}
    (reached : Reached outerChecked innerChecked bit before origin frame nested after) :
    after.trace.val = before.trace.val ++ nested.events := by
  cases reached with
  | descend first middle current after produced outerIssued operation innerIssued continued =>
    simpa [Nested.events, produced.trace, Cut.events, List.append_assoc] using continued.trace

/-- The second producer is the exact primitive and argument selected by the outer record. -/
theorem Reached.selected_producer {outer inner : owned.continuation.Captured}
    {outerChecked : Continuation.Checked outer} {innerChecked : Continuation.Checked inner}
    {bit : Bool} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {nested : Nested outer inner}
    (reached : Reached outerChecked innerChecked bit before origin frame nested after)
    (second : vave.Endpoint) (retained : nested.current.producer = some second) :
    ∃ middle secondAfter,
      desc.Store.run before (Source.request outer.program.first bit).program origin.handle (Slice.new Bool) =
        ok (.Ok (endpointOutcome nested.first.endpoint .Ok, some nested.first.endpoint.owner), middle) ∧
      vav.owned.continuation.Captured.select outer nested.first.endpoint (cursorReadout nested.first.endpoint) =
        ok nested.first.binding.bit ∧
      desc.Store.run middle (Source.request outer.program.«then» nested.first.binding.bit).program
        nested.first.endpoint.owner (Slice.new Bool) =
        ok (.Ok (endpointOutcome second .Ok, some second.owner), secondAfter) := by
  cases reached with
  | descend first middle current after produced outerIssued operation innerIssued continued =>
    obtain ⟨secondAfter, returned⟩ := continued.producer_provenance second retained
    obtain ⟨secondCall, secondPost⟩ := returned.raw_provenance
    rw [operation] at secondCall
    exact ⟨middle, secondAfter, produced.ready_provenance.1.raw_provenance.1,
      produced.ready_provenance.2, secondCall⟩

/-- The outer source covers the shared middle call, including immediate inner stops. -/
theorem Reached.outer_prefix {outer inner : owned.continuation.Captured}
    {outerChecked : Continuation.Checked outer} {innerChecked : Continuation.Checked inner}
    {bit : Bool} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {nested : Nested outer inner}
    (reached : Reached outerChecked innerChecked bit before origin frame nested after)
    (result : core.result.Result vave.Invocation desc.Refusal)
    (observed : nested.current.firstOutcome = some result) :
    ∃ prepared secondAfter, vave.continuation.Prepared.new outer = ok prepared ∧
      vave.continuation.Prepared.run prepared before origin.handle =
        ok (⟨outer, .Continued nested.first.endpoint result⟩, secondAfter) := by
  cases reached with
  | descend first middle current after produced outerIssued operation innerIssued continued =>
    obtain ⟨secondAfter, secondCall, secondPost⟩ := continued.first_provenance result observed
    rw [operation] at secondCall secondPost
    have finished : ContinuationCuts.Reached outerChecked bit before origin frame
        (.tailReturned first.endpoint first.binding result) secondAfter :=
      .tailReturned first.endpoint first.binding middle result secondAfter
        produced secondCall secondPost
    obtain ⟨prepared, preparedCall, run⟩ := finished.prepared_runs outerIssued _ rfl
    exact ⟨prepared, secondAfter, preparedCall, run⟩

/-- Completion uses the admitted inner preparation and the original producer owner. -/
theorem Reached.completed_runs {outer inner : owned.continuation.Captured}
    {outerChecked : Continuation.Checked outer} {innerChecked : Continuation.Checked inner}
    {bit : Bool} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {nested : Nested outer inner}
    (reached : Reached outerChecked innerChecked bit before origin frame nested after)
    (history : vave.continuation.Retained) (execution : vave.continuation.Execution)
    (completed : nested.completed = some (history, execution)) :
    ∃ middle prepared,
      history = ⟨outer, nested.first.endpoint⟩ ∧
      desc.Store.run before (Source.request outer.program.first bit).program origin.handle (Slice.new Bool) =
        ok (.Ok (endpointOutcome nested.first.endpoint .Ok, some nested.first.endpoint.owner), middle) ∧
      vave.continuation.Prepared.new inner = ok prepared ∧
      vave.continuation.Prepared.run prepared middle nested.first.endpoint.owner = ok (execution, after) := by
  cases reached with
  | descend first middle current after produced outerIssued operation innerIssued continued =>
    cases innerComplete : current.completed with
    | none => simp [Nested.completed, innerComplete] at completed
    | some actual =>
      have same : (⟨outer, first.endpoint⟩, actual) = (history, execution) := by
        simpa [Nested.completed, innerComplete] using completed
      obtain ⟨historyEq, executionEq⟩ := Prod.mk.inj same
      subst execution
      obtain ⟨prepared, preparedCall, run⟩ := continued.prepared_runs innerIssued _ innerComplete
      exact ⟨middle, prepared, historyEq.symm, produced.ready_provenance.1.raw_provenance.1,
        preparedCall, run⟩

/-- Existing inner readiness constructs a completed nested run for every producer and tail outcome. -/
theorem run_complete {outer inner : owned.continuation.Captured}
    (outerChecked : Continuation.Checked outer) (innerChecked : Continuation.Checked inner)
    (bit : Bool) {before middle : desc.Store} {origin : Claim} {frame : List Claim}
    (first : Frame outer)
    (produced : ContinuationCuts.Reached outerChecked bit before origin frame
      (.ready first.endpoint first.binding) middle)
    (outerIssued : first_captured_record outer = ok (outer.program.first, bit))
    (operation : inner.program.first = outer.program.«then»)
    (ready : Continuation.Ready innerChecked first.binding.bit middle (claim first.endpoint) frame) :
    vave.continuation.Prepared.new inner = ok (Continuation.prepare inner first.binding.bit) ∧
      ∃ current execution after,
        vave.continuation.Prepared.run (Continuation.prepare inner first.binding.bit) middle
          first.endpoint.owner = ok (execution, after) ∧
        Reached outerChecked innerChecked bit before origin frame ⟨first, current⟩ after ∧
        (Nested.mk first current).completed = some (⟨outer, first.endpoint⟩, execution) := by
  obtain ⟨current, execution, after, run, continued, completed⟩ :=
    ContinuationCuts.run_complete innerChecked first.binding.bit ready
  refine ⟨Continuation.prepare_eq inner first.binding.bit ready.first,
    current, execution, after, run,
    .descend first middle current after produced outerIssued operation ready.first continued, ?_⟩
  simp [Nested.completed, completed]

theorem completed_records {outer inner : owned.continuation.Captured}
    (outerChecked : Continuation.Checked outer) (innerChecked : Continuation.Checked inner)
    (nested : Nested outer inner)
    (history : vave.continuation.Retained) (execution : vave.continuation.Execution)
    (completed : nested.completed = some (history, execution)) :
    vave.continuation.Retained.record history = ok nested.records.1 ∧
      (do
        let retained ← vave.continuation.Execution.retained execution
        match retained with
        | none => ok none
        | some retained => do
          let value ← vave.continuation.Retained.record retained
          ok (some value)) = ok nested.records.2 := by
  cases innerComplete : nested.current.completed with
  | none => simp [Nested.completed, innerComplete] at completed
  | some actual =>
    have same : (⟨outer, nested.first.endpoint⟩, actual) = (history, execution) := by
      simpa [Nested.completed, innerComplete] using completed
    obtain ⟨historyEq, executionEq⟩ := Prod.mk.inj same
    subst history execution
    exact ⟨nested.first.record outerChecked,
      ContinuationCuts.completed_record innerChecked nested.current actual innerComplete⟩

/-- One receipt connects both prepared runs to the same middle call and retained observations. -/
structure Completion {outer inner : owned.continuation.Captured} (bit : Bool)
    (before after : desc.Store) (origin : Claim) (frame : List Claim) (nested : Nested outer inner)
    (history : vave.continuation.Retained) (execution : vave.continuation.Execution) where
  middle : desc.Store
  prefixAfter : desc.Store
  firstOutcome : core.result.Result vave.Invocation desc.Refusal
  outerPrepared : vave.continuation.Prepared
  innerPrepared : vave.continuation.Prepared
  historyEq : history = ⟨outer, nested.first.endpoint⟩
  firstOutcomeEq : nested.current.firstOutcome = some firstOutcome
  outerPreparation : vave.continuation.Prepared.new outer = ok outerPrepared
  innerPreparation : vave.continuation.Prepared.new inner = ok innerPrepared
  firstCall : desc.Store.run before (Source.request outer.program.first bit).program origin.handle
    (Slice.new Bool) = ok (.Ok (endpointOutcome nested.first.endpoint .Ok,
      some nested.first.endpoint.owner), middle)
  selected : vav.owned.continuation.Captured.select outer nested.first.endpoint
    (cursorReadout nested.first.endpoint) = ok nested.first.binding.bit
  middleCall : desc.Store.run middle (Source.request outer.program.«then» nested.first.binding.bit).program
    nested.first.endpoint.owner (Slice.new Bool) = ok (invocationResultRaw firstOutcome, prefixAfter)
  outerRun : vave.continuation.Prepared.run outerPrepared before origin.handle =
    ok (⟨outer, .Continued nested.first.endpoint firstOutcome⟩, prefixAfter)
  innerRun : vave.continuation.Prepared.run innerPrepared middle nested.first.endpoint.owner =
    ok (execution, after)
  records : vave.continuation.Retained.record history = ok nested.records.1 ∧
    (do
      let retained ← vave.continuation.Execution.retained execution
      match retained with
      | none => ok none
      | some retained => do
        let value ← vave.continuation.Retained.record retained
        ok (some value)) = ok nested.records.2
  exports : Exports after origin frame nested.currentOwner
  trace : after.trace.val = before.trace.val ++ nested.events

theorem Reached.completed_contract {outer inner : owned.continuation.Captured}
    {outerChecked : Continuation.Checked outer} {innerChecked : Continuation.Checked inner}
    {bit : Bool} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    {nested : Nested outer inner}
    (reached : Reached outerChecked innerChecked bit before origin frame nested after)
    (owns : Owns before (origin :: frame))
    (history : vave.continuation.Retained) (execution : vave.continuation.Execution)
    (completed : nested.completed = some (history, execution)) :
    Nonempty (Completion bit before after origin frame nested history execution) := by
  have authority := reached.exports owns
  have trace := reached.trace
  have records := completed_records outerChecked innerChecked nested history execution completed
  cases reached with
  | descend first middle current after produced outerIssued operation innerIssued continued =>
    cases innerComplete : current.completed with
    | none => simp [Nested.completed, innerComplete] at completed
    | some actual =>
      have same : (⟨outer, first.endpoint⟩, actual) = (history, execution) := by
        simpa [Nested.completed, innerComplete] using completed
      obtain ⟨historyEq, executionEq⟩ := Prod.mk.inj same
      subst history execution
      obtain ⟨result, observed⟩ := completed_first current actual innerComplete
      obtain ⟨prefixAfter, middleCall, middlePost⟩ := continued.first_provenance result observed
      rw [operation] at middleCall middlePost
      have finished : ContinuationCuts.Reached outerChecked bit before origin frame
          (.tailReturned first.endpoint first.binding result) prefixAfter :=
        .tailReturned first.endpoint first.binding middle result prefixAfter produced middleCall middlePost
      exact ⟨{
        middle := middle
        prefixAfter := prefixAfter
        firstOutcome := result
        outerPrepared := Continuation.prepare outer bit
        innerPrepared := Continuation.prepare inner first.binding.bit
        historyEq := rfl
        firstOutcomeEq := observed
        outerPreparation := Continuation.prepare_eq outer bit outerIssued
        innerPreparation := Continuation.prepare_eq inner first.binding.bit innerIssued
        firstCall := produced.ready_provenance.1.raw_provenance.1
        selected := produced.ready_provenance.2
        middleCall := middleCall
        outerRun := finished.completed_runs _ rfl
        innerRun := continued.completed_runs actual innerComplete
        records := records
        exports := authority
        trace := trace
      }⟩

/-- A final fault retains both exact public records while exporting only the unaffected frame. -/
theorem Reached.fault_retains {outer inner : owned.continuation.Captured}
    {outerChecked : Continuation.Checked outer} {innerChecked : Continuation.Checked inner}
    {bit : Bool} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    (first : Frame outer) (second : Frame inner) (observation : vave.Observation)
    (reached : Reached outerChecked innerChecked bit before origin frame
      ⟨first, .tailReturned second.endpoint second.binding (.Ok (.Faulted observation))⟩ after)
    (owns : Owns before (origin :: frame)) :
    Owns after frame ∧
      after.trace.val = before.trace.val ++ first.endpoint.observation.trace.val ++
        second.endpoint.observation.trace.val ++ observation.trace.val ∧
      vave.continuation.Retained.record ⟨outer, first.endpoint⟩ = ok first.binding.record ∧
      vave.continuation.Execution.retained ⟨inner, .Continued second.endpoint (.Ok (.Faulted observation))⟩ =
        ok (some ⟨inner, second.endpoint⟩) ∧
      vave.continuation.Retained.record ⟨inner, second.endpoint⟩ = ok second.binding.record := by
  have authority := reached.exports owns
  have trace := reached.trace
  obtain ⟨retained, secondRecord⟩ := retained_record inner second.endpoint innerChecked.count
    second.binding (.Ok (.Faulted observation))
  refine ⟨authority, ?_, ?_, retained, secondRecord⟩
  · simpa [Nested.events, Cut.events, Continuation.events, invocationResultRaw,
      invocationRaw, faultOutcome, List.append_assoc] using trace
  · exact first.record outerChecked

end Desc.Vave.ContinuationNesting

/-- info: 'Desc.Vave.ContinuationNesting.Frame' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationNesting.Frame

/-- info: 'Desc.Vave.ContinuationNesting.Frame.record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationNesting.Frame.record

/-- info: 'Desc.Vave.ContinuationNesting.Nested' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationNesting.Nested

/-- info: 'Desc.Vave.ContinuationNesting.Nested.records' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationNesting.Nested.records

/-- info: 'Desc.Vave.ContinuationNesting.Nested.currentOwner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationNesting.Nested.currentOwner

/-- info: 'Desc.Vave.ContinuationNesting.Nested.events' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationNesting.Nested.events

/-- info: 'Desc.Vave.ContinuationNesting.Nested.completed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationNesting.Nested.completed

/-- info: 'Desc.Vave.ContinuationNesting.Reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationNesting.Reached

/-- info: 'Desc.Vave.ContinuationNesting.Reached.exports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationNesting.Reached.exports

/-- info: 'Desc.Vave.ContinuationNesting.Reached.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationNesting.Reached.trace

/-- info: 'Desc.Vave.ContinuationNesting.Reached.selected_producer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationNesting.Reached.selected_producer

/-- info: 'Desc.Vave.ContinuationNesting.Reached.outer_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationNesting.Reached.outer_prefix

/-- info: 'Desc.Vave.ContinuationNesting.Reached.completed_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationNesting.Reached.completed_runs

/-- info: 'Desc.Vave.ContinuationNesting.run_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationNesting.run_complete

/-- info: 'Desc.Vave.ContinuationNesting.completed_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationNesting.completed_records

/-- info: 'Desc.Vave.ContinuationNesting.Completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationNesting.Completion

/-- info: 'Desc.Vave.ContinuationNesting.Reached.completed_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationNesting.Reached.completed_contract

/-- info: 'Desc.Vave.ContinuationNesting.Reached.fault_retains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.ContinuationNesting.Reached.fault_retains
