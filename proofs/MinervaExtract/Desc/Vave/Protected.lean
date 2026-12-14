import Desc.PreparedFactory
import Desc.Vave.ContinuationCuts

open Aeneas Aeneas.Std Result affectio vav_core

namespace Desc.Vave.Protected

open vave.continuation.protected

/-- The callback uses the generated factory, commit, and exclusive-borrow writeback. -/
def factory {R E : Type} (reserve : desc.prepared.Reservation R E) : Invoker R E where
  invoke storage store program owner limits := do
    let (result, back, next) ← desc.prepared.prepared_factory_extraction_root
      reserve store program owner (Slice.new Bool) limits storage
    match result with
    | .Err error => ok (.Err error, next, back (.Err error))
    | .Ok prepared =>
      let (receipt, written) ← desc.prepared.Prepared.commit prepared
      ok (.Ok receipt, next, back (.Ok written))

theorem factory_error {R E : Type} (reserve : desc.prepared.Reservation R E)
    (store : desc.Store) (program : desc.Program) (owner : desc.Handle)
    (limits : desc.prepared.Limits) (storage next : R) (error : desc.prepared.PrepareError E)
    (back : core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store)
    (call : desc.prepared.prepared_factory_extraction_root reserve store program owner
      (Slice.new Bool) limits storage = ok (.Err error, back, next)) :
    (factory reserve).invoke storage store program owner limits = ok (.Err error, next, store) := by
  have unchanged := (Desc.Prepared.factory_error reserve store program owner (Slice.new Bool)
    limits storage next error back call).2
  simp [factory, call, unchanged]

theorem factory_success {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : Desc.Prepared.ReservationContents reserve) (store : desc.Store) (wf : Wf store)
    (request : Request) (owner : desc.Handle) (empty : request.env = Slice.new Bool)
    (limits : desc.prepared.Limits) (storage next : R) (prepared : desc.prepared.Prepared)
    (back : core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store)
    (call : desc.prepared.prepared_factory_extraction_root reserve store request.program owner
      request.env limits storage = ok (.Ok prepared, back, next)) :
    ∃ receipt after,
      (factory reserve).invoke storage store request.program owner limits =
        ok (.Ok receipt, next, after) ∧
      desc.Store.run store request.program owner request.env =
        ok (.Ok (receipt.outcome, receipt.owner), after) ∧
      receipt.retired_trace = store.trace ∧
      desc.Store.view after owner = ok (.Err .Stale) := by
  obtain ⟨before, same, ready, writeback⟩ :=
    Desc.Prepared.factory_ready reserve law store wf request owner limits storage next prepared back call
  refine ⟨Desc.Prepared.retained prepared ready.bounds, Desc.Prepared.committed prepared, ?_, ?_, ?_, ready.stale⟩
  · simp [factory, ← empty, call, Desc.Prepared.commit_eq prepared ready.bounds,
      writeback, Desc.Prepared.factoryWriteback]
  · rw [← same, ← ready.correspondence, Desc.Prepared.commit_eq prepared ready.bounds]
    rfl
  · simpa [Desc.Prepared.retained] using congrArg desc.Store.trace same

/-- Complete protocol observations, independent of the retained storage frame. -/
def Represents (receipt : desc.prepared.Receipt) (invocation : vave.Invocation) : Prop :=
  receipt.outcome = (invocationRaw invocation).1 ∧ receipt.owner = (invocationRaw invocation).2

def retainedInvocation (receipt : desc.prepared.Receipt) : vave.Invocation → Invocation
  | .Returned _ => .Returned ⟨receipt⟩
  | .Refused _ => .Refused ⟨receipt⟩
  | .Faulted _ => .Faulted receipt

theorem classify_eq (receipt : desc.prepared.Receipt) (invocation : vave.Invocation)
    (rep : Represents receipt invocation) :
    classify receipt = ok (retainedInvocation receipt invocation) := by
  cases invocation <;> simp [classify, desc.prepared.Receipt.impl.outcome, rep.1,
    invocationRaw, endpointOutcome, faultOutcome, retainedInvocation]

theorem endpoint_owner (receipt : desc.prepared.Receipt) (endpoint : vave.Endpoint)
    (owner : receipt.owner = some endpoint.owner) :
    Endpoint.owner ⟨receipt⟩ = ok endpoint.owner := by
  simp [Endpoint.owner, desc.prepared.Receipt.impl.owner, owner]

theorem endpoint_state (receipt : desc.prepared.Receipt) (endpoint : vave.Endpoint)
    (state : receipt.outcome.resource = some endpoint.state) :
    Endpoint.state ⟨receipt⟩ = ok endpoint.state := by
  simp [Endpoint.state, desc.prepared.Receipt.impl.outcome, state]

theorem endpoint_readout (receipt : desc.prepared.Receipt) (endpoint : vave.Endpoint)
    (state : receipt.outcome.resource = some endpoint.state) :
    Endpoint.cursor_is_odd ⟨receipt⟩ = ok (cursorReadout endpoint) := by
  simpa only [Endpoint.cursor_is_odd, Endpoint.cursor, endpoint_state receipt endpoint state,
    bind_tc_ok, vave.Endpoint.cursor_is_odd, vave.Endpoint.cursor] using cursor_readout endpoint

def rewitness {W V : Type} (witness : V) (value : record.Record W) : record.Record V :=
  ⟨witness, value.body, value.captures, value.label, value.length⟩

theorem rewitness_get {W V : Type} (witness : V) (value : record.Record W) (index : Usize) :
    record.Record.get (rewitness witness value) index = record.Record.get value index := rfl

theorem rewitness_apply {W V : Type} (witness : V) (value : record.Record W)
    (consumer : record.continuation.Continuation) :
    record.continuation.Continuation.apply consumer (rewitness witness value) =
      record.continuation.Continuation.apply consumer value := rfl

theorem bind_rewitness {W V : Type} (source : owned.continuation.Captured)
    (old : W) (witness : V) (readout : Bool) (value : record.Record W)
    (bound : owned.continuation.Captured.bind source old readout = ok value) :
    owned.continuation.Captured.bind source witness readout = ok (rewitness witness value) := by
  simp only [owned.continuation.Captured.bind, record.Program.bind_captures,
    owned.continuation.Captured.tail_view, owned.continuation.TailView.new,
    owned.continuation.TailView.bind,
    assignment.Quotation.declaration, encoding.Quotation.checked_bytes,
    assignment.Declaration.impl.condition, encoding.CheckedBytes.impl.term,
    assignment.Declaration.impl.lengths, bind_tc_ok] at bound ⊢
  cases evaluation : term.Term.evaluate source.program.template.assignment.condition.term
      readout (alloc.vec.Vec.deref source.captures) with
  | fail error => simp [evaluation] at bound
  | div => simp [evaluation] at bound
  | ok label =>
    cases label <;> simp only [evaluation, bind_tc_ok] at bound ⊢ <;>
      cases bound <;> rfl

theorem retained_record (source : owned.continuation.Captured) (receipt : desc.prepared.Receipt)
    (endpoint : vave.Endpoint)
    (state : receipt.outcome.resource = some endpoint.state)
    (count : source.captures.val.length = source.program.template.assignment.«parameters».val)
    (binding : Record.Binding source.program.template source.program.consumer endpoint
      (alloc.vec.Vec.deref source.captures)) :
    Retained.record ⟨source, ⟨receipt⟩⟩ = ok (rewitness (Endpoint.mk receipt) binding.record) := by
  simp only [Retained.record, endpoint_readout receipt endpoint state, bind_tc_ok]
  exact bind_rewitness source endpoint (Endpoint.mk receipt) _ binding.record
    (Continuation.binding_eq source endpoint count binding)

theorem selection (source : owned.continuation.Captured) (receipt : desc.prepared.Receipt)
    (endpoint : vave.Endpoint)
    (count : source.captures.val.length = source.program.template.assignment.«parameters».val)
    (binding : Record.Binding source.program.template source.program.consumer endpoint
      (alloc.vec.Vec.deref source.captures)) :
    vav.owned.continuation.Captured.select source (Endpoint.mk receipt) (cursorReadout endpoint) =
      ok binding.bit := by
  apply Vav.OwnedContinuation.select_of_binding source (Endpoint.mk receipt) _
    (rewitness (Endpoint.mk receipt) binding.record) binding.bit
  · exact bind_rewitness source endpoint (Endpoint.mk receipt) _ binding.record
      (Continuation.binding_eq source endpoint count binding)
  · simpa only [apply_record_continuation, rewitness_apply] using binding.selected

theorem run_denied {I E : Type} (invoker : Invoker I E) (prepared : vave.continuation.Prepared)
    (store : desc.Store) (owner : desc.Handle) (limits : desc.prepared.Limits)
    (initial next : I) (error : desc.prepared.PrepareError E)
    (call : invoker.invoke initial store prepared.first owner limits = ok (.Err error, next, store)) :
    run invoker prepared store owner limits initial =
      ok (⟨prepared.source, .NotStarted error owner⟩, store, next) := by
  simp [run, run_state, call]

theorem run_stopped {I E : Type} (invoker : Invoker I E) (prepared : vave.continuation.Prepared)
    (before after : desc.Store) (owner : desc.Handle) (limits : desc.prepared.Limits)
    (initial next : I) (receipt : desc.prepared.Receipt) (invocation : vave.Invocation)
    (rep : Represents receipt invocation)
    (stopped : (∃ endpoint, invocation = .Refused endpoint) ∨
      (∃ observation, invocation = .Faulted observation))
    (call : invoker.invoke initial before prepared.first owner limits = ok (.Ok receipt, next, after)) :
    ∃ state, run invoker prepared before owner limits initial = ok (⟨prepared.source, state⟩, after, next) ∧
      Execution.retained ⟨prepared.source, state⟩ = ok none ∧
      Execution.stage ⟨prepared.source, state⟩ = ok .First := by
  rcases stopped with ⟨endpoint, rfl⟩ | ⟨observation, rfl⟩
  · exact ⟨.Refused ⟨receipt⟩, by simp [run, run_state, call, classify_eq _ _ rep, retainedInvocation], rfl, rfl⟩
  · exact ⟨.Faulted receipt, by simp [run, run_state, call, classify_eq _ _ rep, retainedInvocation], rfl, rfl⟩

def finish {E : Type} (first : desc.prepared.Receipt) :
    core.result.Result desc.prepared.Receipt (desc.prepared.PrepareError E) → State E
  | .Err error => .Continued ⟨first⟩ (.Err error)
  | .Ok receipt => .Continued ⟨first⟩ (.Ok (match receipt.outcome.tag with
      | .Ok => .Returned ⟨receipt⟩
      | .Refusal => .Refused ⟨receipt⟩
      | .Fault => .Faulted receipt))

theorem finish_retained {E : Type} (source : owned.continuation.Captured)
    (first : desc.prepared.Receipt)
    (tail : core.result.Result desc.prepared.Receipt (desc.prepared.PrepareError E)) :
    Execution.retained ⟨source, finish first tail⟩ = ok (some ⟨source, ⟨first⟩⟩) ∧
      Execution.stage ⟨source, finish first tail⟩ = ok .Then := by
  cases tail <;> exact ⟨rfl, rfl⟩

def terminal {E : Type} (receipt : desc.prepared.Receipt) : Outcome E :=
  match receipt.outcome.tag with
  | .Ok => .Returned ⟨receipt⟩
  | .Refusal => .Refused ⟨receipt⟩
  | .Fault => .Faulted receipt.outcome

theorem finish_result {E : Type} (source : owned.continuation.Captured)
    (first : desc.prepared.Receipt) (owner : desc.Handle) (current : first.owner = some owner)
    (tail : core.result.Result desc.prepared.Receipt (desc.prepared.PrepareError E)) :
    protected_result_extraction_root ⟨source, finish first tail⟩ =
      ok (some ⟨source, ⟨first⟩⟩, .Then,
        match tail with | .Err error => .NotStarted error owner | .Ok receipt => terminal receipt) := by
  cases tail with
  | Err error =>
    simp [protected_result_extraction_root, finish, Execution.retained, Execution.stage, Execution.outcome,
      Endpoint.owner, desc.prepared.Receipt.impl.owner, current]
  | Ok receipt =>
    cases tag : receipt.outcome.tag <;>
      simp [protected_result_extraction_root, finish, Execution.retained, Execution.stage, Execution.outcome,
        terminal, tag, desc.prepared.Receipt.impl.outcome]

theorem endpoint_result (receipt : desc.prepared.Receipt) (endpoint : vave.Endpoint)
    (state : receipt.outcome.resource = some endpoint.state)
    (owner : receipt.owner = some endpoint.owner) :
    protected_endpoint_extraction_root ⟨receipt⟩ =
      ok (endpoint.owner, endpoint.state, alloc.vec.Vec.len endpoint.state.prefix, receipt.outcome) := by
  simp [protected_endpoint_extraction_root, endpoint_owner receipt endpoint owner,
    endpoint_state receipt endpoint state, Endpoint.cursor, Endpoint.outcome,
    desc.prepared.Receipt.impl.outcome]

theorem record_result (source : owned.continuation.Captured) (checked : Continuation.Checked source)
    (receipt : desc.prepared.Receipt) (endpoint : vave.Endpoint)
    (state : receipt.outcome.resource = some endpoint.state) :
    protected_record_extraction_root ⟨source, ⟨receipt⟩⟩ =
      ok (rewitness (Endpoint.mk receipt) (checked.binding endpoint).record) :=
  retained_record source receipt endpoint state checked.count (checked.binding endpoint)

theorem run_continued {I E : Type} (invoker : Invoker I E)
    (source : owned.continuation.Captured) (bit : Bool)
    (count : source.captures.val.length = source.program.template.assignment.«parameters».val)
    (receipt : desc.prepared.Receipt) (endpoint : vave.Endpoint)
    (rep : Represents receipt (.Returned endpoint))
    (binding : Record.Binding source.program.template source.program.consumer endpoint
      (alloc.vec.Vec.deref source.captures))
    (before middle after : desc.Store) (owner : desc.Handle) (limits : desc.prepared.Limits)
    (initial second final : I)
    (tail : core.result.Result desc.prepared.Receipt (desc.prepared.PrepareError E))
    (firstCall : invoker.invoke initial before (Source.primitive source.program.first bit) owner limits =
      ok (.Ok receipt, second, middle))
    (tailCall : invoker.invoke second middle (Source.primitive source.program.«then» binding.bit)
      endpoint.owner limits = ok (tail, final, after)) :
    run invoker (Continuation.prepare source bit) before owner limits initial =
      ok (⟨source, finish receipt tail⟩, after, final) := by
  have state : receipt.outcome.resource = some endpoint.state := congrArg desc.Outcome.resource rep.1
  have own : receipt.owner = some endpoint.owner := rep.2
  simp only [run, run_state, Continuation.prepare, firstCall, bind_tc_ok, uncurry,
    classify_eq _ _ rep, retainedInvocation, endpoint_readout receipt endpoint state,
    selection source receipt endpoint count binding, endpoint_owner receipt endpoint own]
  cases selected : binding.bit <;> simp only [selected, Bool.false_eq_true,
    ↓reduceIte, bind_tc_ok] at tailCall ⊢ <;>
    simp only [tailCall, bind_tc_ok, uncurry] <;>
    cases tail with
    | Err error => rfl
    | Ok last =>
      cases tag : last.outcome.tag <;>
        simp [classify, desc.prepared.Receipt.impl.outcome, tag, finish]

theorem tail_denied {R E : Type} (reserve : desc.prepared.Reservation R E)
    (source : owned.continuation.Captured) (bit : Bool)
    (checked : Continuation.Checked source)
    (receipt : desc.prepared.Receipt) (endpoint : vave.Endpoint)
    (rep : Represents receipt (.Returned endpoint))
    (before middle : desc.Store) (owner : desc.Handle) (limits : desc.prepared.Limits)
    (initial second final : R) (error : desc.prepared.PrepareError E)
    (back : core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store)
    (firstCall : (factory reserve).invoke initial before
      (Source.primitive source.program.first bit) owner limits = ok (.Ok receipt, second, middle))
    (tailCall : desc.prepared.prepared_factory_extraction_root reserve middle
      (Source.primitive source.program.«then» (checked.binding endpoint).bit) endpoint.owner
      (Slice.new Bool) limits second = ok (.Err error, back, final)) :
    run (factory reserve) (Continuation.prepare source bit) before owner limits initial =
        ok (⟨source, .Continued ⟨receipt⟩ (.Err error)⟩, middle, final) ∧
      protected_result_extraction_root
        (Execution.mk source (.Continued ⟨receipt⟩ (.Err error))) =
        ok (some ⟨source, ⟨receipt⟩⟩, .Then, .NotStarted error endpoint.owner) ∧
      Retained.record ⟨source, ⟨receipt⟩⟩ =
        ok (rewitness (Endpoint.mk receipt) (checked.binding endpoint).record) := by
  have denial := factory_error reserve middle _ endpoint.owner limits second final error back tailCall
  refine ⟨run_continued (factory reserve) source bit checked.count receipt endpoint rep
    (checked.binding endpoint) before middle middle owner limits initial second final (.Err error)
    firstCall denial, ?_, ?_⟩
  · simp [protected_result_extraction_root, Execution.retained, Execution.stage, Execution.outcome,
      endpoint_owner receipt endpoint rep.2]
  · exact retained_record source receipt endpoint (congrArg desc.Outcome.resource rep.1)
      checked.count (checked.binding endpoint)

theorem retained_interpretation {E : Type} (source : owned.continuation.Captured)
    (checked : Continuation.Checked source) (receipt : desc.prepared.Receipt) (endpoint : vave.Endpoint)
    (rep : Represents receipt (.Returned endpoint))
    (tail : core.result.Result desc.prepared.Receipt (desc.prepared.PrepareError E)) :
    Execution.retained ⟨source, finish receipt tail⟩ = ok (some ⟨source, ⟨receipt⟩⟩) ∧
      Retained.record ⟨source, ⟨receipt⟩⟩ =
        ok (rewitness (Endpoint.mk receipt) (checked.binding endpoint).record) ∧
      (rewitness (Endpoint.mk receipt) (checked.binding endpoint).record).witness = ⟨receipt⟩ ∧
      (rewitness (Endpoint.mk receipt) (checked.binding endpoint).record).label =
        (checked.binding endpoint).record.label ∧
      (rewitness (Endpoint.mk receipt) (checked.binding endpoint).record).length =
        (checked.binding endpoint).record.length ∧
      ∀ index, record.Record.get (rewitness (Endpoint.mk receipt) (checked.binding endpoint).record) index =
        record.Record.get (checked.binding endpoint).record index := by
  exact ⟨(finish_retained source receipt tail).1,
    retained_record source receipt endpoint (congrArg desc.Outcome.resource rep.1)
      checked.count (checked.binding endpoint), rfl, rfl, rfl, fun _ => rfl⟩

end Desc.Vave.Protected

/-- info: 'Desc.Vave.Protected.factory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.factory

/-- info: 'Desc.Vave.Protected.factory_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.factory_error

/-- info: 'Desc.Vave.Protected.factory_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.factory_success

/-- info: 'Desc.Vave.Protected.Represents' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Represents

/-- info: 'Desc.Vave.Protected.retainedInvocation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.retainedInvocation

/-- info: 'Desc.Vave.Protected.classify_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.classify_eq

/-- info: 'Desc.Vave.Protected.endpoint_owner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.endpoint_owner

/-- info: 'Desc.Vave.Protected.endpoint_state' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.endpoint_state

/-- info: 'Desc.Vave.Protected.endpoint_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.endpoint_readout

/-- info: 'Desc.Vave.Protected.rewitness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.rewitness

/-- info: 'Desc.Vave.Protected.rewitness_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.rewitness_get

/-- info: 'Desc.Vave.Protected.rewitness_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.rewitness_apply

/-- info: 'Desc.Vave.Protected.bind_rewitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.bind_rewitness

/-- info: 'Desc.Vave.Protected.retained_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.retained_record

/-- info: 'Desc.Vave.Protected.selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.selection

/-- info: 'Desc.Vave.Protected.run_denied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.run_denied

/-- info: 'Desc.Vave.Protected.run_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.run_stopped

/-- info: 'Desc.Vave.Protected.finish' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.finish

/-- info: 'Desc.Vave.Protected.finish_retained' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.finish_retained

/-- info: 'Desc.Vave.Protected.terminal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.terminal

/-- info: 'Desc.Vave.Protected.finish_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.finish_result

/-- info: 'Desc.Vave.Protected.endpoint_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.endpoint_result

/-- info: 'Desc.Vave.Protected.record_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.record_result

/-- info: 'Desc.Vave.Protected.run_continued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.run_continued

/-- info: 'Desc.Vave.Protected.tail_denied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.tail_denied

/-- info: 'Desc.Vave.Protected.retained_interpretation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.retained_interpretation

/-- info: 'vave.continuation.protected.Endpoint.owner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.protected.Endpoint.owner

/-- info: 'vave.continuation.protected.Endpoint.state' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.protected.Endpoint.state

/-- info: 'vave.continuation.protected.Endpoint.cursor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.protected.Endpoint.cursor

/-- info: 'vave.continuation.protected.Endpoint.cursor_is_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.protected.Endpoint.cursor_is_odd

/-- info: 'vave.continuation.protected.Endpoint.outcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.protected.Endpoint.outcome

/-- info: 'vave.continuation.protected.classify' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.protected.classify

/-- info: 'vave.continuation.protected.run_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.protected.run_state

/-- info: 'vave.continuation.protected.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.protected.run

/-- info: 'vave.continuation.protected.Retained.record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.protected.Retained.record

/-- info: 'vave.continuation.protected.Execution.retained' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.protected.Execution.retained

/-- info: 'vave.continuation.protected.Execution.stage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.protected.Execution.stage

/-- info: 'vave.continuation.protected.Execution.outcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.protected.Execution.outcome

/-- info: 'vave.continuation.protected.protected_result_extraction_root' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.protected.protected_result_extraction_root

/-- info: 'vave.continuation.protected.protected_record_extraction_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.protected.protected_record_extraction_root

/-- info: 'vave.continuation.protected.protected_endpoint_extraction_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.protected.protected_endpoint_extraction_root

/-- info: 'vave.continuation.protected.Endpoint' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.protected.Endpoint

/-- info: 'vave.continuation.protected.Invocation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.protected.Invocation

/-- info: 'vave.continuation.protected.Invoker' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.protected.Invoker

/-- info: 'vave.continuation.protected.State' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.protected.State

/-- info: 'vave.continuation.protected.Execution' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.protected.Execution

/-- info: 'vave.continuation.protected.Retained' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.protected.Retained

/-- info: 'vave.continuation.protected.Outcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.protected.Outcome
