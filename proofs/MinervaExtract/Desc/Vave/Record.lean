import Desc.Vave.Support
import Vav.RecordContinuation

/-! Actual endpoint binding supplies a finite selection; renewed authority supplies execution. -/

open Aeneas Aeneas.Std Result affectio vav_core
open MinervaExtract.ResultModel

namespace Desc.Vave.Record

open Vav.Indexed Vav.Observation RunResult DependentResult

structure Checked (program : record.Program) (owner : record.continuation.Continuation) where
  declaration : assignment.Declaration
  view : declaration_quoted_assignment program.assignment = ok declaration
  scope : Fin 9
  realized : Vav.AssignmentRealization.Realizes program.assignment.condition.source.body scope declaration
  entry : Entry (declaration.«parameters».val + 1)
  body : Vav.RecordSource.Checked program.body entry
  cases : Vav.RecordContinuation.Cases
  selector : Vav.RecordContinuation.Realizes owner cases

structure Binding (program : record.Program) (owner : record.continuation.Continuation)
    (endpoint : vave.Endpoint) (captures : Slice Bool) where
  record : record.Record vave.Endpoint
  bit : Bool
  bound : vave.Endpoint.bind_cursor_record endpoint program captures = ok (.Ok record)
  selected : apply_record_continuation owner record = ok bit

theorem bind_eq (endpoint : vave.Endpoint) (program : record.Program) (captures : Slice Bool) :
    vave.Endpoint.bind_cursor_record endpoint program captures =
      bind_record program endpoint (cursorReadout endpoint) captures := by
  simp only [vave.Endpoint.bind_cursor_record, cursor_readout, bind_tc_ok,
    vav.record.Program.bind, bind_record]

def Checked.bind {program : record.Program} {owner : record.continuation.Continuation}
    (checked : Checked program owner) (endpoint : vave.Endpoint)
    (values : Env checked.declaration.«parameters».val) (captures : Slice Bool)
    (agree : Vav.Evaluation.Captures values captures) : Binding program owner endpoint captures := by
  let label := Vav.Indexed.eval checked.realized.checked.code.condition (cursorReadout endpoint, values)
  let result : record.Record vave.Endpoint := ⟨endpoint, program.body, captures, label,
    if label then checked.declaration.lengths.when_true else checked.declaration.lengths.when_false⟩
  have returned : bind_record program endpoint (cursorReadout endpoint) captures = ok (.Ok result) :=
    Vav.RecordBinding.bind_return program checked.declaration checked.view checked.realized
      endpoint (cursorReadout endpoint) values captures agree
  exact ⟨result, checked.cases.eval
    ((checked.realized.checked.code.recordCode checked.entry).eval values (cursorReadout endpoint)),
    (bind_eq endpoint program captures).trans returned,
    Vav.RecordContinuation.bind_apply owner checked.cases checked.selector program checked.declaration
      checked.view checked.realized checked.entry checked.body endpoint (cursorReadout endpoint)
      values captures agree result returned⟩

theorem binding_interprets {program : record.Program} {owner : record.continuation.Continuation}
    (checked : Checked program owner) (endpoint : vave.Endpoint)
    (values : Env checked.declaration.«parameters».val) (captures : Slice Bool)
    (agree : Vav.Evaluation.Captures values captures) (binding : Binding program owner endpoint captures) :
    let expected := (checked.realized.checked.code.recordCode checked.entry).eval values (cursorReadout endpoint)
    binding.bit = checked.cases.eval expected ∧
      binding.record.label = Vav.Indexed.eval checked.realized.checked.code.condition
        (cursorReadout endpoint, values) ∧ binding.record.witness = endpoint ∧
      binding.record.length.val = expected.1 ∧
      ∀ index : Usize, get_record binding.record index =
        if h : index.val < expected.1 then ok (some (expected.2 ⟨index.val, h⟩)) else ok none := by
  have returned := (bind_eq endpoint program captures).symm.trans binding.bound
  have selected := Vav.RecordContinuation.bind_apply owner checked.cases checked.selector program
    checked.declaration checked.view checked.realized checked.entry checked.body endpoint
    (cursorReadout endpoint) values captures agree binding.record returned
  rw [binding.selected] at selected
  have bound := Vav.RecordBinding.bind_return program checked.declaration checked.view
    checked.realized endpoint (cursorReadout endpoint) values captures agree
  rw [returned] at bound
  have label := congrArg record.Record.label (core.result.Result.Ok.inj (Result.ok.inj bound))
  exact ⟨Result.ok.inj selected, label, Vav.RecordBinding.bind_get program checked.declaration checked.view
    checked.realized checked.entry checked.body endpoint (cursorReadout endpoint) values captures
    agree binding.record returned⟩

structure Ready {program : record.Program} {owner : record.continuation.Continuation}
    {endpoint : vave.Endpoint} {captures : Slice Bool} (binding : Binding program owner endpoint captures)
    (operation : owned.Operation) (before : desc.Store) (frame : List Claim) : Prop where
  owns : Owns before (claim endpoint :: frame)
  room : StoreRunRoom before (Source.request operation binding.bit).program endpoint.state

theorem Ready.judgment {program : record.Program} {owner : record.continuation.Continuation}
    {endpoint : vave.Endpoint} {captures : Slice Bool} {binding : Binding program owner endpoint captures}
    {operation : owned.Operation} {before : desc.Store} {frame : List Claim}
    (ready : Ready binding operation before frame) :
    RunJudgment (Source.request operation binding.bit).program (Source.request operation binding.bit).env
      (claim endpoint) frame before
      (desc.Store.run before (Source.request operation binding.bit).program endpoint.owner
        (Source.request operation binding.bit).env) :=
  ready.owns.run_judgment _ _ (admitted_scoped (Source.request operation binding.bit).admitted) ready.room

/-- Retain the bound producer beside every continuation outcome, including protocol stops. -/
def execute {program : record.Program} {owner : record.continuation.Continuation}
    {producer : Request} {initial : desc.State} (support : Supported producer initial)
    {captures : Slice Bool} (binding : Binding program owner support.endpoint captures)
    (operation : owned.Operation) {before : desc.Store} {frame : List Claim}
    (ready : Ready binding operation before frame) :
    Binding program owner support.endpoint captures × Computation (Sigma Source.Cursor) :=
  ⟨binding, interpret ready.judgment
    (SourceDependent.cursorRule (Source.request operation binding.bit) support.endpoint.state)⟩

theorem execute_erases {program : record.Program} {owner : record.continuation.Continuation}
    {producer : Request} {initial : desc.State} (support : Supported producer initial)
    {captures : Slice Bool} (binding : Binding program owner support.endpoint captures)
    (operation : owned.Operation) {before : desc.Store} {frame : List Claim}
    (ready : Ready binding operation before frame) :
    (execute support binding operation ready).1 = binding ∧
      restore (State.mapValue Sigma.fst (execute support binding operation ready).2) =
        desc.Store.run before (Source.request operation binding.bit).program support.endpoint.owner
          (Source.request operation binding.bit).env :=
  ⟨rfl, interpret_erases ready.judgment _⟩

theorem execute_return {program : record.Program} {owner : record.continuation.Continuation}
    {producer : Request} {initial : desc.State} (support : Supported producer initial)
    {captures : Slice Bool} (binding : Binding program owner support.endpoint captures)
    (operation : owned.Operation) {before after : desc.Store} {frame : List Claim}
    (ready : Ready binding operation before frame) (packet : Sigma Source.Cursor)
    (returned : (execute support binding operation ready).2 = ok (.Ok packet, after)) :
    Owns after (packet.1.claim :: frame) ∧
      resourceId packet.1.claim.handle = resourceId support.endpoint.owner ∧
      RunState (Source.request operation binding.bit).program (Source.request operation binding.bit).env
        support.endpoint.state packet.1.outcome packet.1.claim.state ∧
      after.trace.val = before.trace.val ++ packet.1.outcome.trace.val := by
  have post := interpret_post ready.judgment
    (SourceDependent.cursorRule (Source.request operation binding.bit) support.endpoint.state) returned
  exact ⟨(post.returned_owns packet.1.returned).1, (post.returned_owns packet.1.returned).2,
    post.returned_state packet.1.returned, post.trace⟩

theorem execute_total {program : record.Program} {owner : record.continuation.Continuation}
    {producer : Request} {initial : desc.State} (support : Supported producer initial)
    {captures : Slice Bool} (binding : Binding program owner support.endpoint captures)
    (operation : owned.Operation) {before : desc.Store} {frame : List Claim}
    (ready : Ready binding operation before frame) :
    ∃ result after events,
      execute support binding operation ready = (binding, ok (result, after)) ∧
      Owns after frame ∧ after.trace.val = before.trace.val ++ events := by
  obtain ⟨raw, after, events, call, owns, trace⟩ := ready.judgment.observation ready.owns.tail
  have erased := (execute_erases support binding operation ready).2
  rw [call] at erased
  cases actual : (execute support binding operation ready).2 with
  | fail error => rw [actual] at erased; cases erased
  | div => rw [actual] at erased; cases erased
  | ok pair =>
    rcases pair with ⟨result, final⟩
    have same : final = after := by
      rw [actual] at erased
      cases result with
      | Ok packet => exact congrArg Prod.snd (Result.ok.inj erased)
      | Err stop => cases stop <;> exact congrArg Prod.snd (Result.ok.inj erased)
    subst final
    exact ⟨result, after, events, Prod.ext rfl actual, owns, trace⟩

theorem Ready.ofBounds {program : record.Program} {owner : record.continuation.Continuation}
    {endpoint : vave.Endpoint} {captures : Slice Bool} (binding : Binding program owner endpoint captures)
    (operation : owned.Operation) {before : desc.Store} {frame : List Claim}
    (owns : Owns before (claim endpoint :: frame))
    (prefixRoom : endpoint.state.prefix.val.length + 1 ≤ Usize.max)
    (traceRoom : before.trace.val.length + 2 ≤ Usize.max) : Ready binding operation before frame := by
  refine ⟨owns, ?_, ?_⟩
  · simpa [Source.request, Source.primitive] using prefixRoom
  · simpa [Source.request, Source.primitive] using traceRoom

theorem execute_stop {program : record.Program} {owner : record.continuation.Continuation}
    {producer : Request} {initial : desc.State} (support : Supported producer initial)
    {captures : Slice Bool} (binding : Binding program owner support.endpoint captures)
    (operation : owned.Operation) {before after : desc.Store} {frame : List Claim}
    (ready : Ready binding operation before frame) (stop : Stop)
    (stopped : (execute support binding operation ready).2 = ok (.Err stop, after)) :
    match stop with
    | .startup _ => after = before ∧ Owns after (claim support.endpoint :: frame)
    | .protocol outcome renewed _ =>
      RunPost (Source.request operation binding.bit).program (Source.request operation binding.bit).env
        (claim support.endpoint) frame before after outcome renewed := by
  have erased := (execute_erases support binding operation ready).2
  rw [stopped] at erased
  have judgment := ready.judgment
  cases stop with
  | startup reason =>
    change (ok (.Err reason, after) : RunComputation) = _ at erased
    rw [← erased] at judgment
    exact ⟨judgment, judgment.symm ▸ ready.owns⟩
  | protocol outcome renewed tag =>
    change (ok (.Ok (outcome, renewed), after) : RunComputation) = _ at erased
    rw [← erased] at judgment
    exact judgment

/-- The continuation uses the existing extracted invocation, including all classified stops. -/
theorem execute_invocation {program : record.Program} {owner : record.continuation.Continuation}
    {producer : Request} {initial : desc.State} (support : Supported producer initial)
    {captures : Slice Bool} (binding : Binding program owner support.endpoint captures)
    (operation : owned.Operation) {before : desc.Store} {frame : List Claim}
    (ready : Ready binding operation before frame) :
    ∃ result after,
      vave.invoke before (Source.request operation binding.bit).program support.endpoint.owner =
        ok (result, after) ∧
      restore (State.mapValue Sigma.fst (execute support binding operation ready).2) =
        ok (invocationResultRaw result, after) := by
  obtain ⟨result, after, invoked, raw, _⟩ := invoke_spec ready.judgment
  exact ⟨result, after, invoked, ((execute_erases support binding operation ready).2).trans raw⟩

/-- Actual producer success supplies the support and renewed ownership needed for the tail. -/
theorem continue_actual_return {program : record.Program} {owner : record.continuation.Continuation}
    (checked : Checked program owner) (producer : Request) {origin : Claim}
    {before middle : desc.Store} {frame : List Claim}
    (judgment : RunJudgment producer.program producer.env origin frame before
      (desc.Store.run before producer.program origin.handle producer.env))
    (endpoint : vave.Endpoint)
    (returned : desc.Store.run before producer.program origin.handle producer.env =
      ok (.Ok (endpointOutcome endpoint .Ok, some endpoint.owner), middle))
    (values : Env checked.declaration.«parameters».val) (captures : Slice Bool)
    (agree : Vav.Evaluation.Captures values captures) (operation : owned.Operation)
    (prefixRoom : endpoint.state.prefix.val.length + 1 ≤ Usize.max)
    (traceRoom : middle.trace.val.length + 2 ≤ Usize.max) :
    ∃ support : Supported producer origin.state,
      ∃ binding : Binding program owner support.endpoint captures,
        ∃ ready : Ready binding operation middle frame,
          support.endpoint = endpoint ∧ binding.record.witness = endpoint ∧
          ∃ result after events,
            execute support binding operation ready = (binding, ok (result, after)) ∧
            Owns after frame ∧
            after.trace.val = before.trace.val ++ endpoint.observation.trace.val ++ events := by
  rw [returned] at judgment
  have post : RunPost producer.program producer.env origin frame before middle
      (endpointOutcome endpoint .Ok) (some endpoint.owner) := judgment
  let support : Supported producer origin.state := ⟨endpoint, post.returned_state (Vave.returned endpoint .Ok)⟩
  let binding := checked.bind endpoint values captures agree
  have ready : Ready binding operation middle frame := Ready.ofBounds binding operation
    (post.returned_owns (Vave.returned endpoint .Ok)).1 prefixRoom traceRoom
  have interpreted := binding_interprets checked endpoint values captures agree binding
  obtain ⟨result, after, events, call, owns, trace⟩ := execute_total support binding operation ready
  exact ⟨support, binding, ready, rfl, interpreted.2.2.1, result, after, events, call, owns,
    trace.trans (congrArg (· ++ events) post.trace)⟩

open CategoryTheory MinervaOrder.FutureEvidence

/-- The concrete snapshot carrier discharges the natural-readout premise of native records. -/
theorem binding_snapshot {C : Type} [Category.{0} C]
    {program : record.Program} {owner : record.continuation.Continuation}
    (checked : Checked program owner) (world : C)
    (behavior : Behavior ((Functor.const C).obj vave.Endpoint) world)
    (witness : (Assignment.support ((Functor.const C).obj vave.Endpoint)).obj ⟨world, behavior⟩)
    (values : Env checked.declaration.«parameters».val) (captures : Slice Bool)
    (agree : Vav.Evaluation.Captures values captures)
    (binding : Binding program owner witness.val captures) :
    let code := checked.realized.checked.code.recordCode checked.entry
    let native := code.record snapshotReadout values behavior witness
    let length := Assignment.lookup ((code.descriptor.uniform snapshotReadout).app behavior ⟨values⟩) witness
    binding.record.label = Vav.Indexed.eval checked.realized.checked.code.condition
      ((snapshotReadout.app world witness.val).down, values) ∧
      binding.record.witness = native.1.val ∧ binding.record.length.val = length ∧
      ∀ index : Usize, get_record binding.record index =
        if h : index.val < length then ok (some (native.2 ⟨index.val, h⟩).down) else ok none :=
  (binding_interprets checked witness.val values captures agree binding).2

end Desc.Vave.Record

/-- info: 'Desc.Vave.Record.Checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Record.Checked

/-- info: 'Desc.Vave.Record.Binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Record.Binding

/-- info: 'Desc.Vave.Record.bind_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Record.bind_eq

/-- info: 'Desc.Vave.Record.Checked.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Record.Checked.bind

/-- info: 'Desc.Vave.Record.binding_interprets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Record.binding_interprets

/-- info: 'Desc.Vave.Record.Ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Record.Ready

/-- info: 'Desc.Vave.Record.Ready.judgment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Record.Ready.judgment

/-- info: 'Desc.Vave.Record.execute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Record.execute

/-- info: 'Desc.Vave.Record.execute_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Record.execute_erases

/-- info: 'Desc.Vave.Record.execute_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Record.execute_return

/-- info: 'Desc.Vave.Record.execute_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Record.execute_total

/-- info: 'Desc.Vave.Record.Ready.ofBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Record.Ready.ofBounds

/-- info: 'Desc.Vave.Record.execute_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Record.execute_stop

/-- info: 'Desc.Vave.Record.execute_invocation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Record.execute_invocation

/-- info: 'Desc.Vave.Record.continue_actual_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Record.continue_actual_return

/-- info: 'Desc.Vave.Record.binding_snapshot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Record.binding_snapshot
