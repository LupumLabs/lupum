import Minerva.Verification.IssuedProjectionShareCover

/-! Operations of the reached Short dependent let and its finite caller view. -/

namespace Minerva.Verification.ShortLetReplay

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence
open Minerva.Experiments.FutureEvidence.GateSource
open Minerva.Experiments.FutureEvidence.ReceiptShareDischarge
  (Action Answer Cut Event Export Package Terminal Trace World)
open Minerva.Transition.ObservationCoding (Machine)
open Minerva.Verification.IssuedProjection
open Minerva.Verification.IssuedProjectionLifetime
open Minerva.Verification.IssuedProjectionShareCover
open Minerva.Verification.IssuedProjectionSpace (pendingAppendLiteral)
open Minerva.Verification.NestedLetReplay (Cursor)
open Minerva.Verification.ReceiptEndpointReplay
open Minerva.Verification.Vave.ReceiptIndexedBind
open Minerva.Verification.Vave.Sequence (Run.emitted)

variable {selection : Origin.Selection} {capture : Bool} {invocation : Nat}

def sourceProgram (run : ShortIssuedRun selection capture invocation) : ShortProgram :=
  ⟨selection, run.permit.slot.short, .last, capture⟩

def sourceOutput (run : ShortIssuedRun selection capture invocation) : Origin.Execution .record :=
  Origin.endpointExecution .last capture selection run.root.journal

/-- The next demand has its own ordinal. The historical read uses the earlier producer. -/
def pendingOrigin (run : ShortIssuedRun selection capture invocation) :
    Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Origin :=
  ⟨run.producer.anchor.invocation, run.native.paused.next.val⟩

theorem pendingOrigin_eq (run : ShortIssuedRun selection capture invocation) :
    pendingOrigin run = ⟨invocation, 1⟩ := by
  have next : run.native.paused.next.val = 1 := run.permit.pending.ordinal
  unfold pendingOrigin
  rw [next]
  rfl

theorem pending_literal (run : ShortIssuedRun selection capture invocation) :
    pendingAppendLiteral run.native.paused = ok (some (!capture)) := by
  rw [pendingAppendLiteral, run.native.stillPending, bind_tc_ok]
  rfl

/-- The finite cut carries the actual pending literal and the historical scalar
readable from it. The surrounding ledger and frame supply their own roots. -/
def pendingCut (run : ShortIssuedRun selection capture invocation) (saved : List Export)
    (frame : List Package) : Option Cut :=
  (shortPendingOperand run).map fun operand =>
    { copiedCut (issuedOrigin run) (!operand) frame with
      pending := some ⟨Package.copied (pendingOrigin run) operand, []⟩
      saved := saved }

def enteredCut (run : ShortIssuedRun selection capture invocation) (saved : List Export)
    (frame : List Package) : Option Cut :=
  (copiedCutFromPending run frame).map fun cut => { cut with saved := saved }

theorem pendingCut_eq (run : ShortIssuedRun selection capture invocation) (saved : List Export)
    (frame : List Package) :
    pendingCut run saved frame = some
      ⟨some ⟨Package.copied ⟨invocation, 1⟩ (!capture), []⟩, saved,
        Package.copied (issuedOrigin run) capture :: frame⟩ := by
  simp [pendingCut, copiedCut, pending_operand_eq run, pendingOrigin_eq run]

theorem enteredCut_eq (run : ShortIssuedRun selection capture invocation) (saved : List Export)
    (frame : List Package) :
    enteredCut run saved frame = some
      ⟨none, saved, Package.copied (issuedOrigin run) capture :: frame⟩ := by
  simp [enteredCut, copiedCutFromPending, copiedCut, pending_operand_eq run]

/-- This fixture's returning refusals deliver no new reply. The earlier ledger
stays accessible on every refusal and across entry. -/
theorem finite_deny (run : ShortIssuedRun selection capture invocation) (world : World)
    {saved : List Export} {frame : List Package} {before : Cut}
    (pending : pendingCut run saved frame = some before) :
    before.step world .deny = .ok (before, .denial none) := by
  rw [pendingCut_eq] at pending
  cases pending
  rfl

theorem finite_grant (run : ShortIssuedRun selection capture invocation) (world : World)
    {saved : List Export} {frame : List Package} {before after : Cut}
    (pending : pendingCut run saved frame = some before)
    (entered : enteredCut run saved frame = some after) :
    before.step world .grant = .ok (after, .commit (!capture)) := by
  rw [pendingCut_eq] at pending
  rw [enteredCut_eq] at entered
  cases pending
  cases entered
  rfl

/-- Reply-free retries and grant preserve the earlier ledger and frame for
the remaining finite caller actions. -/
theorem finite_retry_trace (run : ShortIssuedRun selection capture invocation) (world : World)
    {saved : List Export} {frame : List Package} {before after : Cut}
    (pending : pendingCut run saved frame = some before)
    (entered : enteredCut run saved frame = some after) (retries : Nat) (actions : List Action) :
    before.play world (List.replicate retries .deny ++ .grant :: actions) =
      let rest := after.play world actions
      ⟨List.replicate retries (.denial none) ++ .commit (!capture) :: rest.events, rest.terminal⟩ := by
  induction retries with
  | zero => simp [Cut.play, finite_grant run world pending entered]
  | succ retries ih => simp [List.replicate_succ, Cut.play, finite_deny run world pending, ih]

structure SourceOperations (run : ShortIssuedRun selection capture invocation) (retries : Nat) : Prop where
  sourceRun : run.root.code.run run.root.env run.root.journal = .ok (sourceOutput run)
  lexicalCut : (sourceProgram run).AtSourceCut run.root.journal (!capture)
    (sourceOutput run).result (sourceOutput run).finish (sourceOutput run).events
  returnsProducer : (sourceOutput run).result.value = Origin.borrowed run.producer
  reachedProducer : ShortProgram.ReceiptOrigin (sourceProgram run) run.native invocation
    (sourceOutput run).result.value (sourceOutput run).events
  distinctDemands : issuedOrigin run = ⟨invocation, 0⟩ ∧ pendingOrigin run = ⟨invocation, 1⟩
  selectedCall : ShortProgram.OperandAgreement (sourceProgram run) run.native (!capture)
  vacant : Journal.receipt run.native.paused.journal 1#usize = ok none
  exactRetries : resumeAfterDenials Examples.invoker Examples.small Examples.large retries
    run.native.paused run.native.middle () = ok (some
      (List.replicate retries (run.native.paused, run.native.middle, ()),
        (.Stopped run.native.execution, run.native.after, ())))
  completed : run.native.execution.stop = .Completed
  enteredReceipt : Journal.receipt run.native.execution.journal 1#usize = ok (some run.native.second)
  otherReceipt : run.native.value.witness ≠ run.native.second
  writes : run.native.middle.trace.val = [.Write 0#usize capture] ∧
    run.native.after.trace.val = [.Write 0#usize capture, .Write 0#usize (!capture)]

/-- A single authenticated dependent let supplies the selected append, both
receipt ordinals, all returning retries, and the consuming resume. The initial
prefix denial belongs to the producer's native resume, before these retries. -/
theorem actual_short_operations (run : ShortIssuedRun selection capture invocation) (retries : Nat) :
    SourceOperations run retries := by
  let source := sourceProgram run
  have sourceEval := Origin.endpointProgram_eval .last capture selection run.root.journal
  have operand : source.endpoint.select (Origin.borrowed run.producer) = !capture :=
    Origin.Endpoint.select_short .last run.producer run.permit.slot.short
  have sourceCut := source.atSourceCut sourceEval
  have selected := source.operand_agreement run.native run.root.journal
  change source.AtSourceCut run.root.journal (source.endpoint.select (Origin.borrowed run.producer))
    (sourceOutput run).result (sourceOutput run).finish (sourceOutput run).events at sourceCut
  rw [operand] at sourceCut
  change source.OperandAgreement run.native (source.endpoint.select (Origin.borrowed run.producer)) at selected
  rw [operand] at selected
  have origin := ShortProgram.receipt_origin (p := source) (invocation := invocation) run.native
    (Origin.endpointProgram_eval .last capture selection ⟨invocation, []⟩)
  refine ⟨sourceEval.run_ok, sourceCut, rfl, origin, ⟨rfl, pendingOrigin_eq run⟩,
    selected, (actual_short_handoff run).2.1,
    resumeAfterDenials_stable run.native.denied run.native.resumeRun.emitted retries,
    run.native.complete, run.native.order.2, ShortProgram.latest_is_not_origin (p := source) run.native,
    run.native.writes⟩

/-- Caller operations of the retained scalar adapter. Historical reads index
the record getter's declared tails. Pending reads require a live cursor. -/
inductive ClientAction where
  | deny
  | grant
  | historical (tail : Usize) (endpoint : Origin.Endpoint)
  | pendingOperand

/-- The pending operand is an input at the live cut. The entered decoder
receives the symbol retained by the cover update. -/
inductive ClientCut where
  | pending (operand : Bool)
  | entered (symbol : Bool)

def nativePending (run : ShortIssuedRun selection capture invocation) : Cursor Unit :=
  .live ⟨run.native.paused, run.native.middle, ()⟩

def nativeEntered (run : ShortIssuedRun selection capture invocation) : Cursor Unit :=
  .finished ⟨run.native.execution, run.native.after, ()⟩

private def answer {State : Type} (state : State) (value : Option Bool) :
    Except Terminal (State × Event) :=
  match value with
  | some value => .ok (state, .answer (.bit value))
  | none => .error .unavailable

def readNativeField (cut : Cursor Unit) (tail : Usize) (endpoint : Origin.Endpoint) :
    Result (Option Bool) := do
  let record ← match cut with
    | .live current => Residual.record_for_tail current.residual tail
    | .finished current => Execution.record_for_tail current.execution tail
  match record with
  | none => ok none
  | some value => get_record value (fieldIndex endpoint)

/-- Run the actual getters and consuming resumes under the fixture's two
ceilings. The live cursor is replaced with the actual returned cursor. -/
def nativeStep (cut : Cursor Unit) (action : ClientAction) :
    Result (Except Terminal (Cursor Unit × Event)) :=
  match action with
  | .historical tail endpoint => do
    let value ← readNativeField cut tail endpoint
    ok (answer cut value)
  | .pendingOperand =>
    match cut with
    | .live current => do
      let value ← pendingAppendLiteral current.residual
      ok (answer cut value)
    | .finished _ => ok (.error .unavailable)
  | .deny =>
    match cut with
    | .live current => do
      let (progress, store, provider) ← Residual.resume_with Examples.invoker
        current.residual current.store Examples.small current.provider
      match progress with
      | .Paused .PrefixLimit residual => ok (.ok (.live ⟨residual, store, provider⟩, .denial none))
      | _ => ok (.error .unavailable)
    | .finished _ => ok (.error .noPending)
  | .grant =>
    match cut with
    | .live current => do
      let operand ← pendingAppendLiteral current.residual
      let (progress, store, provider) ← Residual.resume_with Examples.invoker
        current.residual current.store Examples.large current.provider
      match progress, operand with
      | .Stopped execution, some operand =>
        match execution.stop with
        | .Completed => ok (.ok (.finished ⟨execution, store, provider⟩, .commit operand))
        | _ => ok (.error .unavailable)
      | _, _ => ok (.error .unavailable)
    | .finished _ => ok (.error .noPending)

def readFiniteField (cut : ClientCut) (tail : Usize) (endpoint : Origin.Endpoint) : Option Bool :=
  if tail.val = 0 then
    match cut with
    | .pending operand => handoffMachine.query (false, false) (some operand) endpoint
    | .entered symbol => handoffMachine.query (true, symbol) none endpoint
  else none

def finiteStep (cut : ClientCut) (action : ClientAction) : Except Terminal (ClientCut × Event) :=
  match cut, action with
  | _, .historical tail endpoint => answer cut (readFiniteField cut tail endpoint)
  | .pending operand, .pendingOperand => answer cut (some operand)
  | .entered _, .pendingOperand => .error .unavailable
  | .pending _, .deny => .ok (cut, .denial none)
  | .pending operand, .grant =>
    match handoffMachine.update (false, false) (some operand) with
    | some symbol => .ok (.entered symbol, .commit operand)
    | none => .error .unavailable
  | .entered _, _ => .error .noPending

/-- Only cursors of this one reached execution are admitted to the adapter. -/
inductive ClientCursor (run : ShortIssuedRun selection capture invocation) : Cursor Unit → ClientCut → Prop where
  | pending : ClientCursor run (nativePending run) (.pending (!capture))
  | entered : ClientCursor run (nativeEntered run) (.entered capture)

private theorem noOtherTail {prepared : Prepared}
    (source : prepared.source = Examples.source false capture true) (tail : Usize) (wrong : tail.val ≠ 0) :
    ¬ tail < alloc.vec.Vec.len prepared.source.program.source.tails := by
  rw [source]
  change ¬ tail.val < 1
  omega

private theorem read_native_agrees (run : ShortIssuedRun selection capture invocation)
    {native : Cursor Unit} {finite : ClientCut} (atCut : ClientCursor run native finite)
    (tail : Usize) (endpoint : Origin.Endpoint) :
    readNativeField native tail endpoint = ok (readFiniteField finite tail endpoint) := by
  by_cases zero : tail.val = 0
  · have exactTail : tail = 0#usize := UScalar.eq_of_val_eq zero
    subst tail
    have fields : get_record run.native.value (fieldIndex endpoint) = ok (some (endpoint.shortBit capture)) := by
      have read := (run.getter endpoint).2
      cases endpoint
      · simpa only [Origin.Endpoint.shortBit, run.projections.1] using read
      · simpa only [Origin.Endpoint.shortBit, run.projections.2.1] using read
    cases atCut with
    | pending =>
      simp only [nativePending, readNativeField, (run.getter endpoint).1, bind_tc_ok, fields]
      cases capture <;> cases endpoint <;> rfl
    | entered =>
      simp only [nativeEntered, readNativeField, run.native.readAfter, bind_tc_ok, fields]
      rfl
  · cases atCut with
    | pending =>
      have sameSource := congrArg Prepared.source run.native.cut.prepared_eq
      have inactive := noOtherTail (sameSource.trans run.native.startSource) tail zero
      simp [readNativeField, nativePending, readFiniteField, zero, Residual.record_for_tail,
        bound_record, vav.owned.sequence.Captured.tail, owned.sequence.Captured.tail, inactive,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    | entered =>
      have inactive := noOtherTail run.native.returnedSource tail zero
      simp [readNativeField, nativeEntered, readFiniteField, zero, Execution.record_for_tail,
        bound_record, vav.owned.sequence.Captured.tail, owned.sequence.Captured.tail, inactive,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]

def OperationAgreement (run : ShortIssuedRun selection capture invocation)
    (native : Except Terminal (Cursor Unit × Event)) (finite : Except Terminal (ClientCut × Event)) : Prop :=
  match native, finite with
  | .ok (next, event), .ok (projected, answer) => event = answer ∧ ClientCursor run next projected
  | .error terminal, .error projected => terminal = projected
  | _, _ => False

private theorem answer_agrees (run : ShortIssuedRun selection capture invocation)
    {native : Cursor Unit} {finite : ClientCut} (atCut : ClientCursor run native finite)
    (value : Option Bool) : OperationAgreement run (answer native value) (answer finite value) := by
  cases value
  · rfl
  · exact ⟨rfl, atCut⟩

/-- Each observed operation has the same result and, on success, reaches
related cursors. This also equates terminal errors on the declared vocabulary. -/
theorem client_operation_agrees (run : ShortIssuedRun selection capture invocation)
    {native : Cursor Unit} {finite : ClientCut} (atCut : ClientCursor run native finite)
    (action : ClientAction) :
    ∃ result, nativeStep native action = ok result ∧
      OperationAgreement run result (finiteStep finite action) := by
  cases action with
  | historical tail endpoint =>
    refine ⟨answer native (readFiniteField finite tail endpoint), ?_, ?_⟩
    · simp only [nativeStep, read_native_agrees run atCut tail endpoint, bind_tc_ok]
    · cases finite <;> exact answer_agrees run atCut _
  | pendingOperand =>
    cases atCut with
    | pending =>
      exact ⟨answer (nativePending run) (some (!capture)),
        by simp only [nativeStep, nativePending, pending_literal run, bind_tc_ok],
        answer_agrees run .pending _⟩
    | entered => exact ⟨_, rfl, rfl⟩
  | deny =>
    cases atCut with
    | pending =>
      refine ⟨.ok (nativePending run, .denial none), ?_, rfl, .pending⟩
      simp only [nativeStep, nativePending, run.native.denied, bind_tc_ok]
      rfl
    | entered => exact ⟨_, rfl, rfl⟩
  | grant =>
    cases atCut with
    | pending =>
      refine ⟨.ok (nativeEntered run, .commit (!capture)), ?_, ?_⟩
      · simp only [nativeStep, nativePending, nativeEntered, pending_literal run,
          run.native.resumeRun.emitted, bind_tc_ok]
        change (match run.native.execution.stop with
          | .Completed => ok (Except.ok (nativeEntered run, Event.commit (!capture)))
          | _ => ok (Except.error Terminal.unavailable)) = _
        rw [run.native.complete]
        rfl
      · have updated : handoffMachine.update (false, false) (some (!capture)) = some capture := by
          cases capture <;> rfl
        rw [finiteStep, updated]
        exact ⟨rfl, .entered⟩
    | entered => exact ⟨_, rfl, rfl⟩

def play {State : Type} (step : State → ClientAction → Result (Except Terminal (State × Event))) :
    State → List ClientAction → Result Trace
  | _, [] => ok ⟨[], .stopped⟩
  | current, action :: rest => do
    let next ← step current action
    match next with
    | .error terminal => ok ⟨[], terminal⟩
    | .ok (cut, event) => do
      let later ← play step cut rest
      ok ⟨event :: later.events, later.terminal⟩

/-- All finite caller scripts agree from either reached phase, including
interleaved reads, arbitrary retries and unavailable operations. -/
theorem client_trace_agrees (run : ShortIssuedRun selection capture invocation)
    {native : Cursor Unit} {finite : ClientCut} (atCut : ClientCursor run native finite)
    (actions : List ClientAction) :
    play nativeStep native actions = play (fun cut action => ok (finiteStep cut action)) finite actions := by
  induction actions generalizing native finite with
  | nil => rfl
  | cons action rest ih =>
    obtain ⟨result, stepped, agrees⟩ := client_operation_agrees run atCut action
    cases projected : finiteStep finite action with
    | error terminal =>
      rw [projected] at agrees
      cases result with
      | error actual =>
        change actual = terminal at agrees
        subst actual
        simp only [play, stepped, projected, bind_tc_ok]
      | ok actual => cases actual; cases agrees
    | ok projectedStep =>
      rw [projected] at agrees
      obtain ⟨next, event⟩ := projectedStep
      cases result with
      | error _ => cases agrees
      | ok actual =>
        obtain ⟨nativeNext, actualEvent⟩ := actual
        obtain ⟨rfl, related⟩ := agrees
        simp only [play, stepped, projected, bind_tc_ok, ih related]

/-- The admitted source produces one reached execution that realizes both the
dependent-let operations and every finite caller script. The initial finite
operand is extracted from the paused native program of that execution. -/
theorem closed_short_let_replay (selection : Origin.Selection) (short : selection.display = .short)
    (capture : Bool) (invocation retries : Nat) :
    ∃ (run : ShortIssuedRun selection capture invocation) (finite : ClientCut),
      SourceOperations run retries ∧ (shortPendingOperand run).map ClientCut.pending = some finite ∧
      ∀ actions, play nativeStep (nativePending run) actions =
        play (fun cut action => ok (finiteStep cut action)) finite actions := by
  obtain ⟨run⟩ := short_retry_projection selection short capture invocation
  exact ⟨run, .pending (!capture), actual_short_operations run retries,
    by rw [pending_operand_eq run]; rfl,
    client_trace_agrees run .pending⟩

/-- Retry inputs retain the constant code. Entry takes the last permitted
operand and retains one scalar that answers either historical endpoint without
pending side information. Both answers agree with the completed native getter. -/
theorem cover_retention (run : ShortIssuedRun selection capture invocation) (retries : Nat) :
    handoffMachine.run () (List.replicate retries (false, none)) = some false ∧
    handoffMachine.run ()
      (List.replicate retries (false, none) ++ [(false, shortPendingOperand run)]) = some capture ∧
    ∀ endpoint : Origin.Endpoint,
      handoffMachine.query (true, capture) none endpoint = some (run.view.read endpoint) ∧
      readNativeField (nativeEntered run) 0#usize endpoint = ok (some (run.view.read endpoint)) := by
  have stable : handoffMachine.advance false (List.replicate retries (false, none)) = some false := by
    induction retries with
    | zero => rfl
    | succ count ih =>
      have denied : handoffMachine.update (false, false) none = some false := rfl
      simpa only [List.replicate_succ, Machine.advance, denied, Option.bind_some] using ih
  have issued : handoffMachine.issue () = some false := rfl
  have covered := cover_answers_after_retries run retries
  refine ⟨?_, covered.1, ?_⟩
  · simpa only [Machine.run, issued, Option.bind_some] using stable
  · intro endpoint
    have actual := read_native_agrees run .entered 0#usize endpoint
    change readNativeField (nativeEntered run) 0#usize endpoint =
      ok (handoffMachine.query (true, capture) none endpoint) at actual
    have decoded : handoffMachine.query (true, capture) none endpoint = some (run.view.read endpoint) := by
      rw [covered.2 endpoint]
      cases endpoint
      · rw [run.projections.1]; rfl
      · rw [run.projections.2.1]; rfl
    exact ⟨decoded, actual.trans (congrArg ok decoded)⟩

end Minerva.Verification.ShortLetReplay

/-- info: 'Minerva.Verification.ShortLetReplay.pendingOrigin_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ShortLetReplay.pendingOrigin_eq

/-- info: 'Minerva.Verification.ShortLetReplay.pending_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ShortLetReplay.pending_literal

/-- info: 'Minerva.Verification.ShortLetReplay.pendingCut_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ShortLetReplay.pendingCut_eq

/-- info: 'Minerva.Verification.ShortLetReplay.enteredCut_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ShortLetReplay.enteredCut_eq

/-- info: 'Minerva.Verification.ShortLetReplay.finite_deny' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ShortLetReplay.finite_deny

/-- info: 'Minerva.Verification.ShortLetReplay.finite_grant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ShortLetReplay.finite_grant

/-- info: 'Minerva.Verification.ShortLetReplay.finite_retry_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ShortLetReplay.finite_retry_trace

/-- info: 'Minerva.Verification.ShortLetReplay.actual_short_operations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ShortLetReplay.actual_short_operations

/-- info: 'Minerva.Verification.ShortLetReplay.client_operation_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ShortLetReplay.client_operation_agrees

/-- info: 'Minerva.Verification.ShortLetReplay.client_trace_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ShortLetReplay.client_trace_agrees

/-- info: 'Minerva.Verification.ShortLetReplay.closed_short_let_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ShortLetReplay.closed_short_let_replay

/-- info: 'Minerva.Verification.ShortLetReplay.cover_retention' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ShortLetReplay.cover_retention
