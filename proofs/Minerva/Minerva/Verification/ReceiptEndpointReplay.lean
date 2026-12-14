import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSourceOriginEndpoint
import Minerva.Verification.Vave.ReceiptIndexedBindExamples

/-! The pending append and the receipt retained by a lexical binding have
separate observations. A replay locates the producer by its actual native
call and journal ordinal. Source invocation names remain ghost labels. -/

namespace Minerva.Verification.ReceiptEndpointReplay

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence
open Minerva.Experiments.FutureEvidence.GateSource
open Minerva.Verification.Vave.ReceiptIndexedBind

/-- Each denied attempt supplies the residual, store and provider for the next
call. An unexpected result makes this observation unavailable. -/
def resumeAfterDenials {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (limited renewed : desc.prepared.Limits) (denials : Nat)
    (cut : Residual) (store : desc.Store) (provider : I) :
    Result (Option (List (Residual × desc.Store × I) × (Progress E × desc.Store × I))) :=
  match denials with
  | 0 => do
    let result ← Residual.resume_with invoker cut store renewed provider
    ok (some ([], result))
  | n + 1 => do
    let (progress, nextStore, nextProvider) ← Residual.resume_with invoker cut store limited provider
    match progress with
    | .Paused .PrefixLimit nextCut =>
      let rest ← resumeAfterDenials invoker limited renewed n nextCut nextStore nextProvider
      ok (rest.map fun (pauses, result) => ((nextCut, nextStore, nextProvider) :: pauses, result))
    | _ => ok none

/-- A prefix refusal that retains all three inputs can be retried at the same
ceiling without changing the eventual renewed invocation. -/
theorem resumeAfterDenials_stable {I E : Type}
    {invoker : vave.continuation.protected.Invoker I E} {limited renewed : desc.prepared.Limits}
    {cut : Residual} {store : desc.Store} {provider : I}
    (denied : Residual.resume_with invoker cut store limited provider =
      ok (.Paused .PrefixLimit cut, store, provider))
    {result : Progress E × desc.Store × I}
    (resumed : Residual.resume_with invoker cut store renewed provider = ok result) (n : Nat) :
    resumeAfterDenials invoker limited renewed n cut store provider =
      ok (some (List.replicate n (cut, store, provider), result)) := by
  induction n with
  | zero => simp [resumeAfterDenials, resumed, bind_tc_ok]
  | succ n ih => simp [resumeAfterDenials, denied, ih, bind_tc_ok, List.replicate_succ]

/-- The source fragment has one admitted short producer and a lexical endpoint. -/
structure ShortProgram where
  selection : Origin.Selection
  short : selection.display = .short
  endpoint : Origin.Endpoint
  capture : Bool

namespace ShortProgram

def code (p : ShortProgram) : Origin.Code [] .record :=
  Origin.endpointProgram p.endpoint p.capture p.selection

private def remaining (p : ShortProgram) : Origin.Code [.bit, .binding] .record :=
  .bind (.append p.selection (.var .here)) (.read (.there (.there .here)))

/-- The projection has finished without a commit. The source continuation
still holds both its Boolean and the first producer's lexical binding. -/
def AtSourceCut (p : ShortProgram) (start : Origin.Journal) (bit : Bool)
    (result : Origin.Returned .record) (finish : Origin.Journal) (events : List Origin.Commit) : Prop :=
  let entry := p.selection.entry p.capture
  let first := start.issued entry
  let middle := start.append entry
  let bound : Origin.Env [.binding] := .cons ⟨p.selection.display, some first⟩ .empty
  Origin.Eval (.project p.endpoint .here) bound middle ⟨bit, none⟩ middle [] ∧
    ∃ suffix, events = first :: suffix ∧
      Origin.Eval p.remaining (.cons bit bound) middle result finish suffix

theorem atSourceCut {p : ShortProgram} {start result finish events}
    (run : Origin.Eval p.code .empty start result finish events) :
    p.AtSourceCut start (p.endpoint.select (Origin.borrowed
      (start.issued (p.selection.entry p.capture)))) result finish events := by
  obtain ⟨_, _, _, _, producer, body, rfl⟩ := Origin.Eval.letOrigin_iff.mp run
  cases producer
  cases body with
  | bind projection tail =>
    cases projection with
    | project origin display valid =>
      cases Option.some.inj origin
      exact ⟨.project rfl rfl valid, _, rfl, tail⟩

private def useLast (endpoint : Origin.Endpoint) : Bool :=
  match endpoint with
  | .first => false
  | .last => true

private def fieldIndex : Origin.Endpoint → Usize
  | .first => 0#usize
  | .last => 1#usize

abbrev NativeReplay (p : ShortProgram) := Examples.Replay false p.capture (useLast p.endpoint)

private theorem operand_at_cut (p : ShortProgram) (start : Origin.Journal) :
    Examples.operand false p.capture (useLast p.endpoint) =
      p.endpoint.select (Origin.borrowed (start.issued (p.selection.entry p.capture))) := by
  rw [Origin.Endpoint.select_short _ _ p.short]
  cases p.endpoint <;> rfl

/-- The source field agrees with the actual getter, the saved selection, the
pending program and the subsequent call. This observation compares values. -/
structure OperandAgreement (p : ShortProgram) (native : p.NativeReplay) (bit : Bool) : Prop where
  field : get_record native.value (fieldIndex p.endpoint) = ok (some bit)
  selected : Prepared.selected native.paused.prepared 0#usize native.first = ok bit
  saved : native.paused.selected = bit
  pending : Residual.pending native.paused = ok (Desc.Source.primitive .Append bit)
  entered : Examples.invoker.invoke () native.middle (Desc.Source.primitive .Append bit)
    native.paused.attempted Examples.large = ok (.Ok native.second, (), native.after)

theorem operand_agreement (p : ShortProgram) (native : p.NativeReplay) (start : Origin.Journal) :
    OperandAgreement p native
      (p.endpoint.select (Origin.borrowed (start.issued (p.selection.entry p.capture)))) := by
  rw [← p.operand_at_cut start]
  refine ⟨?_, native.selected, native.savedOperand, native.stillPending, native.secondCall⟩
  have entries := native.observes.get (fieldIndex p.endpoint)
  refine entries.trans ?_
  cases p.endpoint <;> rfl

/-- Origin is indexed by the run and by its first event. The two getters
address the same receipt in the journal before and after resumption. -/
structure ReceiptOrigin (p : ShortProgram) (native : p.NativeReplay) (invocation : Nat)
    (value : Origin.Record) (events : List Origin.Commit) : Prop where
  sourceHead : events.head? = some value.1
  sourceAnchor : value.1.anchor = ⟨invocation, 0⟩
  producer : ∃ before after,
    Minerva.Verification.Vave.Sequence.Run Examples.invoker Examples.small native.start before ()
      (.Paused .PrefixLimit native.paused) native.middle () [native.value.witness] 2 ∧
    Examples.invoker.invoke () before (Desc.Source.primitive .Append p.capture)
      native.start.attempted Examples.small = ok (.Ok native.value.witness, (), after)
  sourceSnapshot : value.1.snapshot.map Origin.Entry.capture = native.snapshot.prefix.val
  snapshot : native.first.outcome.resource = some native.snapshot
  atPause : Journal.receipt native.paused.journal 0#usize = ok (some native.value.witness)
  afterResume : Journal.receipt native.execution.journal 0#usize = ok (some native.value.witness)
  readAtPause : Residual.record_for_tail native.paused 0#usize = ok (some native.value)
  readAfterResume : Execution.record_for_tail native.execution 0#usize = ok (some native.value)
  readout : Observes native.value native.first value.2.entries.ordered

theorem receipt_origin {p : ShortProgram} (native : p.NativeReplay) {invocation result finish events}
    (run : Origin.Eval p.code .empty ⟨invocation, []⟩ result finish events) :
    ReceiptOrigin p native invocation result.value events := by
  obtain ⟨value, _, trace⟩ := Origin.endpointProgram_short_effects p.short run
  rw [value, trace]
  refine ⟨rfl, rfl, ?_, native.snapshotContents.symm, native.snapshotResource, ?_, ?_,
    native.read, native.readAfter, ?_⟩
  · obtain ⟨_, _, _, _, after, next, reached, _, picked, entered⟩ :=
      native.pauseRun.committed_call_at (offset := 0) (receipt := native.first) rfl
    cases reached
    rw [native.firstPending] at picked
    cases Result.ok.inj picked
    cases next
    rw [native.observes.witness]
    exact ⟨_, after, native.pauseRun, entered⟩
  · rw [native.observes.witness]
    exact native.initiallyRecorded
  · rw [native.observes.witness]
    exact native.order.1
  · rw [Origin.Readout.ordered]
    change Observes _ _ (p.selection.display.receiptEntries p.capture)
    rw [p.short]
    exact native.observes

/-- Even when the final record and the live payload have equal fields, the
receipt of the second call has a two-bit snapshot and cannot witness the read. -/
theorem latest_is_not_origin {p : ShortProgram} (native : p.NativeReplay) :
    native.value.witness ≠ native.second := by
  rw [native.observes.witness]
  intro same
  have first := native.snapshotResource
  rw [same, native.secondResource] at first
  have lengths := congrArg (fun s : desc.State => s.prefix.val.length) (Option.some.inj first)
  simp [native.snapshotContents, native.secondContents] at lengths

/-- One derivation supplies the suspended source continuation and its native
operand. The two denied retries precede the sole remaining commit. -/
structure Corresponds (p : ShortProgram) (native : p.NativeReplay) (invocation : Nat)
    (result : Origin.Returned .record) (finish : Origin.Journal) (events : List Origin.Commit) : Prop where
  sourceCut : p.AtSourceCut ⟨invocation, []⟩ (p.endpoint.select result.value) result finish events
  operand : OperandAgreement p native (p.endpoint.select result.value)
  origin : ReceiptOrigin p native invocation result.value events
  retries : resumeAfterDenials Examples.invoker Examples.small Examples.large 2
    native.paused native.middle () = ok (some
      ([(native.paused, native.middle, ()), (native.paused, native.middle, ())],
        (.Stopped native.execution, native.after, ())))
  stop : native.execution.stop = .Completed
  writes : native.after.trace.val = events.map (fun commit => desc.Event.Write 0#usize commit.entry.capture)
  finalSnapshot : native.secondSnapshot.prefix.val = finish.entries.map Origin.Entry.capture

theorem corresponds {p : ShortProgram} (native : p.NativeReplay) {invocation result finish events}
    (run : Origin.Eval p.code .empty ⟨invocation, []⟩ result finish events) :
    Corresponds p native invocation result finish events := by
  obtain ⟨value, journal, trace⟩ := Origin.endpointProgram_short_effects p.short run
  have same : Examples.operand false p.capture (useLast p.endpoint) = p.endpoint.shortBit p.capture := by
    cases p.endpoint <;> rfl
  constructor
  · rw [value]
    exact p.atSourceCut run
  · rw [value]
    exact p.operand_agreement native _
  · exact receipt_origin native run
  · exact resumeAfterDenials_stable native.denied native.resumeRun.emitted 2
  · exact native.complete
  · rw [trace, native.writes.2, same]
    rfl
  · rw [journal, native.secondContents, same]
    rfl

/-- Both runs are constructed from the source parameters. A caller supplies
neither a paused native residual nor a premise identifying its operand. -/
theorem execute (p : ShortProgram) (invocation : Nat) :
    ∃ (native : p.NativeReplay) (output : Origin.Execution .record),
      p.code.run .empty ⟨invocation, []⟩ = .ok output ∧
      Corresponds p native invocation output.result output.finish output.events := by
  obtain ⟨native⟩ := Examples.native_field_pause_resume false p.capture (useLast p.endpoint)
  exact ⟨native, _, Origin.endpointProgram_run _ _ _ _, corresponds native
    (Origin.endpointProgram_eval _ _ _ _)⟩

end ShortProgram

end Minerva.Verification.ReceiptEndpointReplay

/-- info: 'Minerva.Verification.ReceiptEndpointReplay.resumeAfterDenials_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptEndpointReplay.resumeAfterDenials_stable

/-- info: 'Minerva.Verification.ReceiptEndpointReplay.ShortProgram.atSourceCut' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptEndpointReplay.ShortProgram.atSourceCut

/-- info: 'Minerva.Verification.ReceiptEndpointReplay.ShortProgram.operand_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptEndpointReplay.ShortProgram.operand_agreement

/-- info: 'Minerva.Verification.ReceiptEndpointReplay.ShortProgram.receipt_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptEndpointReplay.ShortProgram.receipt_origin

/-- info: 'Minerva.Verification.ReceiptEndpointReplay.ShortProgram.latest_is_not_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptEndpointReplay.ShortProgram.latest_is_not_origin

/-- info: 'Minerva.Verification.ReceiptEndpointReplay.ShortProgram.corresponds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptEndpointReplay.ShortProgram.corresponds

/-- info: 'Minerva.Verification.ReceiptEndpointReplay.ShortProgram.execute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptEndpointReplay.ShortProgram.execute
