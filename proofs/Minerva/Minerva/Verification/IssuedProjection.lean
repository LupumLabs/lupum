import Minerva.Verification.NestedLetReplay

/-! Issuance reads the first field of the installed generated Short record.
The projection view stores one Boolean. Its source index and issuance premises
are logical evidence. The native residual and its authority remain separate. -/

namespace Minerva.Verification.IssuedProjection

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence
open Minerva.Experiments.FutureEvidence.GateSource
open Minerva.Verification.NestedLetReplay
open Minerva.Verification.Vave.Sequence
open Minerva.Verification.Vave.ReceiptIndexedBind
open Minerva.Verification.VavSequenceFamily

/-- The issuing interface pins the source program, its incoming environment,
and the native execution start. These are indices of the issued right. -/
structure Root (I E : Type) (sort : Origin.Ty) where
  context : List Origin.Ty
  code : Origin.Code context sort
  env : Origin.Env context
  journal : Origin.Journal
  invoker : vave.continuation.protected.Invoker I E
  initial : Live I
  prepared : Prepared
  entry : desc.Handle
  incoming : List Contact

def Root.demand {I E : Type} {sort : Origin.Ty} (root : Root I E sort) : Origin.Demand sort :=
  root.code.demand root.env root.journal

/-- A live successor follows the root's saved source body and the actual
native resume that commits its receipt and pauses. A preparation denial
keeps the same request and journal, with the resulting store and provider. -/
inductive Reached {I E : Type} {sort : Origin.Ty} (root : Root I E sort) :
    Origin.Demand sort → Live I → List Contact → Prop where
  | start (history : PairedHistory root.prepared root.entry root.journal (.live root.initial) root.incoming) :
      Reached root root.demand root.initial root.incoming
  | denied {request resume cut pairs limits error store provider}
      (previous : Reached root (.request request resume) cut pairs)
      (matching : Matches request cut)
      (run : Run root.invoker limits cut.residual cut.store cut.provider
        (.Paused error cut.residual) store provider [] 1) :
      Reached root (.request request resume) ⟨cut.residual, store, provider⟩ pairs
  | paused {request resume cut pairs limits error residual store provider receipt}
      (previous : Reached root (.request request resume) cut pairs)
      (matching : Matches request cut)
      (retained : Retains request.commit receipt)
      (run : Run root.invoker limits cut.residual cut.store cut.provider
        (.Paused error residual) store provider [receipt] 2) :
      Reached root (resume ()) ⟨residual, store, provider⟩ (pairs ++ [(request.commit, receipt)])

private theorem Reached.sourceSteps {I E : Type} {sort : Origin.Ty} {root : Root I E sort}
    {demand : Origin.Demand sort} {cut : Live I} {pairs : List Contact}
    (reached : Reached root demand cut pairs) :
    ∃ events, Origin.Demand.Commits root.demand events demand ∧
      pairs.map Prod.fst = root.incoming.map Prod.fst ++ events := by
  induction reached with
  | start => exact ⟨[], .nil _, by simp⟩
  | denied _ _ _ ih => exact ih
  | @paused request resume cut pairs limits error residual store provider receipt previous matching
      retained run ih =>
    obtain ⟨events, steps, ordered⟩ := ih
    exact ⟨events ++ [request.commit], steps.append (.cons request resume (.nil _)),
      by simp only [List.map_append, ordered, List.map_cons, List.map_nil, List.append_assoc]⟩

/-- A client can project the signed Boolean pair, without a receipt getter or
an operation on the source occurrence index. -/
structure View {I E : Type} {sort : Origin.Ty} (root : Root I E sort) (producer : Origin.Commit) where
  private mk ::
  private payload : Bool
  private payload_eq : payload = producer.entry.capture

private def decode (payload : Bool) : Origin.Endpoint → Bool
  | .first => payload
  | .last => !payload

def View.read {I E : Type} {sort : Origin.Ty} {root : Root I E sort}
    {producer : Origin.Commit} (view : View root producer) : Origin.Endpoint → Bool :=
  decode view.payload

example {I E : Type} {sort : Origin.Ty} {root : Root I E sort}
    {producer : Origin.Commit} (view : View root producer) (endpoint : Origin.Endpoint) :
    view.read endpoint = decode view.payload endpoint := rfl

def fieldIndex : Origin.Endpoint → Usize
  | .first => 0#usize
  | .last => 1#usize

/-- A lexical binding and an installed native receipt agree at their slot.
Issuance also needs this binding to belong to the reached frame of its root. -/
structure SlotAssociation {I : Type} (prepared : Prepared) (entry : desc.Handle)
    (pairs : List Contact) (request : Origin.Request) (cut : Live I)
    (ref : Origin.Ref request.context .binding) (producer : Origin.Commit)
    (index : Usize) : Prop where
  history : PairedHistory prepared entry request.before (.live cut) pairs
  selected : (ref.lookup request.env).resolve request.before = .ok producer
  short : producer.entry.display = .short
  readable : ∃ native : record.Record desc.prepared.Receipt,
    Residual.record_for_tail cut.residual index = ok (some native) ∧
    pairs[index.val]? = some (producer, native.witness) ∧
    Observes native native.witness (producer.entry.display.receiptEntries producer.entry.capture)

structure CanIssue {I E : Type} {sort : Origin.Ty} (root : Root I E sort)
    (pairs : List Contact) (request : Origin.Request) (cut : Live I)
    (ref : Origin.Ref request.context .binding) (producer : Origin.Commit)
    (index : Usize) : Prop where
  reached : ∃ resume, Reached root (.request request resume) cut pairs
  pending : Matches request cut
  slot : SlotAssociation root.prepared root.entry pairs request cut ref producer index

section

variable {I : Type} {prepared : Prepared} {entry : desc.Handle} {pairs : List Contact}
variable {request : Origin.Request} {cut : Live I} {ref : Origin.Ref request.context .binding}
variable {producer : Origin.Commit} {index : Usize}
variable {E : Type} {sort : Origin.Ty} {root : Root I E sort}

/-- Native extraction has no source capture or occurrence argument. -/
def readNativeFirst (residual : Residual) (index : Usize) : Result (Option Bool) := do
  let record ← Residual.record_for_tail residual index
  match record with
  | none => ok none
  | some native => get_record native 0#usize

theorem readNativeFirst_missing {residual : Residual} {slot : Usize}
    (absent : Residual.record_for_tail residual slot = ok none) :
    readNativeFirst residual slot = ok none := by
  simp only [readNativeFirst, absent, bind_tc_ok]

private theorem native_endpoint {native : record.Record desc.prepared.Receipt}
    (short : producer.entry.display = .short)
    (observed : Observes native native.witness
      (producer.entry.display.receiptEntries producer.entry.capture)) (endpoint : Origin.Endpoint) :
    get_record native (fieldIndex endpoint) = ok (some (endpoint.shortBit producer.entry.capture)) := by
  rw [observed.get, short]
  cases endpoint <;> rfl

private theorem readNativeFirst_eq (permit : CanIssue root pairs request cut ref producer index) :
    readNativeFirst cut.residual index = ok (some producer.entry.capture) := by
  obtain ⟨native, got, _, observed⟩ := permit.slot.readable
  simpa only [readNativeFirst, got, bind_tc_ok, fieldIndex, Origin.Endpoint.shortBit] using
    native_endpoint permit.slot.short observed .first

private def presentBit (result : Result (Option Bool))
    (present : ∃ bit, result = ok (some bit)) : Bool :=
  match result with
  | .ok (some bit) => bit
  | .ok none => False.elim (by obtain ⟨_, valid⟩ := present; cases valid)
  | .fail _ => False.elim (by obtain ⟨_, valid⟩ := present; cases valid)
  | .div => False.elim (by obtain ⟨_, valid⟩ := present; cases valid)

private theorem presentBit_eq {result : Result (Option Bool)} {bit : Bool}
    (valid : result = ok (some bit)) : presentBit result ⟨bit, valid⟩ = bit := by
  subst result
  rfl

private def viewFromRead (result : Result (Option Bool))
    (valid : result = ok (some producer.entry.capture)) : View root producer :=
  ⟨presentBit result ⟨_, valid⟩, presentBit_eq valid⟩

example (result : Result (Option Bool)) (valid : result = ok (some producer.entry.capture)) :
    (viewFromRead (root := root) result valid).payload = presentBit result ⟨_, valid⟩ := rfl

/-- Read the executable getter. Logical issuance premises exclude missing and
failed reads. The stored bit is the value of the native read. -/
def issue (permit : CanIssue root pairs request cut ref producer index) : View root producer :=
  viewFromRead (readNativeFirst cut.residual index) (readNativeFirst_eq permit)

-- Use reflexivity here to check the executable data path.
example (permit : CanIssue root pairs request cut ref producer index) :
    issue permit = viewFromRead (readNativeFirst cut.residual index) (readNativeFirst_eq permit) := rfl

private theorem View.read_eq (view : View root producer) (endpoint : Origin.Endpoint) :
    view.read endpoint = endpoint.shortBit producer.entry.capture := by
  cases endpoint with
  | first => exact view.payload_eq
  | last => exact congrArg Bool.not view.payload_eq

/-- Both total view projections agree with the native getter and with the
typed source historical read. The getter's witness is the successful retained
receipt of the selected producer. -/
theorem issue_lookup (permit : CanIssue root pairs request cut ref producer index)
    (endpoint : Origin.Endpoint) :
    ∃ native : record.Record desc.prepared.Receipt,
      Residual.record_for_tail cut.residual index = ok (some native) ∧
      Journal.receipt cut.residual.journal index = ok (some native.witness) ∧
      native.witness.outcome.tag = .Ok ∧ Retains producer native.witness ∧
      get_record native (fieldIndex endpoint) = ok (some ((issue permit).read endpoint)) ∧
      Origin.Eval (.project endpoint ref) request.env request.before
        ⟨(issue permit).read endpoint, none⟩ request.before [] := by
  obtain ⟨native, got, paired, observed⟩ := permit.slot.readable
  have atCut : AtCut root.prepared root.entry (pairs.map Prod.snd) cut.residual := permit.slot.history.native
  have atIndex : (pairs.map Prod.snd)[index.val]? = some native.witness := by
    rw [List.getElem?_map, paired]
    rfl
  have installed := (Receipt.journal_receipt _ _ _ atCut.journal index).trans (congrArg ok atIndex)
  have tagged := atCut.prior_ok _ (List.mem_of_getElem? atIndex)
  have selected := Origin.Binding.resolve_ok_iff.mp permit.slot.selected
  have readout : (issue permit).read endpoint = endpoint.select (Origin.borrowed producer) :=
    ((issue permit).read_eq endpoint).trans (Origin.Endpoint.select_short _ _ permit.slot.short).symm
  refine ⟨native, got, installed, tagged, (permit.slot.history.source.contact_at paired).2.2, ?_, ?_⟩
  · rw [(issue permit).read_eq]
    exact native_endpoint permit.slot.short observed endpoint
  · rw [readout]
    exact .project selected.1 selected.2.1 selected.2.2

/-- An ordinary display, including a pure redisplay of a successful producer's
fields, cannot furnish an issued right for its own return. -/
theorem missing_origin_refused (originMissing : (ref.lookup request.env).origin = none) :
    ¬ SlotAssociation prepared entry pairs request cut ref producer index := by
  intro permit
  have origin := (Origin.Binding.resolve_ok_iff.mp permit.selected).1
  rw [originMissing] at origin
  cases origin

/-- Another successful lexical binding does not grant this producer's view,
even when the two ordered payloads agree. -/
theorem wrong_producer_refused {actual : Origin.Commit}
    (selected : (ref.lookup request.env).resolve request.before = .ok actual)
    (different : actual ≠ producer) :
    ¬ SlotAssociation prepared entry pairs request cut ref producer index := by
  intro permit
  exact different (Except.ok.inj (selected.symm.trans permit.selected))

end

private def shortRequest (selection : Origin.Selection) (capture : Bool)
    (start : Origin.Journal) : Origin.Request :=
  let entry := selection.entry capture
  let producer := start.issued entry
  let bit := Origin.Endpoint.last.select (Origin.borrowed producer)
  ⟨[.bit, .binding],
    .cons bit (.cons ⟨selection.display, some producer⟩ .empty),
    start.append entry, selection.entry bit⟩

private def shortRoot (selection : Origin.Selection) (capture : Bool) (invocation : Nat)
    (native : Examples.Replay false capture true) (before : desc.Store) : Root Unit Unit .record :=
  ⟨[], Origin.endpointProgram .last capture selection, .empty, ⟨invocation, []⟩,
    Examples.invoker, ⟨native.start, before, ()⟩, native.start.prepared, native.start.attempted, []⟩

/-- The two-call Short example with the reached frame and the installed
slot-zero receipt certified for its fixed initial source and native start. -/
structure ShortIssuedRun (selection : Origin.Selection) (capture : Bool) (invocation : Nat) where
  native : Examples.Replay false capture true
  before : desc.Store
  permit :
    let root := shortRoot selection capture invocation native before
    let producer := root.journal.issued (selection.entry capture)
    CanIssue root [(producer, native.first)] (shortRequest selection capture root.journal)
      ⟨native.paused, native.middle, ()⟩ (.there .here) producer 0#usize

def ShortIssuedRun.root {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation) : Root Unit Unit .record :=
  shortRoot selection capture invocation run.native run.before

def ShortIssuedRun.producer {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation) : Origin.Commit :=
  run.root.journal.issued (selection.entry capture)

def ShortIssuedRun.view {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation) : View run.root run.producer :=
  issue run.permit

/-- The closed Short program and the actual native first resume reach the
same lexical request and the same installed first receipt. -/
theorem short_retry_projection (selection : Origin.Selection) (short : selection.display = .short)
    (capture : Bool) (invocation : Nat) :
    Nonempty (ShortIssuedRun selection capture invocation) := by
  obtain ⟨native⟩ := Examples.native_field_pause_resume false capture true
  obtain ⟨before, firstRun⟩ : ∃ before,
      Run Examples.invoker Examples.small native.start before () (.Paused .PrefixLimit native.paused)
        native.middle () [native.first] 2 := ⟨_, native.pauseRun⟩
  let root := shortRoot selection capture invocation native before
  let start := root.journal
  let request := shortRequest selection capture start
  let producer := start.issued (selection.entry capture)
  let cut : Live Unit := ⟨native.paused, native.middle, ()⟩
  let first : Origin.Request := ⟨[], .empty, start, selection.entry capture⟩
  let output := Origin.endpointExecution .last capture selection start
  let resume : Unit → Origin.Demand .record := fun () => .done output.result output.finish
  have source : root.demand = .request first (fun () => .request request resume) :=
    Origin.endpointProgram_demand .last capture selection start
  have initial : Reached root root.demand root.initial [] :=
    .start ⟨.empty invocation, native.startCut⟩
  rw [source] at initial
  have firstPending : Matches first root.initial := ⟨native.startCut.index, native.firstPending⟩
  have retained : Retains first.commit native.first :=
    ⟨native.snapshot, native.snapshotResource, native.snapshotContents⟩
  have reached : Reached root (.request request resume) cut [(producer, native.first)] :=
    .paused initial firstPending retained firstRun
  have nativeCut : AtCut native.start.prepared native.start.attempted [native.first] native.paused :=
    (native.pauseRun.end_at _ _ [] native.startCut).1
  have history : SourcePairs request.before [(producer, native.first)] :=
    .append (.empty invocation) (selection.entry capture) native.first retained
  have selected : ((Origin.Ref.there Origin.Ref.here : Origin.Ref request.context .binding).lookup
      request.env).resolve request.before = .ok producer :=
    Origin.Binding.resolve_ok_iff.mpr ⟨rfl, rfl, Origin.Journal.contains_issued _ _⟩
  have observed : Observes native.value native.value.witness
      (selection.display.receiptEntries capture) := by
    rw [native.observes.witness, short]
    exact native.observes
  have paired : ([(producer, native.first)] : List Contact)[(0#usize).val]? =
      some (producer, native.value.witness) := by
    rw [native.observes.witness]
    rfl
  have operand : request.entry.capture = !capture := Origin.Endpoint.select_short .last producer short
  have pendingMatch : Matches request cut := by
    refine ⟨nativeCut.index, ?_⟩
    rw [operand]
    exact native.stillPending
  exact ⟨⟨native, before, ⟨⟨resume, reached⟩, pendingMatch,
    ⟨⟨history, nativeCut⟩, selected, short, native.value, native.read, paired, observed⟩⟩⟩⟩

namespace ShortIssuedRun

variable {selection : Origin.Selection} {capture : Bool} {invocation : Nat}

theorem projections (run : ShortIssuedRun selection capture invocation) :
    run.view.read .first = capture ∧ run.view.read .last = !capture ∧
      run.view.read .last = run.native.paused.selected ∧
      Residual.pending run.native.paused = ok (Desc.Source.primitive .Append (run.view.read .last)) := by
  have first : run.view.read .first = capture := run.view.read_eq .first
  have last : run.view.read .last = !capture := run.view.read_eq .last
  refine ⟨first, last, last.trans run.native.savedOperand.symm, ?_⟩
  rw [last]
  exact run.native.stillPending

theorem getter (run : ShortIssuedRun selection capture invocation) (endpoint : Origin.Endpoint) :
    Residual.record_for_tail run.native.paused 0#usize = ok (some run.native.value) ∧
      get_record run.native.value (fieldIndex endpoint) = ok (some (run.view.read endpoint)) := by
  obtain ⟨value, readAtCut, _, _, _, field, _⟩ := issue_lookup run.permit endpoint
  have same := Option.some.inj (Result.ok.inj (readAtCut.symm.trans run.native.read))
  exact ⟨run.native.read, same ▸ field⟩

/-- The denied native retry is exact. The later entered append uses the
selected operand and the same live handle, while both receipts remain in the
journal and the historical getter still reads the first. -/
theorem retry (run : ShortIssuedRun selection capture invocation) :
    let native := run.native
    readNativeFirst native.paused 1#usize = ok none ∧
      Residual.resume_with Examples.invoker native.paused native.middle Examples.small () =
        ok (.Paused .PrefixLimit native.paused, native.middle, ()) ∧
      Examples.invoker.invoke () native.middle (Desc.Source.primitive .Append (run.view.read .last))
        native.paused.attempted Examples.large = ok (.Ok native.second, (), native.after) ∧
      Residual.resume_with Examples.invoker native.paused native.middle Examples.large () =
        ok (.Stopped native.execution, native.after, ()) ∧
      Execution.record_for_tail native.execution 0#usize = ok (some native.value) ∧
      native.value.witness = native.first ∧
      Journal.receipt native.execution.journal 0#usize = ok (some native.first) ∧
      Journal.receipt native.execution.journal 1#usize = ok (some native.second) := by
  let native := run.native
  have absent : readNativeFirst native.paused 1#usize = ok none := by
    apply readNativeFirst_missing
    have atCut := (native.pauseRun.end_at _ _ [] native.startCut).1
    have inactive : ¬ (1#usize : Usize) < alloc.vec.Vec.len native.paused.prepared.source.program.source.tails := by
      rw [atCut.prepared_eq, native.startSource]
      change ¬ (1 : Nat) < 1
      decide
    simp [Residual.record_for_tail, bound_record, vav.owned.sequence.Captured.tail,
      owned.sequence.Captured.tail, inactive, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  refine ⟨absent, native.denied, ?_, native.resumeRun.emitted, native.readAfter,
    native.observes.witness, native.order.1, native.order.2⟩
  rw [run.projections.2.1]
  exact native.secondCall

private theorem commits_empty {sort : Origin.Ty} {before after : Origin.Demand sort}
    {events : List Origin.Commit} (steps : Origin.Demand.Commits before events after)
    (empty : events = []) : before = after := by
  cases steps with
  | nil => rfl
  | cons => cases empty

private theorem committed_one {sort : Origin.Ty} {before after : Origin.Demand sort}
    {events : List Origin.Commit} (steps : Origin.Demand.Commits before events after)
    (single : events.length = 1) : (before.attempt true).1 = after := by
  cases steps with
  | nil => cases single
  | cons _ _ suffix =>
    exact commits_empty suffix (List.length_eq_zero_iff.mp (by simpa using single))

/-- A singleton frame can resolve the exact original receipt and agree with
the live native journal and pending append. It is still a different frame
from the one reached by the pinned Short program. -/
theorem reconstructed_frame_refused (run : ShortIssuedRun selection capture invocation) :
    let source := shortRequest selection capture run.root.journal
    let reconstructed : Origin.Request :=
      ⟨[.binding], .cons ⟨selection.display, some run.producer⟩ .empty, source.before, source.entry⟩
    let cut : Live Unit := ⟨run.native.paused, run.native.middle, ()⟩
    let pairs : List Contact := [(run.producer, run.native.first)]
    source.context = [.bit, .binding] ∧ reconstructed.context = [.binding] ∧
      reconstructed.before = source.before ∧ reconstructed.entry = source.entry ∧
      Matches reconstructed cut ∧
      SlotAssociation run.root.prepared run.root.entry pairs reconstructed cut .here run.producer 0#usize ∧
      ¬ CanIssue run.root pairs reconstructed cut .here run.producer 0#usize := by
  refine ⟨rfl, rfl, rfl, rfl, ⟨run.permit.pending.ordinal, run.permit.pending.pending⟩,
    ⟨run.permit.slot.history, run.permit.slot.selected, run.permit.slot.short,
      run.permit.slot.readable⟩, ?_⟩
  intro forged
  obtain ⟨_, reached⟩ := forged.reached
  obtain ⟨events, steps, chronological⟩ := reached.sourceSteps
  have onlyOne : events = [run.producer] := chronological.symm
  rw [onlyOne] at steps
  have contextSize := congrArg (fun demand : Origin.Demand .record => match demand with
    | .request pending _ => pending.context.length
    | .done .. | .refused .. => 0) (committed_one steps rfl)
  change (match ((Origin.endpointProgram .last capture selection).demand .empty
      run.root.journal).attempt true |>.1 with
    | .request pending _ => pending.context.length
    | .done .. | .refused .. => 0) = 1 at contextSize
  rw [Origin.endpointProgram_demand] at contextSize
  change 2 = 1 at contextSize
  cases contextSize

end ShortIssuedRun

/-- Both local successes have the same signed fields. Selecting the newest
binding fails issuance at the older producer's index. A pure redisplay of
the same shape has no origin to certify. -/
theorem equal_fields_wrong_producer {I : Type} (prepared : Prepared) (owner : desc.Handle)
    (pairs : List Contact) (cut : Live I) (index : Usize) (capture : Bool) :
    let start : Origin.Journal := ⟨17, []⟩
    let entry : Origin.Entry := ⟨.left, .short, capture⟩
    let expected := start.issued entry
    let before := start.append entry
    let latest := before.issued entry
    let journal := before.append entry
    let env : Origin.Env [.binding, .binding] :=
      .cons ⟨.short, some latest⟩ (.cons ⟨.short, some expected⟩ .empty)
    let request : Origin.Request := ⟨[.binding, .binding], env, journal, entry⟩
    let displayRequest : Origin.Request :=
      ⟨[.binding], .cons ⟨.short, none⟩ .empty, journal, entry⟩
    journal.Contains expected ∧ journal.Contains latest ∧ expected.anchor ≠ latest.anchor ∧
      (∀ endpoint : Origin.Endpoint,
        endpoint.select (Origin.borrowed expected) = endpoint.select (Origin.borrowed latest)) ∧
      ¬ SlotAssociation prepared owner pairs request cut .here expected index ∧
      (Origin.Code.pure (.display .short) : Origin.Code [] .display).run .empty journal =
        .ok ⟨⟨.short, none⟩, journal, []⟩ ∧
      ¬ SlotAssociation prepared owner pairs displayRequest cut .here expected index := by
  let start : Origin.Journal := ⟨17, []⟩
  let entry : Origin.Entry := ⟨.left, .short, capture⟩
  let expected := start.issued entry
  let before := start.append entry
  let latest := before.issued entry
  let journal := before.append entry
  let env : Origin.Env [.binding, .binding] :=
    .cons ⟨.short, some latest⟩ (.cons ⟨.short, some expected⟩ .empty)
  let request : Origin.Request := ⟨[.binding, .binding], env, journal, entry⟩
  have early : before.Contains expected := Origin.Journal.contains_issued _ _
  have valid : journal.Contains expected :=
    Origin.Journal.contains_extend early (Origin.Journal.extends_append _ _)
  have recent : journal.Contains latest := Origin.Journal.contains_issued _ _
  have different : latest.anchor ≠ expected.anchor := Origin.Journal.issued_ne_of_contains early entry
  have selected : ((Origin.Ref.here : Origin.Ref request.context .binding).lookup request.env).resolve
      request.before = .ok latest :=
    Origin.Binding.resolve_ok_iff.mpr ⟨rfl, rfl, recent⟩
  refine ⟨valid, recent, Ne.symm different, fun _ => rfl,
    wrong_producer_refused selected (fun same => different (congrArg Origin.Commit.anchor same)),
    rfl, missing_origin_refused rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem completionCut {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    {limits : desc.prepared.Limits} {residual : Residual} {before after : desc.Store}
    {initial final : I} {progress : Progress E} {receipt : desc.prepared.Receipt}
    {execution : Execution} {prepared : Prepared} {entry : desc.Handle}
    {history : List desc.prepared.Receipt}
    (run : Run invoker limits residual before initial progress after final [receipt] 1)
    (aligned : AtCut prepared entry history residual) (stopped : progress = .Stopped execution)
    (completed : execution.stop = .Completed) :
    ∃ reached : Residual,
      ResumePrefix invoker limits residual before initial 1 reached after final ∧
      AtCut prepared entry (history ++ [receipt]) reached ∧
      reached.prepared = execution.prepared ∧ reached.journal = execution.journal := by
  cases run with
  | stopped residual store provider count index program middle next added stop size within length
      filled advance distance picked called tagged =>
    cases stopped
    rcases tagged with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases completed
  | continued residual store provider count index program middle next added owner selected progress
      after final suffix attempts size within length filled advance distance picked called tagged
      returned selection finished tail =>
    obtain ⟨actual, actualSize, countValue, _⟩ := compiled_count prepared aligned.compiled
    have same : actual = count :=
      Result.ok.inj (actualSize.symm.trans (by simpa only [aligned.prepared_eq] using size))
    subst actual
    have active : residual.next.val < prepared.tails.val.length + 1 := by
      have cursor : residual.next.val < count.val := within
      omega
    have advanced := cut_advanced prepared entry history residual aligned receipt index owner selected
      active distance tagged returned (by simpa only [aligned.prepared_eq, countValue] using selection)
    have step := body_continued invoker residual.prepared residual.next residual.selected
      residual.attempted residual.journal before middle limits initial next count index program
      receipt owner selected size within length filled advance distance picked called tagged returned
      selection finished
    cases tail with
    | completed =>
      cases stopped
      refine ⟨nextResidual residual index selected owner receipt, ?_, ?_, rfl, rfl⟩
      · exact .step (by simpa only [nextResidual] using step) (.zero _ _ _)
      · simpa only [nextResidual, aligned.prepared_eq] using advanced

/-- The generated Short plan has declared tail zero and allocated its slot.
Before the first call, that slot has no receipt and extraction yields none.
The same ordinal becomes readable after the first success. -/
theorem unfilled_short_tail (capture : Bool) :
    ∃ native : Examples.Replay false capture true,
      (0#usize).val < native.start.prepared.source.program.source.tails.val.length ∧
      (0#usize).val < native.start.journal.slots.val.length ∧
      Journal.receipt native.start.journal 0#usize = ok none ∧
      Residual.record_for_tail native.start 0#usize = ok none ∧
      readNativeFirst native.start 0#usize = ok none ∧
      Residual.record_for_tail native.paused 0#usize = ok (some native.value) := by
  obtain ⟨native⟩ := Examples.native_field_pause_resume false capture true
  have declared : (0#usize).val < native.start.prepared.source.program.source.tails.val.length := by
    rw [native.startSource]
    change 0 < 1
    decide
  have allocated : (0#usize).val < native.start.journal.slots.val.length := by
    rw [journal_length native.startCut.journal]
    simp
  have unfilled : Journal.receipt native.start.journal 0#usize = ok none :=
    Receipt.journal_receipt _ [] _ native.startCut.journal _
  have absent : Residual.record_for_tail native.start 0#usize = ok none := by
    simp [Residual.record_for_tail, bound_record, vav.owned.sequence.Captured.tail,
      Receipt.tail_at _ _ declared, unfilled, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  exact ⟨native, declared, allocated, unfilled, absent, readNativeFirst_missing absent, native.read⟩

/-- After two successful equal-bit appends, the latest lexical binding
resolves at source slot one. The native record at slot zero has all the
requested fields but is paired with the earlier success. This is the internal
readable cut at completion of the two-call run. -/
theorem aligned_wrong_native_ordinal (selection : Origin.Selection)
    (short : selection.display = .short) (capture : Bool) (invocation : Nat) :
    ∃ (native : Examples.Replay false capture false) (reached : Residual),
      let start : Origin.Journal := ⟨invocation, []⟩
      let entry := selection.entry capture
      let earlier := start.issued entry
      let before := start.append entry
      let latest := before.issued entry
      let journal := before.append entry
      let code : Origin.Code [] .display :=
        .letOrigin (.append selection (.bit capture))
          (.letOrigin (.append selection (.bit capture)) (.forward .here))
      let request : Origin.Request :=
        ⟨[.binding, .binding],
          .cons ⟨selection.display, some latest⟩ (.cons ⟨selection.display, some earlier⟩ .empty),
          journal, entry⟩
      let cut : Live Unit := ⟨reached, native.after, ()⟩
      let pairs : List Contact := [(earlier, native.first), (latest, native.second)]
      code.run .empty start = .ok ⟨⟨selection.display, some latest⟩, journal, [earlier, latest]⟩ ∧
      ResumePrefix Examples.invoker Examples.large native.paused native.middle () 1
        reached native.after () ∧
      PairedHistory native.start.prepared native.start.attempted request.before (.live cut) pairs ∧
      ((Origin.Ref.here : Origin.Ref request.context .binding).lookup request.env).resolve
        request.before = .ok latest ∧
      latest.entry.display = .short ∧
      Residual.record_for_tail reached 0#usize = ok (some native.value) ∧
      Journal.receipt reached.journal 0#usize = ok (some native.value.witness) ∧
      pairs[0]? = some (earlier, native.value.witness) ∧
      Observes native.value native.value.witness (latest.entry.display.receiptEntries latest.entry.capture) ∧
      ¬ SlotAssociation native.start.prepared native.start.attempted pairs request cut .here latest 0#usize := by
  obtain ⟨native⟩ := Examples.native_field_pause_resume false capture false
  have paused : AtCut native.start.prepared native.start.attempted [native.first] native.paused :=
    (native.pauseRun.end_at _ _ [] native.startCut).1
  obtain ⟨reached, reachedBy, aligned, samePrepared, sameJournal⟩ :=
    completionCut native.resumeRun paused rfl native.complete
  let start : Origin.Journal := ⟨invocation, []⟩
  let entry := selection.entry capture
  let earlier := start.issued entry
  let before := start.append entry
  let latest := before.issued entry
  let journal := before.append entry
  have retainedEarlier : Retains earlier native.first :=
    ⟨native.snapshot, native.snapshotResource, native.snapshotContents⟩
  have retainedLatest : Retains latest native.second :=
    ⟨native.secondSnapshot, native.secondResource, native.secondContents⟩
  have source : SourcePairs journal [(earlier, native.first), (latest, native.second)] :=
    .append (.append (.empty invocation) entry native.first retainedEarlier)
      entry native.second retainedLatest
  have valid : journal.Contains latest := Origin.Journal.contains_issued _ _
  have sourceRun := Origin.Eval.run_ok (.letOrigin (Origin.Eval.append selection (.bit capture) .empty start)
    (.letOrigin (Origin.Eval.append selection (.bit capture) _ _)
      (.forward (ref := .here) rfl rfl valid)))
  have readOlder : Residual.record_for_tail reached 0#usize = ok (some native.value) := by
    change bound_record reached.prepared reached.journal 0#usize = _
    rw [samePrepared, sameJournal]
    exact native.readAfter
  have receiptOlder : Journal.receipt reached.journal 0#usize = ok (some native.value.witness) := by
    rw [sameJournal, native.observes.witness]
    exact native.order.1
  have fields : Observes native.value native.value.witness
      (latest.entry.display.receiptEntries latest.entry.capture) := by
    change Observes native.value native.value.witness (selection.display.receiptEntries capture)
    rw [native.observes.witness, short]
    exact native.observes
  refine ⟨native, reached, sourceRun, reachedBy, ⟨source, aligned⟩,
    Origin.Binding.resolve_ok_iff.mpr ⟨rfl, rfl, valid⟩, short, readOlder, receiptOlder,
    ?_, fields, ?_⟩
  · rw [native.observes.witness]
    rfl
  · intro permit
    obtain ⟨_, _, atOrdinal, _⟩ := permit.readable
    have ordinal := (permit.history.source.contact_at atOrdinal).1
    change 1 = 0 at ordinal
    cases ordinal

end Minerva.Verification.IssuedProjection

/-- info: 'Minerva.Verification.IssuedProjection.issue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjection.issue

/-- info: 'Minerva.Verification.IssuedProjection.readNativeFirst_missing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjection.readNativeFirst_missing

/-- info: 'Minerva.Verification.IssuedProjection.issue_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjection.issue_lookup

/-- info: 'Minerva.Verification.IssuedProjection.missing_origin_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjection.missing_origin_refused

/-- info: 'Minerva.Verification.IssuedProjection.wrong_producer_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjection.wrong_producer_refused

/-- info: 'Minerva.Verification.IssuedProjection.short_retry_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjection.short_retry_projection

/-- info: 'Minerva.Verification.IssuedProjection.equal_fields_wrong_producer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjection.equal_fields_wrong_producer

/-- info: 'Minerva.Verification.IssuedProjection.unfilled_short_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjection.unfilled_short_tail

/-- info: 'Minerva.Verification.IssuedProjection.aligned_wrong_native_ordinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjection.aligned_wrong_native_ordinal

/-- info: 'Minerva.Verification.IssuedProjection.ShortIssuedRun.projections' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjection.ShortIssuedRun.projections

/-- info: 'Minerva.Verification.IssuedProjection.ShortIssuedRun.getter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjection.ShortIssuedRun.getter

/-- info: 'Minerva.Verification.IssuedProjection.ShortIssuedRun.retry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjection.ShortIssuedRun.retry

/-- info: 'Minerva.Verification.IssuedProjection.ShortIssuedRun.reconstructed_frame_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjection.ShortIssuedRun.reconstructed_frame_refused
