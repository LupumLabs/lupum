import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSourceDemand
import Minerva.Verification.Vave.ReceiptIndexedBindExamples

/-! Source append demands match the generated consuming driver one receipt
at a time. A segment can then deny the successor request. Scheduled
retries have their own trace. Terminal record values use the actual getter. -/

namespace Minerva.Verification.NestedLetReplay

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence
open Minerva.Experiments.FutureEvidence.GateSource
open Minerva.Verification.Vave.Sequence
open Minerva.Verification.VavSequenceFamily
open Minerva.Verification.Vave.ReceiptIndexedBind

structure Live (I : Type) where
  residual : Residual
  store : desc.Store
  provider : I

structure Finished (I : Type) where
  execution : Execution
  store : desc.Store
  provider : I

inductive Cursor (I : Type) where
  | live (cut : Live I)
  | finished (result : Finished I)

def Cursor.after {I E : Type} (progress : Progress E) (store : desc.Store) (provider : I) : Cursor I :=
  match progress with
  | .Paused _ residual => .live ⟨residual, store, provider⟩
  | .Stopped execution => .finished ⟨execution, store, provider⟩

def Cursor.HasHistory {I : Type} (prepared : Prepared) (owner : desc.Handle)
    (history : List desc.prepared.Receipt) : Cursor I → Prop
  | .live cut => AtCut prepared owner history cut.residual
  | .finished result => StoppedAt prepared history result.execution

private theorem after_history {I E : Type} {progress : Progress E}
    {prepared : Prepared} {owner : desc.Handle} {history : List desc.prepared.Receipt}
    (ended : EndAt prepared owner history progress) (store : desc.Store) (provider : I) :
    (Cursor.after progress store provider).HasHistory prepared owner history := by
  cases progress with
  | Paused _ cut => exact ended.1
  | Stopped execution => exact ended

/-- The source request carries its suspended lexical environment. Its operand
and next journal ordinal constrain the actual pending native program. -/
structure Matches {I : Type} (request : Origin.Request) (cut : Live I) : Prop where
  ordinal : cut.residual.next.val = request.commit.anchor.slot
  pending : Residual.pending cut.residual = ok (Desc.Source.primitive .Append request.entry.capture)

/-- An accepted source request has a native receipt with its retained prefix. -/
def Retains (source : Origin.Commit) (receipt : desc.prepared.Receipt) : Prop :=
  ∃ snapshot, receipt.outcome.resource = some snapshot ∧
    snapshot.prefix.val = source.snapshot.map Origin.Entry.capture

abbrev Retry (I : Type) := Origin.Anchor × Live I
abbrev Contact := Origin.Commit × desc.prepared.Receipt

/-- A paired prefix records each actual source issuance in order and the
retained snapshot of its corresponding native receipt. -/
inductive SourcePairs : Origin.Journal → List Contact → Prop where
  | empty (invocation : Nat) : SourcePairs ⟨invocation, []⟩ []
  | append {journal pairs} (prior : SourcePairs journal pairs) (entry : Origin.Entry)
      (receipt : desc.prepared.Receipt) (retained : Retains (journal.issued entry) receipt) :
      SourcePairs (journal.append entry) (pairs ++ [(journal.issued entry, receipt)])

private theorem SourcePairs.length {journal pairs} (source : SourcePairs journal pairs) :
    journal.entries.length = pairs.length := by
  induction source with
  | empty => rfl
  | append _ _ _ _ ih => simp [Origin.Journal.append, ih]

theorem SourcePairs.contact_at {journal pairs} (source : SourcePairs journal pairs)
    {index : Nat} {pair : Contact} (found : pairs[index]? = some pair) :
    pair.1.anchor.slot = index ∧ journal.Contains pair.1 ∧ Retains pair.1 pair.2 := by
  induction source generalizing index pair with
  | empty => simp at found
  | @append journal pairs prior entry receipt retained ih =>
    by_cases earlier : index < pairs.length
    · rw [List.getElem?_append_left earlier] at found
      obtain ⟨ordinal, valid, keeps⟩ := ih found
      exact ⟨ordinal, Origin.Journal.contains_extend valid (Origin.Journal.extends_append journal entry), keeps⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt earlier), List.getElem?_singleton] at found
      split at found
      next offset =>
        have same := Option.some.inj found
        subst pair
        refine ⟨?_, Origin.Journal.contains_issued journal entry, retained⟩
        change journal.entries.length = index
        have length := prior.length
        omega
      next => simp at found

/-- The source issuance list and actual native journal must already agree
at the incoming cut before a caller can use an open suffix proof. -/
structure PairedHistory {I : Type} (prepared : Prepared) (owner : desc.Handle)
    (journal : Origin.Journal) (cursor : Cursor I) (pairs : List Contact) : Prop where
  source : SourcePairs journal pairs
  native : cursor.HasHistory prepared owner (pairs.map Prod.snd)

structure RecordObservation where
  index : Usize
  value : record.Record desc.prepared.Receipt

/-- A native record observation is fixed before comparing the source return.
Other source sorts carry explicit receipt origins linked to the native journal. -/
abbrev Observation : Origin.Ty → Type
  | .record => RecordObservation
  | _ => Unit

structure PairedReceipt (execution : Execution) (pairs : List Contact)
    (commit : Origin.Commit) (index : Usize) (receipt : desc.prepared.Receipt) : Prop where
  ordinal : index.val = commit.anchor.slot
  paired : pairs[index.val]? = some (commit, receipt)
  retained : Retains commit receipt
  installed : Journal.receipt execution.journal index = ok (some receipt)

/-- Whenever a source carrier exposes an origin, it identifies a retained
snapshot at that exact native receipt ordinal. -/
def OriginAgrees (origin : Option Origin.Commit) (execution : Execution) (pairs : List Contact) : Prop :=
  ∀ commit, origin = some commit → ∃ index receipt, PairedReceipt execution pairs commit index receipt

/-- A source record agrees with the designated getter's witness and exact
ordered fields on the finished native execution. -/
def RecordReturnAgrees (observed : RecordObservation) (result : Origin.Record)
    (execution : Execution) (pairs : List Contact) : Prop :=
  PairedReceipt execution pairs result.1 observed.index observed.value.witness ∧
    Execution.record_for_tail execution observed.index = ok (some observed.value) ∧
    Observes observed.value observed.value.witness result.2.entries.ordered

/-- Track the terminal receipt origins carried by a source result. The
generated driver exposes a checked value observer for records. For bits,
displays and bindings this relation checks receipt provenance only. -/
def ReturnProvenance : {sort : Origin.Ty} →
    Observation sort → Origin.Returned sort → Execution → List Contact → Prop
  | .record, observed, result, execution, pairs =>
    RecordReturnAgrees observed result.value execution pairs ∧ OriginAgrees result.origin execution pairs
  | .binding, _, result, execution, pairs =>
    OriginAgrees result.origin execution pairs ∧
      OriginAgrees result.value.origin execution pairs ∧
      (∀ commit, result.value.origin = some commit → result.value.value = commit.entry.display)
  | .display, _, result, execution, pairs =>
    OriginAgrees result.origin execution pairs ∧
      (∀ commit, result.origin = some commit → result.value = commit.entry.display)
  | .bit, _, result, execution, pairs =>
    OriginAgrees result.origin execution pairs

/-- A denial at the next demand inside the resume that committed its predecessor. -/
structure Pause (I E : Type) where
  request : Origin.Request
  before : Live I
  afterStore : desc.Store
  afterProvider : I
  limits : desc.prepared.Limits
  error : desc.prepared.PrepareError E

/-- A single receipt segment either stops after one invocation or reaches
the successor demand and invokes it once without filling its slot. -/
inductive Segment {I E : Type} {sort : Origin.Ty}
    (invoker : vave.continuation.protected.Invoker I E) (start : Live I)
    (limits : desc.prepared.Limits) :
    Origin.Demand sort → Progress E → desc.Store → I → Nat → List (Pause I E) → Prop where
  | stopped {demand execution store provider} :
      Segment invoker start limits demand (.Stopped execution) store provider 1 []
  | paused {request resume residual before current after final error}
      (priorStep : ResumePrefix invoker limits start.residual start.store start.provider
        1 residual before current)
      (matching : Matches request ⟨residual, before, current⟩)
      (denied : invoker.invoke current before (Desc.Source.primitive .Append request.entry.capture)
        residual.attempted limits = ok (.Err error, final, after)) :
      Segment invoker start limits (.request request resume) (.Paused error residual) after final 2
        [⟨request, ⟨residual, before, current⟩, after, final, limits, error⟩]

set_option backward.isDefEq.respectTransparency false in
/-- Invert the actual driver history. A terminal denial follows the same
continuation step that installed the segment's single receipt. -/
theorem Segment.of_run {I E : Type} {sort : Origin.Ty}
    {invoker : vave.continuation.protected.Invoker I E} {start : Live I}
    {limits : desc.prepared.Limits} {demand : Origin.Demand sort}
    {progress store provider receipt attempts}
    (run : Run invoker limits start.residual start.store start.provider progress store provider [receipt] attempts)
    (successor : ∀ {error cut}, progress = .Paused error cut →
      ∃ request resume, demand = .request request resume ∧ Matches request ⟨cut, store, provider⟩) :
    ∃ pauses, Segment invoker start limits demand progress store provider attempts pauses := by
  rcases start with ⟨residual, before, current⟩
  cases run with
  | stopped => exact ⟨[], .stopped⟩
  | continued _ _ _ count index program middle next _ owner selected progress after final _
      attempts size within length filled advance distance picked call tagged returned selection finished tail =>
    cases tail with
    | completed => exact ⟨[], .stopped⟩
    | denied _ _ _ nextCount deniedProgram _ _ error nextSize nextWithin pending denied =>
      obtain ⟨request, resume, rfl, matching⟩ := successor rfl
      have programEq := Result.ok.inj (pending.symm.trans matching.pending)
      subst deniedProgram
      have step := body_continued invoker residual.prepared residual.next residual.selected residual.attempted
        residual.journal before middle limits current next count index program receipt owner selected
        size within length filled advance distance picked call tagged returned selection finished
      let reached := nextResidual residual index selected owner receipt
      have priorStep : ResumePrefix invoker limits residual before current 1 reached middle next :=
        .step (by simpa only [reached, nextResidual] using step) (.zero _ _ _)
      have matchingBefore : Matches request ⟨reached, middle, next⟩ := ⟨matching.ordinal, matching.pending⟩
      exact ⟨_, .paused priorStep matchingBefore denied⟩

/-- Local evidence for a successful demand realization. Acceptance follows
the source continuation. A pause within the same resume is recorded at that
successor demand, which remains pending when a scheduled retry begins. -/
inductive Matched {I E : Type} {sort : Origin.Ty}
    (invoker : vave.continuation.protected.Invoker I E) (limited : desc.prepared.Limits)
    (observedResult : Observation sort) :
    Origin.Demand sort → Cursor I → List Contact → List (Pause I E) →
      List (Retry I) → List Contact → Origin.Returned sort → Origin.Journal → Finished I → Prop where
  | done {result journal ending priorPairs}
      (completed : ending.execution.stop = .Completed)
      (source : SourcePairs journal priorPairs)
      (native : StoppedAt ending.execution.prepared (priorPairs.map Prod.snd) ending.execution)
      (returns : ReturnProvenance observedResult result ending.execution priorPairs) :
      Matched invoker limited observedResult (.done result journal) (.finished ending)
        priorPairs [] [] [] result journal ending
  | retry {request resume cut priorPairs pauses retries contacts result journal ending}
      (matching : Matches request cut)
      (denied : Residual.resume_with invoker cut.residual cut.store limited cut.provider =
        ok (.Paused .PrefixLimit cut.residual, cut.store, cut.provider))
      (rest : Matched invoker limited observedResult (.request request resume) (.live cut)
        priorPairs pauses retries contacts result journal ending) :
      Matched invoker limited observedResult (.request request resume) (.live cut)
        priorPairs pauses ((request.commit.anchor, cut) :: retries) contacts result journal ending
  | enter {request resume cut limits progress store provider receipt attempts observedPauses
      priorPairs pauses retries contacts result journal ending}
      (matching : Matches request cut) (snapshot : Retains request.commit receipt)
      (run : Run invoker limits cut.residual cut.store cut.provider progress store provider [receipt] attempts)
      (segment : Segment invoker cut limits (resume ()) progress store provider attempts observedPauses)
      (rest : Matched invoker limited observedResult (resume ()) (Cursor.after progress store provider)
        (priorPairs ++ [(request.commit, receipt)]) pauses retries contacts result journal ending) :
      Matched invoker limited observedResult (.request request resume) (.live cut)
        priorPairs (observedPauses ++ pauses) retries ((request.commit, receipt) :: contacts)
        result journal ending

/-- The source projection follows the exact lexical continuations exposed by
the source machine. Retried requests add no source commit. -/
theorem Matched.sourceSteps {I E : Type} {sort : Origin.Ty}
    {invoker : vave.continuation.protected.Invoker I E} {limited : desc.prepared.Limits}
    {demand : Origin.Demand sort} {cursor priorPairs pauses retries contacts result journal ending}
    {observedResult : Observation sort}
    (matched : Matched invoker limited observedResult demand cursor priorPairs pauses retries contacts result journal ending) :
    Origin.Demand.Commits demand (contacts.map Prod.fst) (.done result journal) := by
  induction matched with
  | done => exact .nil _
  | retry _ _ _ ih => exact ih
  | enter _ _ _ _ _ ih => exact .cons _ _ ih

theorem Matched.return_provenance {I E : Type} {sort : Origin.Ty}
    {invoker : vave.continuation.protected.Invoker I E} {limited : desc.prepared.Limits}
    {observedResult : Observation sort} {demand : Origin.Demand sort}
    {cursor priorPairs pauses retries contacts result journal ending}
    (matched : Matched invoker limited observedResult demand cursor priorPairs pauses retries
      contacts result journal ending) :
    ReturnProvenance observedResult result ending.execution (priorPairs ++ contacts) := by
  induction matched with
  | done _ _ _ agrees => simpa using agrees
  | retry _ _ _ ih => exact ih
  | enter _ _ _ _ _ ih => simpa only [List.append_assoc, List.singleton_append] using ih

theorem Matched.record_return_agrees {I E : Type}
    {invoker : vave.continuation.protected.Invoker I E} {limited : desc.prepared.Limits}
    {observedResult : RecordObservation} {demand : Origin.Demand .record}
    {cursor priorPairs pauses retries contacts result journal ending}
    (matched : Matched (sort := .record) invoker limited observedResult demand cursor priorPairs pauses retries
      contacts result journal ending) :
    RecordReturnAgrees observedResult result.value ending.execution (priorPairs ++ contacts) :=
  matched.return_provenance.1

/-- Structural source adequacy applies to any context and result sort whose
demands have local native evidence. -/
theorem Matched.sourceRun {I E : Type} {context : List Origin.Ty} {sort : Origin.Ty}
    {invoker : vave.continuation.protected.Invoker I E} {limited : desc.prepared.Limits}
    {code : Origin.Code context sort} {env start cursor priorPairs pauses retries contacts result journal ending}
    {observedResult : Observation sort}
    (matched : Matched invoker limited observedResult (code.demand env start) cursor priorPairs pauses retries
      contacts result journal ending) :
    code.run env start = .ok ⟨result, journal, contacts.map Prod.fst⟩ := by
  have complete := matched.sourceSteps.completes
  rw [Origin.Code.complete_demand] at complete
  simpa [Origin.Demand.complete, Origin.Demand.prepend] using complete

/-- The final installed history is derived by applying the generated driver's
ledger theorem to each local run, including the actual receipt it installed. -/
theorem Matched.history {I E : Type} {sort : Origin.Ty}
    {invoker : vave.continuation.protected.Invoker I E} {limited : desc.prepared.Limits}
    {demand : Origin.Demand sort} {cursor priorPairs pauses retries contacts result journal ending}
    {observedResult : Observation sort}
    (matched : Matched invoker limited observedResult demand cursor priorPairs pauses retries contacts result journal ending)
    {prepared : Prepared} {owner : desc.Handle} {prior : List desc.prepared.Receipt}
    (aligned : cursor.HasHistory prepared owner prior) :
    StoppedAt prepared (prior ++ contacts.map Prod.snd) ending.execution := by
  induction matched generalizing prior with
  | done => simpa [Cursor.HasHistory] using aligned
  | retry _ _ _ ih => exact ih aligned
  | enter _ _ run _ _ ih =>
    simpa only [List.map_cons, List.append_assoc, List.singleton_append] using
      ih (after_history (run.end_at prepared owner prior aligned) _ _)

/-- Every completed match pairs the whole final source issuance list with
the actual receipts in the native execution. -/
theorem Matched.paired_history {I E : Type} {sort : Origin.Ty}
    {invoker : vave.continuation.protected.Invoker I E} {limited : desc.prepared.Limits}
    {observedResult : Observation sort} {demand : Origin.Demand sort}
    {cursor priorPairs pauses retries contacts result journal ending}
    (matched : Matched invoker limited observedResult demand cursor priorPairs pauses retries
      contacts result journal ending) :
    SourcePairs journal (priorPairs ++ contacts) ∧
      StoppedAt ending.execution.prepared ((priorPairs ++ contacts).map Prod.snd) ending.execution := by
  induction matched with
  | done _ source native _ => simpa using And.intro source native
  | retry _ _ _ ih => exact ih
  | enter _ _ _ _ _ ih => simpa only [List.append_assoc, List.singleton_append] using ih

private theorem vacant {prepared : Prepared} {owner : desc.Handle} {prior : List desc.prepared.Receipt}
    {residual : Residual} (cut : AtCut prepared owner prior residual) :
    Journal.receipt residual.journal residual.next = ok none := by
  rw [Receipt.journal_receipt _ _ _ cut.journal, cut.index]
  simp

/-- Every observed retry really paused on an empty slot and returned the same
residual, store and provider. -/
theorem Matched.retry_calls {I E : Type} {sort : Origin.Ty}
    {invoker : vave.continuation.protected.Invoker I E} {limited : desc.prepared.Limits}
    {demand : Origin.Demand sort} {cursor priorPairs pauses retries contacts result journal ending}
    {observedResult : Observation sort}
    (matched : Matched invoker limited observedResult demand cursor priorPairs pauses retries contacts result journal ending)
    {prepared : Prepared} {owner : desc.Handle} {prior : List desc.prepared.Receipt}
    (aligned : cursor.HasHistory prepared owner prior) :
    ∀ retry ∈ retries, retry.2.residual.next.val = retry.1.slot ∧
      Journal.receipt retry.2.residual.journal retry.2.residual.next = ok none ∧
      Residual.resume_with invoker retry.2.residual retry.2.store limited retry.2.provider =
        ok (.Paused .PrefixLimit retry.2.residual, retry.2.store, retry.2.provider) := by
  induction matched generalizing prior with
  | done => simp
  | retry matching denied rest ih =>
    intro retry member
    rcases List.mem_cons.mp member with same | later
    · subst retry
      exact ⟨matching.ordinal, vacant aligned, denied⟩
    · exact ih aligned _ later
  | enter _ _ run _ _ ih =>
    exact ih (after_history (run.end_at prepared owner prior aligned) _ _)

private theorem Segment.observation {I E : Type} {sort : Origin.Ty}
    {invoker : vave.continuation.protected.Invoker I E} {start : Live I}
    {limits : desc.prepared.Limits} {demand : Origin.Demand sort}
    {progress store provider attempts observed}
    (segment : Segment invoker start limits demand progress store provider attempts observed)
    {prepared : Prepared} {owner : desc.Handle} {history : List desc.prepared.Receipt}
    (ended : EndAt prepared owner history progress) {pause : Pause I E} (member : pause ∈ observed) :
    Matches pause.request pause.before ∧
      Journal.receipt pause.before.residual.journal pause.before.residual.next = ok none ∧
      invoker.invoke pause.before.provider pause.before.store
        (Desc.Source.primitive .Append pause.request.entry.capture)
        pause.before.residual.attempted pause.limits = ok (.Err pause.error, pause.afterProvider, pause.afterStore) ∧
      ResumePrefix invoker pause.limits start.residual start.store start.provider
        1 pause.before.residual pause.before.store pause.before.provider := by
  cases segment with
  | stopped => simp at member
  | paused reached next call =>
    have same := List.mem_singleton.mp member
    subst pause
    exact ⟨next, vacant ended.1, call, reached⟩

/-- Each initial pause is an actual refusal at the next source demand. Its
inputs follow one successful iteration of the same resume. Its outputs
supply the live cursor and its pending slot still has no receipt. -/
theorem Matched.pause_calls {I E : Type} {sort : Origin.Ty}
    {invoker : vave.continuation.protected.Invoker I E} {limited : desc.prepared.Limits}
    {demand : Origin.Demand sort} {cursor priorPairs pauses retries contacts result journal ending}
    {observedResult : Observation sort}
    (matched : Matched invoker limited observedResult demand cursor priorPairs pauses retries contacts result journal ending)
    {prepared : Prepared} {owner : desc.Handle} {prior : List desc.prepared.Receipt}
    (aligned : cursor.HasHistory prepared owner prior) :
    ∀ pause ∈ pauses, Matches pause.request pause.before ∧
      Journal.receipt pause.before.residual.journal pause.before.residual.next = ok none ∧
      invoker.invoke pause.before.provider pause.before.store
        (Desc.Source.primitive .Append pause.request.entry.capture)
        pause.before.residual.attempted pause.limits = ok (.Err pause.error, pause.afterProvider, pause.afterStore) ∧
      ∃ (request : Origin.Request) (start : Live I), Matches request start ∧
        ResumePrefix invoker pause.limits start.residual start.store start.provider
          1 pause.before.residual pause.before.store pause.before.provider := by
  induction matched generalizing prior with
  | done => simp
  | retry _ _ _ ih => exact ih aligned
  | enter matching _ run segment _ ih =>
    have ended := run.end_at prepared owner prior aligned
    intro pause member
    rcases List.mem_append.mp member with first | later
    · obtain ⟨next, empty, call, reached⟩ := segment.observation ended first
      exact ⟨next, empty, call, _, _, matching, reached⟩
    · exact ih (after_history ended _ _) pause later

private theorem call_head {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    {limits : desc.prepared.Limits} {cut : Live I} {progress store provider receipt attempts request}
    (run : Run invoker limits cut.residual cut.store cut.provider progress store provider [receipt] attempts)
    (matching : Matches request cut) :
    ∃ nextStore nextProvider,
      invoker.invoke cut.provider cut.store (Desc.Source.primitive .Append request.entry.capture)
        cut.residual.attempted limits = ok (.Ok receipt, nextProvider, nextStore) := by
  obtain ⟨_, _, _, _, nextStore, nextProvider, reached, _, pending, entered⟩ :=
    run.committed_call_at (offset := 0) (receipt := receipt) rfl
  cases reached
  rw [matching.pending] at pending
  cases Result.ok.inj pending
  exact ⟨nextStore, nextProvider, entered⟩

/-- Each paired receipt came from the corresponding actual Append and is still
installed at the source commit's ordinal in the final native journal. -/
theorem Matched.entered_calls {I E : Type} {sort : Origin.Ty}
    {invoker : vave.continuation.protected.Invoker I E} {limited : desc.prepared.Limits}
    {demand : Origin.Demand sort} {cursor priorPairs pauses retries contacts result journal ending}
    {observedResult : Observation sort}
    (matched : Matched invoker limited observedResult demand cursor priorPairs pauses retries contacts result journal ending)
    {prepared : Prepared} {owner : desc.Handle} {prior : List desc.prepared.Receipt}
    (aligned : cursor.HasHistory prepared owner prior) :
    ∀ contact ∈ contacts, Retains contact.1 contact.2 ∧
      ∃ (cut : Live I) (limits : desc.prepared.Limits) (nextStore : desc.Store) (nextProvider : I),
        cut.residual.next.val = contact.1.anchor.slot ∧
        Residual.pending cut.residual = ok (Desc.Source.primitive .Append contact.1.entry.capture) ∧
        invoker.invoke cut.provider cut.store (Desc.Source.primitive .Append contact.1.entry.capture)
          cut.residual.attempted limits = ok (.Ok contact.2, nextProvider, nextStore) ∧
        Journal.receipt ending.execution.journal cut.residual.next = ok (some contact.2) := by
  induction matched generalizing prior with
  | done => simp
  | retry _ _ _ ih => exact ih aligned
  | @enter request resume cut limits progress store provider receipt attempts observedPauses priorPairs pauses retries contacts result journal ending
      matching snapshot run _ rest ih =>
    have atCut : AtCut prepared owner prior cut.residual := aligned
    have next := after_history (run.end_at prepared owner prior atCut) store provider
    intro contact member
    rcases List.mem_cons.mp member with same | tail
    · subst contact
      obtain ⟨nextStore, nextProvider, invoked⟩ := call_head run matching
      refine ⟨snapshot, cut, limits, nextStore, nextProvider, matching.ordinal, matching.pending, invoked, ?_⟩
      have final := rest.history next
      rw [Receipt.journal_receipt _ _ _ final.2.1, atCut.index]
      simp [List.append_assoc]
    · exact ih next _ tail

/-- Local obligations of a plan for the successful fragment. Each actual
receipt extends the paired prefix. Termination checks the source receipt
origins and any designated native record observation on that prefix. -/
structure CutLaws {I E : Type} {sort : Origin.Ty}
    (invoker : vave.continuation.protected.Invoker I E) (limited : desc.prepared.Limits)
    (observedResult : Observation sort)
    (waits : Origin.Commit → Nat) (pausesAt : Origin.Commit → List (Pause I E))
    (related : List Contact → Origin.Demand sort → Cursor I → Prop) : Prop where
  finish : ∀ {priorPairs result journal cursor}, related priorPairs (.done result journal) cursor →
    ∃ ending, cursor = .finished ending ∧ ending.execution.stop = .Completed ∧
      ReturnProvenance observedResult result ending.execution priorPairs
  advance : ∀ {priorPairs request resume cursor}, related priorPairs (.request request resume) cursor →
    ∃ cut limits progress store provider receipt attempts, cursor = .live cut ∧ Matches request cut ∧
      Retains request.commit receipt ∧
      (0 < waits request.commit → Residual.resume_with invoker cut.residual cut.store limited cut.provider =
        ok (.Paused .PrefixLimit cut.residual, cut.store, cut.provider)) ∧
      Run invoker limits cut.residual cut.store cut.provider progress store provider [receipt] attempts ∧
      Segment invoker cut limits (resume ()) progress store provider attempts (pausesAt request.commit) ∧
      related (priorPairs ++ [(request.commit, receipt)]) (resume ()) (Cursor.after progress store provider)

private theorem repeatRetry {I E : Type} {sort : Origin.Ty}
    {invoker : vave.continuation.protected.Invoker I E} {limited : desc.prepared.Limits}
    {observedResult : Observation sort}
    {request resume cut priorPairs pauses retries contacts result journal ending}
    (matching : Matches request cut)
    (rest : Matched invoker limited observedResult (.request request resume) (.live cut)
      priorPairs pauses retries contacts result journal ending) (count : Nat)
    (denied : 0 < count → Residual.resume_with invoker cut.residual cut.store limited cut.provider =
      ok (.Paused .PrefixLimit cut.residual, cut.store, cut.provider)) :
    Matched invoker limited observedResult (.request request resume) (.live cut)
      priorPairs pauses (List.replicate count (request.commit.anchor, cut) ++ retries)
      contacts result journal ending := by
  induction count with
  | zero => exact rest
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    exact .retry matching (denied (by omega)) (ih (fun _ => denied (by omega)))

/-- The plan relation holds at the actual cut of each retry. -/
def RetryCuts {I : Type} {sort : Origin.Ty}
    (related : List Contact → Origin.Demand sort → Cursor I → Prop) (retries : List (Retry I)) : Prop :=
  ∀ retry ∈ retries, ∃ priorPairs request resume,
    request.commit.anchor = retry.1 ∧ related priorPairs (.request request resume) (.live retry.2)

private theorem drive {I E : Type} {sort : Origin.Ty}
    {invoker : vave.continuation.protected.Invoker I E} {limited : desc.prepared.Limits}
    {observedResult : Observation sort} {waits pausesAt related}
    (laws : CutLaws invoker limited observedResult waits pausesAt related)
    {demand : Origin.Demand sort} {cursor priorPairs} (aligned : related priorPairs demand cursor)
    {prepared : Prepared} {owner : desc.Handle} {start : Origin.Journal}
    (atJournal : Origin.Demand.AtJournal start demand)
    (paired : PairedHistory prepared owner start cursor priorPairs)
    {output : Origin.Execution sort} (source : demand.complete = .ok output) :
    ∃ retries contacts ending,
      Matched invoker limited observedResult demand cursor priorPairs (output.events.flatMap pausesAt)
        retries contacts output.result output.finish ending ∧
      contacts.map Prod.fst = output.events ∧
      retries.map Prod.fst = output.events.flatMap (fun c => List.replicate (waits c) c.anchor) ∧
      related (priorPairs ++ contacts) (.done output.result output.finish) (.finished ending) ∧
      RetryCuts related retries ∧
      PairedHistory prepared owner output.finish (.finished ending) (priorPairs ++ contacts) := by
  induction demand generalizing cursor output priorPairs start with
  | done result journal =>
    obtain ⟨ending, rfl, completed, agrees⟩ := laws.finish aligned
    cases atJournal
    cases source
    have stopped : StoppedAt prepared (priorPairs.map Prod.snd) ending.execution := paired.native
    have actual : StoppedAt ending.execution.prepared (priorPairs.map Prod.snd) ending.execution := by
      rw [stopped.1]
      exact stopped
    exact ⟨[], [], ending, .done completed paired.source actual agrees, rfl, rfl,
      by simpa using aligned, by simp [RetryCuts], by simpa using paired⟩
  | refused => cases source
  | request req resume ih =>
    cases atJournal with
    | request _ _ sourceNext =>
      obtain ⟨cut, limits, progress, store, provider, receipt, attempts, rfl,
        matching, retained, denied, entered, segment, next⟩ := laws.advance aligned
      have ended := entered.end_at prepared owner _ paired.native
      have nextPaired : PairedHistory prepared owner (req.before.append req.entry)
          (Cursor.after progress store provider) (priorPairs ++ [(req.commit, receipt)]) := by
        refine ⟨paired.source.append req.entry receipt retained, ?_⟩
        simpa only [List.map_append, List.map_cons, List.map_nil] using after_history ended store provider
      cases tail : (resume ()).complete with
      | error rejection => simp [Origin.Demand.complete, tail, Origin.Demand.prepend] at source
      | ok suffix =>
        obtain ⟨retries, contacts, ending, rest, events, counts, finished, retried, finalPairs⟩ :=
          ih () next sourceNext nextPaired tail
        simp only [Origin.Demand.complete, tail, Origin.Demand.prepend, Except.ok.injEq] at source
        subst output
        refine ⟨_, _, ending, repeatRetry matching (.enter matching retained entered segment rest) _ denied,
          ?_, ?_, ?_, ?_, ?_⟩
        · simp [events]
        · simp [counts]
        · simpa only [List.append_assoc, List.singleton_append] using finished
        · intro retry seen
          rcases List.mem_append.mp seen with first | later
          · rw [(List.mem_replicate.mp first).2]
            exact ⟨priorPairs, req, resume, rfl, aligned⟩
          · exact retried retry later
        · simpa only [List.append_assoc, List.singleton_append] using finalPairs

/-- Structural source adequacy and local cut laws construct a native witness
for any successful open term. Each scheduled denial has its source anchor,
and the terminal provenance is certified against the actual paired prefix. -/
theorem CutLaws.realize {I E : Type} {context : List Origin.Ty} {sort : Origin.Ty}
    {invoker : vave.continuation.protected.Invoker I E} {limited : desc.prepared.Limits}
    {observedResult : Observation sort} {waits pausesAt related}
    (laws : CutLaws invoker limited observedResult waits pausesAt related)
    (code : Origin.Code context sort) (env : Origin.Env context) (start : Origin.Journal)
    {cursor priorPairs} (aligned : related priorPairs (code.demand env start) cursor)
    {prepared : Prepared} {owner : desc.Handle}
    (paired : PairedHistory prepared owner start cursor priorPairs) {output}
    (source : code.run env start = .ok output) :
    ∃ retries contacts ending,
      Matched invoker limited observedResult (code.demand env start) cursor priorPairs
        (output.events.flatMap pausesAt) retries contacts output.result output.finish ending ∧
      contacts.map Prod.fst = output.events ∧
      retries.map Prod.fst = output.events.flatMap (fun c => List.replicate (waits c) c.anchor) ∧
      related (priorPairs ++ contacts) (.done output.result output.finish) (.finished ending) ∧
      RetryCuts related retries ∧
      PairedHistory prepared owner output.finish (.finished ending) (priorPairs ++ contacts) :=
  drive laws aligned (code.demand_atJournal env start) paired ((code.complete_demand env start).trans source)

private def useLast : Origin.Endpoint → Bool
  | .first => false
  | .last => true

private def fieldIndex : Origin.Endpoint → Usize
  | .first => 0#usize
  | .last => 1#usize

abbrev FieldReplay (endpoint : Origin.Endpoint) (capture : Bool) :=
  Examples.Replay false capture (useLast endpoint)

private def emptyJournal (invocation : Nat) : Origin.Journal :=
  ⟨invocation, []⟩

private def firstRequest (selection : Origin.Selection) (capture : Bool) (invocation : Nat) : Origin.Request :=
  ⟨[], .empty, emptyJournal invocation, selection.entry capture⟩

private def nextRequest (selection : Origin.Selection) (endpoint : Origin.Endpoint) (capture : Bool)
    (invocation : Nat) : Origin.Request :=
  let first := firstRequest selection capture invocation
  let bit := endpoint.select (Origin.borrowed first.commit)
  let bound : Origin.Binding := ⟨selection.display, some first.commit⟩
  ⟨[.bit, .binding], .cons bit (.cons bound .empty), first.before.append first.entry, selection.entry bit⟩

private def middleCut {endpoint capture} (native : FieldReplay endpoint capture) : Live Unit :=
  ⟨native.paused, native.middle, ()⟩

private def closedContacts (selection : Origin.Selection) {endpoint capture} (invocation : Nat)
    (native : FieldReplay endpoint capture) : List Contact :=
  [((firstRequest selection capture invocation).commit, native.first),
    ((nextRequest selection endpoint capture invocation).commit, native.second)]

private theorem operand_at_request {selection : Origin.Selection} (short : selection.display = .short)
    (endpoint : Origin.Endpoint) (capture : Bool) (invocation : Nat) :
    Examples.operand false capture (useLast endpoint) =
      (nextRequest selection endpoint capture invocation).entry.capture := by
  change _ = endpoint.select (Origin.borrowed ((firstRequest selection capture invocation).commit))
  rw [Origin.Endpoint.select_short _ _ short]
  cases endpoint <;> rfl

private inductive EndpointCuts (first second : Origin.Request) (output : Origin.Execution .record)
    (firstReceipt secondReceipt : desc.prepared.Receipt) (initial middle : Live Unit) (ending : Finished Unit) :
    List Contact → Origin.Demand .record → Cursor Unit → Prop where
  | start : EndpointCuts first second output firstReceipt secondReceipt initial middle ending
      [] (.request first (fun () => .request second (fun () => .done output.result output.finish))) (.live initial)
  | paused : EndpointCuts first second output firstReceipt secondReceipt initial middle ending
      [(first.commit, firstReceipt)] (.request second (fun () => .done output.result output.finish)) (.live middle)
  | finished : EndpointCuts first second output firstReceipt secondReceipt initial middle ending
      [(first.commit, firstReceipt), (second.commit, secondReceipt)]
      (.done output.result output.finish) (.finished ending)

private def waitsAtTail (count : Nat) (commit : Origin.Commit) : Nat :=
  if commit.anchor.slot = 1 then count else 0

private def closedPause (selection : Origin.Selection) {endpoint capture} (invocation : Nat)
    (native : FieldReplay endpoint capture) : Pause Unit Unit :=
  ⟨nextRequest selection endpoint capture invocation, middleCut native,
    native.middle, (), Examples.small, .PrefixLimit⟩

private def closedPauses (pause : Pause Unit Unit) (commit : Origin.Commit) : List (Pause Unit Unit) :=
  if commit.anchor.slot = 0 then [pause] else []

/-- The closed program runs from empty source and native journals. Every
observed retry keeps the same next ordinal and exact paused inputs. The
initial denial is recorded even when the retry schedule is empty. -/
structure Closed (selection : Origin.Selection) (endpoint : Origin.Endpoint)
    (capture : Bool) (invocation : Nat) (count : Nat := 2) where
  native : FieldReplay endpoint capture
  before : desc.Store
  matched : let output := Origin.endpointExecution endpoint capture selection (emptyJournal invocation)
    Matched (sort := .record) Examples.invoker Examples.small ⟨0#usize, native.value⟩
      ((Origin.endpointProgram endpoint capture selection).demand .empty (emptyJournal invocation))
      (.live ⟨native.start, before, ()⟩) []
      [closedPause selection invocation native]
      (List.replicate count (⟨invocation, 1⟩, middleCut native))
      (closedContacts selection invocation native)
      output.result output.finish ⟨native.execution, native.after, ()⟩

/-- The forward theorem realizes the checked endpoint program with any finite
number of retries at its second demand. -/
theorem closed_exists_with_retries (selection : Origin.Selection) (short : selection.display = .short)
    (endpoint : Origin.Endpoint) (capture : Bool) (invocation count : Nat) :
    Nonempty (Closed selection endpoint capture invocation count) := by
  obtain ⟨native⟩ := Examples.native_field_pause_resume false capture (useLast endpoint)
  obtain ⟨before, started⟩ : ∃ before,
      Run Examples.invoker Examples.small native.start before () (.Paused .PrefixLimit native.paused)
        native.middle () [native.first] 2 := ⟨_, native.pauseRun⟩
  let first := firstRequest selection capture invocation
  let second := nextRequest selection endpoint capture invocation
  let initial : Live Unit := ⟨native.start, before, ()⟩
  let middle := middleCut native
  let ending : Finished Unit := ⟨native.execution, native.after, ()⟩
  let output := Origin.endpointExecution endpoint capture selection (emptyJournal invocation)
  let code := Origin.endpointProgram endpoint capture selection
  let related := EndpointCuts first second output native.first native.second initial middle ending
  let observedResult : Observation .record := ⟨0#usize, native.value⟩
  have firstMatched : Matches first initial :=
    ⟨native.startCut.index, native.firstPending⟩
  have selected := operand_at_request short endpoint capture invocation
  have secondMatched : Matches second (middleCut native) := by
    refine ⟨native.cut.index, ?_⟩
    rw [← selected]
    exact native.stillPending
  have firstSnapshot : Retains first.commit native.first :=
    ⟨native.snapshot, native.snapshotResource, native.snapshotContents⟩
  have secondSnapshot : Retains second.commit native.second := by
    refine ⟨native.secondSnapshot, native.secondResource, ?_⟩
    rw [native.secondContents, selected]
    rfl
  let pause := closedPause selection invocation native
  have firstSegment : Segment Examples.invoker initial Examples.small
      (.request second (fun () => .done output.result output.finish))
      (.Paused .PrefixLimit native.paused) native.middle () 2 [pause] := by
    obtain ⟨observed, evidence⟩ := Segment.of_run (start := initial) started (demand :=
      .request second (fun () => .done output.result output.finish)) (by
        intro error residual same
        cases same
        exact ⟨second, _, rfl, secondMatched⟩)
    cases evidence with
    | @paused _ _ _ before current _ _ _ reached matching call =>
      have unchanged : native.middle = before :=
        Desc.Vave.Protected.factory_denial _ _ _ _ _ _ _ _ _ call
      subst before
      cases current
      exact .paused reached matching call
  have paused := started.end_at native.start.prepared native.start.attempted [] native.startCut
  have stopped : StoppedAt native.start.prepared [native.first, native.second] native.execution :=
    native.resumeRun.end_at native.start.prepared native.start.attempted [native.first] paused.1
  have installed : Journal.receipt native.execution.journal 0#usize = ok (some native.first) :=
    Receipt.journal_receipt _ _ _ stopped.2.1 0#usize
  have entries : Observes native.value native.first output.result.value.2.entries.ordered := by
    rw [Origin.Readout.ordered]
    change Observes _ _ (selection.display.receiptEntries capture)
    rw [short]
    exact native.observes
  have agreement : ReturnProvenance observedResult output.result native.execution (closedContacts selection invocation native) := by
    refine ⟨?_, by simp [OriginAgrees, output, Origin.endpointExecution]⟩
    change PairedReceipt native.execution _ _ 0#usize native.value.witness ∧
      Execution.record_for_tail native.execution 0#usize = ok (some native.value) ∧
      Observes native.value native.value.witness _
    rw [native.observes.witness]
    exact ⟨⟨rfl, rfl, firstSnapshot, installed⟩, native.readAfter, entries⟩
  have laws : CutLaws Examples.invoker Examples.small observedResult (waitsAtTail count) (closedPauses pause) related := by
    constructor
    · intro priorPairs result journal cursor atDone
      cases atDone
      exact ⟨ending, rfl, native.complete, agreement⟩
    · intro priorPairs request resume cursor atRequest
      cases atRequest with
      | start =>
        refine ⟨initial, Examples.small, _, native.middle, (), native.first, 2,
          rfl, firstMatched, firstSnapshot, ?_, started, firstSegment, .paused⟩
        intro impossible
        change 0 < 0 at impossible
        omega
      | paused =>
        exact ⟨middle, Examples.large, _, native.after, (), native.second, 1,
          rfl, secondMatched, secondSnapshot, fun _ => native.denied, native.resumeRun, .stopped, .finished⟩
  have atStart : related [] (code.demand .empty (emptyJournal invocation)) (.live initial) := by
    dsimp only [code]
    rw [Origin.endpointProgram_demand]
    exact .start
  have paired : PairedHistory native.start.prepared native.start.attempted
      (emptyJournal invocation) (.live initial) [] := ⟨.empty invocation, native.startCut⟩
  obtain ⟨retries, contacts, reached, matched, _, scheduled, completed, retryCuts, _⟩ := laws.realize code
    .empty (emptyJournal invocation) atStart paired (Origin.endpointProgram_run _ _ _ _)
  obtain ⟨exactContacts, finished⟩ : contacts = closedContacts selection invocation native ∧ reached = ending := by
    cases completed
    exact ⟨rfl, rfl⟩
  subst reached
  have retryAnchors : retries.map Prod.fst = List.replicate count (⟨invocation, 1⟩ : Origin.Anchor) := by
    change _ = List.replicate (waitsAtTail count first.commit) first.commit.anchor ++
      (List.replicate (waitsAtTail count second.commit) second.commit.anchor ++ []) at scheduled
    change _ = [] ++ (List.replicate count (⟨invocation, 1⟩ : Origin.Anchor) ++ []) at scheduled
    simpa using scheduled
  have exactRetries : retries = List.replicate count (⟨invocation, 1⟩, middle) := by
    refine List.eq_replicate_iff.mpr ⟨?_, ?_⟩
    · simpa only [List.length_map, List.length_replicate] using congrArg List.length retryAnchors
    · intro retry member
      rcases retry with ⟨anchor, cut⟩
      have projected : anchor ∈ retries.map Prod.fst := List.mem_map_of_mem member
      rw [retryAnchors] at projected
      have same := (List.mem_replicate.mp projected).2
      obtain ⟨priorPairs, request, resume, observed, atCut⟩ := retryCuts (anchor, cut) member
      change request.commit.anchor = anchor at observed
      change EndpointCuts first second output native.first native.second initial middle ending
        priorPairs (.request request resume) (.live cut) at atCut
      cases atCut with
      | start =>
        have impossible := congrArg Origin.Anchor.slot (observed.trans same)
        change 0 = 1 at impossible
        omega
      | paused => exact Prod.ext same rfl
  rw [exactRetries, exactContacts] at matched
  change Matched Examples.invoker Examples.small observedResult _ _ [] [pause] _ _ _ _ _ at matched
  exact ⟨⟨native, before, matched⟩⟩

/-- The checked closed program observes the initial pause and two scheduled
retries at either field selection and either captured bit. -/
theorem closed_exists (selection : Origin.Selection) (short : selection.display = .short)
    (endpoint : Origin.Endpoint) (capture : Bool) (invocation : Nat) :
    Nonempty (Closed selection endpoint capture invocation) :=
  closed_exists_with_retries selection short endpoint capture invocation 2

namespace Closed

theorem sourceRun {selection endpoint capture invocation count}
    (closed : Closed selection endpoint capture invocation count) :
    (Origin.endpointProgram endpoint capture selection).run .empty (emptyJournal invocation) =
      .ok (Origin.endpointExecution endpoint capture selection (emptyJournal invocation)) :=
  closed.matched.sourceRun

/-- The first native resume attempts slot one immediately after the first
commit. This invocation is present even when there are zero scheduled retries. -/
theorem initial_pause {selection endpoint capture invocation count}
    (closed : Closed selection endpoint capture invocation count) :
    let native := closed.native
    let request := nextRequest selection endpoint capture invocation
    native.paused.next.val = 1 ∧
      Journal.receipt native.paused.journal native.paused.next = ok none ∧
      Examples.invoker.invoke () native.middle (Desc.Source.primitive .Append request.entry.capture)
        native.paused.attempted Examples.small = ok (.Err .PrefixLimit, (), native.middle) := by
  obtain ⟨matching, empty, denied, _⟩ := closed.matched.pause_calls closed.native.startCut
    (closedPause selection invocation closed.native) (by simp)
  exact ⟨matching.ordinal, empty, denied⟩

/-- The actual checked selector and saved pending operand agree with the
second demand, and this is the program invoked after the ceiling increases. -/
theorem selected_call {selection endpoint capture invocation count}
    (closed : Closed selection endpoint capture invocation count) (short : selection.display = .short) :
    let native := closed.native
    let bit := (nextRequest selection endpoint capture invocation).entry.capture
    get_record native.value (fieldIndex endpoint) = ok (some bit) ∧
      Prepared.selected native.paused.prepared 0#usize native.first = ok bit ∧
      native.paused.selected = bit ∧
      Residual.pending native.paused = ok (Desc.Source.primitive .Append bit) ∧
      Examples.invoker.invoke () native.middle (Desc.Source.primitive .Append bit)
        native.paused.attempted Examples.large = ok (.Ok native.second, (), native.after) := by
  dsimp only
  rw [← operand_at_request short]
  refine ⟨?_, closed.native.selected, closed.native.savedOperand, closed.native.stillPending,
    closed.native.secondCall⟩
  exact (closed.native.observes.get _).trans (by cases endpoint <;> rfl)

/-- Reusing the same two commits and the same native observation cannot
certify a return from the newer lexical receipt. -/
theorem latest_return_refused {selection endpoint capture invocation count}
    (closed : Closed selection endpoint capture invocation count) :
    let native := closed.native
    let latest := (nextRequest selection endpoint capture invocation).commit
    ¬ RecordReturnAgrees ⟨0#usize, native.value⟩ (Origin.borrowed latest)
      native.execution (closedContacts selection invocation native) := by
  dsimp only
  intro substituted
  have wrongOrdinal := substituted.1.ordinal
  change 0 = 1 at wrongOrdinal
  omega

/-- The retained read uses the first source commit and its actual native
receipt. The installed ordinal follows from the generic matched-run fold. -/
theorem readout {selection endpoint capture invocation count}
    (closed : Closed selection endpoint capture invocation count) (_short : selection.display = .short) :
    let native := closed.native
    let output := Origin.endpointExecution endpoint capture selection (emptyJournal invocation)
    output.result.value.1.anchor = ⟨invocation, 0⟩ ∧
      Residual.record_for_tail native.paused 0#usize = ok (some native.value) ∧
      Execution.record_for_tail native.execution 0#usize = ok (some native.value) ∧
      Journal.receipt native.execution.journal 0#usize = ok (some native.value.witness) ∧
      Journal.receipt native.execution.journal 1#usize ≠ ok (some native.value.witness) ∧
      Observes native.value native.first output.result.value.2.entries.ordered := by
  let native := closed.native
  have installed := closed.matched.history native.startCut
  have second := Receipt.journal_receipt _ _ _ installed.2.1 1#usize
  have terminal := closed.matched.record_return_agrees
  refine ⟨rfl, native.read, terminal.2.1, terminal.1.installed, ?_, ?_⟩
  · intro substituted
    have active : Journal.receipt native.execution.journal 1#usize = ok (some native.second) := second
    have same := Option.some.inj (Result.ok.inj (substituted.symm.trans active))
    have visible := native.observes
    rw [← visible.witness, same] at visible
    exact native.wrongReceipt visible
  · rw [← native.observes.witness]
    exact terminal.2.2

end Closed

end Minerva.Verification.NestedLetReplay

/-- info: 'Minerva.Verification.NestedLetReplay.Matched.sourceSteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.Matched.sourceSteps

/-- info: 'Minerva.Verification.NestedLetReplay.Matched.sourceRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.Matched.sourceRun

/-- info: 'Minerva.Verification.NestedLetReplay.Matched.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.Matched.history

/-- info: 'Minerva.Verification.NestedLetReplay.Matched.retry_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.Matched.retry_calls

/-- info: 'Minerva.Verification.NestedLetReplay.Matched.entered_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.Matched.entered_calls

/-- info: 'Minerva.Verification.NestedLetReplay.CutLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.CutLaws

/-- info: 'Minerva.Verification.NestedLetReplay.CutLaws.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.CutLaws.realize

/-- info: 'Minerva.Verification.NestedLetReplay.closed_exists_with_retries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.closed_exists_with_retries

/-- info: 'Minerva.Verification.NestedLetReplay.closed_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.closed_exists

/-- info: 'Minerva.Verification.NestedLetReplay.Closed.sourceRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.Closed.sourceRun

/-- info: 'Minerva.Verification.NestedLetReplay.Closed.selected_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.Closed.selected_call

/-- info: 'Minerva.Verification.NestedLetReplay.Closed.readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.Closed.readout

/-- info: 'Minerva.Verification.NestedLetReplay.Segment.of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.Segment.of_run

/-- info: 'Minerva.Verification.NestedLetReplay.Matched.pause_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.Matched.pause_calls

/-- info: 'Minerva.Verification.NestedLetReplay.Closed.initial_pause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.Closed.initial_pause

/-- info: 'Minerva.Verification.NestedLetReplay.ReturnProvenance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.ReturnProvenance

/-- info: 'Minerva.Verification.NestedLetReplay.Matched.return_provenance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.Matched.return_provenance

/-- info: 'Minerva.Verification.NestedLetReplay.Closed.latest_return_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.Closed.latest_return_refused

/-- info: 'Minerva.Verification.NestedLetReplay.SourcePairs.contact_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.SourcePairs.contact_at

/-- info: 'Minerva.Verification.NestedLetReplay.Matched.paired_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.Matched.paired_history

/-- info: 'Minerva.Verification.NestedLetReplay.RecordReturnAgrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.RecordReturnAgrees

/-- info: 'Minerva.Verification.NestedLetReplay.Matched.record_return_agrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.NestedLetReplay.Matched.record_return_agrees
