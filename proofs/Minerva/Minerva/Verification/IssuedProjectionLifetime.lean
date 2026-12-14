import Minerva.Transition.ObservationCoding
import Minerva.Verification.IssuedProjectionSpace
import Minerva.Verification.ReceiptEndpointReplay

/-! The pending operand of the actual rooted Short execution can carry an issued
historical projection until entry. Copying at the last permitted read preserves
the projection when that input expires. -/

namespace Minerva.Verification.IssuedProjectionLifetime

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence
open Minerva.Experiments.FutureEvidence.GateSource
open Minerva.Transition.ObservationCoding
open Minerva.Verification.IssuedProjection
open Minerva.Verification.IssuedProjectionSpace
open Minerva.Verification.Vave.ReceiptIndexedBind
open Minerva.Verification.VavSequenceFamily

private def pendingAppendOperand (residual : Residual) : Option Bool :=
  match pendingAppendLiteral residual with
  | .ok operand => operand
  | _ => none

/-- The actual pending operand of an authenticated last-field Short run. -/
def shortPendingOperand {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation) : Option Bool :=
  pendingAppendOperand run.native.paused

theorem pending_operand_eq {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation) :
    shortPendingOperand run = some (!capture) := by
  rw [shortPendingOperand, pendingAppendOperand, (short_pending_operand run).1, (short_pending_operand run).2]

theorem pending_read_exact {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation) (endpoint : Origin.Endpoint) :
    ((shortPendingOperand run).map Bool.not).map endpoint.shortBit = some (run.view.read endpoint) := by
  rw [pending_operand_eq run]
  cases endpoint <;> simp [Origin.Endpoint.shortBit, run.projections.1, run.projections.2.1]

/-- Copy the historical scalar from the authenticated pending request before
resuming that same cut with its store. The reader applies `Endpoint.shortBit`
to the scalar and the requested endpoint. -/
def resumeWithLastRead {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation) :
    Result (Option Bool × (Progress Unit × desc.Store × Unit)) := do
  let copied := (shortPendingOperand run).map Bool.not
  let result ← Residual.resume_with Examples.invoker run.native.paused run.native.middle Examples.large ()
  ok (copied, result)

/-- Under the actual two-denial schedule the last retry returns the very same
pending cut, and the next resume commits exactly one new write. After entry,
the copied bit answers both historical selectors for slot zero. -/
theorem actual_short_handoff {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation) :
    let native := run.native
    ReceiptEndpointReplay.resumeAfterDenials Examples.invoker Examples.small Examples.large 2
      native.paused native.middle () = ok (some
        ([(native.paused, native.middle, ()), (native.paused, native.middle, ())],
          (.Stopped native.execution, native.after, ()))) ∧
    Journal.receipt native.paused.journal 1#usize = ok none ∧
    resumeWithLastRead run =
      ok (some capture, .Stopped native.execution, native.after, ()) ∧
    native.after.trace.val = [.Write 0#usize capture, .Write 0#usize (!capture)] ∧
    Execution.record_for_tail native.execution 0#usize = ok (some native.value) ∧
    Journal.receipt native.execution.journal 1#usize = ok (some native.second) ∧
    ∀ endpoint, get_record native.value (fieldIndex endpoint) = ok (some (endpoint.shortBit capture)) := by
  let native := run.native
  have emptySlot : Journal.receipt native.paused.journal 1#usize = ok none :=
    Receipt.journal_receipt _ _ _ native.cut.journal 1#usize
  have retries := ReceiptEndpointReplay.resumeAfterDenials_stable native.denied native.resumeRun.emitted 2
  have copied : (shortPendingOperand run).map Bool.not = some capture := by
    rw [pending_operand_eq run]
    simp
  refine ⟨retries, emptySlot, ?_, native.writes.2, native.readAfter, native.order.2, ?_⟩
  · change resumeWithLastRead run =
      ok (some capture, .Stopped native.execution, native.after, ())
    rw [resumeWithLastRead, run.native.resumeRun.emitted, bind_tc_ok, copied]
  · intro endpoint
    have read := (run.getter endpoint).2
    cases endpoint
    · simpa [Origin.Endpoint.shortBit, run.projections.1] using read
    · simpa [Origin.Endpoint.shortBit, run.projections.2.1] using read

/-- A reachable first-field replay resumes successfully, but complementing its
pending operand gives the wrong first field. A last-field run for the same
capture cannot certify that paused residual. -/
theorem first_field_replay_refutes_raw_handoff (capture : Bool) :
    ∃ native : Examples.Replay false capture false,
      pendingAppendLiteral native.paused = ok (some capture) ∧
      Residual.resume_with Examples.invoker native.paused native.middle Examples.large () =
        ok (.Stopped native.execution, native.after, ()) ∧
      Residual.record_for_tail native.paused 0#usize = ok (some native.value) ∧
      get_record native.value (fieldIndex .first) = ok (some capture) ∧
      (∀ operand, pendingAppendLiteral native.paused = ok (some operand) →
        get_record native.value (fieldIndex .first) ≠ ok (some (!operand))) ∧
      ∀ (selection : Origin.Selection) (invocation : Nat)
        (run : ShortIssuedRun selection capture invocation), run.native.paused ≠ native.paused := by
  obtain ⟨native⟩ := Examples.native_field_pause_resume false capture false
  have pending : pendingAppendLiteral native.paused = ok (some capture) := by
    rw [pendingAppendLiteral, native.stillPending, bind_tc_ok]
    rfl
  have historical : get_record native.value (fieldIndex .first) = ok (some capture) :=
    (native.observes.get _).trans rfl
  have opposite : capture ≠ !capture := by cases capture <;> decide
  refine ⟨native, pending, native.resumeRun.emitted, native.read, historical, ?_, ?_⟩
  · intro operand literal wrong
    have same := Option.some.inj (Result.ok.inj (pending.symm.trans literal))
    subst operand
    exact opposite (Option.some.inj (Result.ok.inj (historical.symm.trans wrong)))
  · intro selection invocation run same
    have lastRead : pendingAppendLiteral run.native.paused = ok (some (!capture)) := by
      rw [(short_pending_operand run).1, (short_pending_operand run).2]
    rw [same] at lastRead
    exact opposite (Option.some.inj (Result.ok.inj (pending.symm.trans lastRead)))

/-- Read slot one of the checked two-append Short execution. Its second
successful receipt's resource prefix ends with that append's operand. -/
def shortSecondOperand {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation) : Option Bool :=
  match Execution.receipt run.native.execution 1#usize with
  | .ok (some receipt) =>
    match receipt.outcome.tag with
    | .Ok => receipt.outcome.resource.bind (fun snapshot => snapshot.prefix.val.getLast?)
    | _ => none
  | _ => none

/-- A decoder with access to Short's second installed receipt can recover the
historical projection of its first producing occurrence. -/
theorem actual_short_second_receipt_read {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation) (endpoint : Origin.Endpoint) :
    Execution.receipt run.native.execution 1#usize = ok (some run.native.second) ∧
    run.native.second.outcome.tag = .Ok ∧
    shortSecondOperand run = some (!capture) ∧
    ((shortSecondOperand run).map Bool.not).map endpoint.shortBit = some (run.view.read endpoint) := by
  let native := run.native
  have ended := native.resumeRun.end_at _ _ _ native.cut
  change Minerva.Verification.Vave.Sequence.StoppedAt native.start.prepared [native.first, native.second]
    native.execution at ended
  unfold Minerva.Verification.Vave.Sequence.StoppedAt at ended
  rw [native.complete] at ended
  have tagged := ended.2.2.2 native.second (by simp)
  have installed : Execution.receipt native.execution 1#usize = ok (some native.second) := native.order.2
  have copied : shortSecondOperand run = some (!capture) := by
    unfold shortSecondOperand
    change (match Execution.receipt native.execution 1#usize with
      | .ok (some receipt) =>
        match receipt.outcome.tag with
        | .Ok => receipt.outcome.resource.bind (fun snapshot => snapshot.prefix.val.getLast?)
        | _ => none
      | _ => none) = some (!capture)
    rw [installed]
    change (match native.second.outcome.tag with
      | .Ok => native.second.outcome.resource.bind (fun snapshot => snapshot.prefix.val.getLast?)
      | _ => none) = some (!capture)
    rw [tagged]
    change native.second.outcome.resource.bind (fun snapshot => snapshot.prefix.val.getLast?) =
      some (!capture)
    rw [native.secondResource]
    change native.secondSnapshot.prefix.val.getLast? = some (!capture)
    rw [native.secondContents]
    rfl
  refine ⟨installed, tagged, copied, ?_⟩
  rw [copied, ← pending_operand_eq run]
  exact pending_read_exact run endpoint

/-- Two runs of the same admitted program and public configuration, each with
its own rooted native execution and issued view. -/
structure ShortRuns (selection : Origin.Selection) (invocation : Nat) where
  zero : ShortIssuedRun selection false invocation
  one : ShortIssuedRun selection true invocation

namespace ShortRuns

variable {selection : Origin.Selection} {invocation : Nat}

theorem exists_runs (short : selection.display = .short) : Nonempty (ShortRuns selection invocation) := by
  obtain ⟨zero⟩ := short_retry_projection selection short false invocation
  obtain ⟨one⟩ := short_retry_projection selection short true invocation
  exact ⟨⟨zero, one⟩⟩

def operand (runs : ShortRuns selection invocation) : Bool → Option Bool
  | false => shortPendingOperand runs.zero
  | true => shortPendingOperand runs.one

def field (runs : ShortRuns selection invocation) : Bool → Origin.Endpoint → Bool
  | false => runs.zero.view.read
  | true => runs.one.view.read

theorem operand_eq (runs : ShortRuns selection invocation) (capture : Bool) :
    runs.operand capture = some (!capture) := by
  cases capture
  · exact pending_operand_eq runs.zero
  · exact pending_operand_eq runs.one

theorem field_eq (runs : ShortRuns selection invocation) (capture : Bool) (endpoint : Origin.Endpoint) :
    runs.field capture endpoint = endpoint.shortBit capture := by
  cases capture <;> cases endpoint
  · exact runs.zero.projections.1
  · exact runs.zero.projections.2.1
  · exact runs.one.projections.1
  · exact runs.one.projections.2.1

/-- Build the query specification with a chosen side projection. Availability
of that projection belongs to the particular access contract. -/
def queryRows {Side : Type} (runs : ShortRuns selection invocation) (side : Bool → Side) :
    List (ObservationRow Bool Side Origin.Endpoint Bool) :=
  [false, true].flatMap fun capture =>
    [Origin.Endpoint.first, .last].map fun endpoint =>
      ⟨capture, side capture, endpoint, runs.field capture endpoint⟩

private theorem query_member {Side : Type} (runs : ShortRuns selection invocation) (side : Bool → Side)
    (capture : Bool) (endpoint : Origin.Endpoint) :
    ⟨capture, side capture, endpoint, runs.field capture endpoint⟩ ∈ runs.queryRows side :=
  List.mem_flatMap.mpr ⟨capture, by cases capture <;> decide,
    List.mem_map.mpr ⟨endpoint, by cases endpoint <;> decide, rfl⟩⟩

/-- The label of each transition is either the actual operand delivered by a
last read or the constant input of the access contract without that read. -/
def transferRows (runs : ShortRuns selection invocation) (lastRead : Bool) :
    List (TransitionRow Bool (Option Bool) Bool) :=
  [false, true].map fun capture => ⟨capture, if lastRead then runs.operand capture else none, capture⟩

private theorem transfer_member (runs : ShortRuns selection invocation) (lastRead capture : Bool) :
    ⟨capture, if lastRead then runs.operand capture else none, capture⟩ ∈ runs.transferRows lastRead :=
  List.mem_map.mpr ⟨capture, by cases capture <;> decide, rfl⟩

theorem pending_exact (runs : ShortRuns selection invocation) :
    Decodes (runs.queryRows runs.operand) (fun _ => ())
      (fun _ operand endpoint => (operand.map Bool.not).map endpoint.shortBit) := by
  intro row member
  obtain ⟨capture, _, inCapture⟩ := List.mem_flatMap.mp member
  obtain ⟨endpoint, _, rfl⟩ := List.mem_map.mp inCapture
  rw [runs.operand_eq, runs.field_eq]
  simp

theorem copy_exact (runs : ShortRuns selection invocation) :
    Updates (runs.transferRows true) (fun _ => ()) id (fun _ operand => operand.map Bool.not) := by
  intro row member
  obtain ⟨capture, _, rfl⟩ := List.mem_map.mp member
  simp [runs.operand_eq]

theorem scalar_exact (runs : ShortRuns selection invocation) :
    Decodes (runs.queryRows (fun _ => ())) id (fun code _ endpoint => some (endpoint.shortBit code)) := by
  intro row member
  obtain ⟨capture, _, inCapture⟩ := List.mem_flatMap.mp member
  obtain ⟨endpoint, _, rfl⟩ := List.mem_map.mp inCapture
  rw [runs.field_eq]
  rfl

/-- The generic support-based tables preserve both historical field queries
across the handoff, using only the received last read and the selector. -/
theorem handoff_tables (runs : ShortRuns selection invocation) (capture : Bool) (endpoint : Origin.Endpoint) :
    (updater (runs.transferRows true) (fun _ => ()) id () (runs.operand capture)).bind
      (fun code => decoder (runs.queryRows (fun _ => ())) id code () endpoint) =
      some (runs.field capture endpoint) := by
  have steps := updater_correct runs.copy_exact.compatible
  have updated := steps _ (runs.transfer_member true capture)
  change updater (runs.transferRows true) (fun _ => ()) id () (runs.operand capture) = some capture at updated
  rw [updated]
  exact decoder_correct runs.scalar_exact.separates _ (runs.query_member (fun _ => ()) capture endpoint)

/-- If both captures have the same incoming retained code, the updater gets a
constant input, and decoder side information cannot distinguish the captures,
no destination alphabet can preserve the surviving first-field query. -/
theorem expiry_no_handoff {Symbol : Type} (runs : ShortRuns selection invocation) :
    ¬ ∃ (target : Bool → Symbol), ∃ update, ∃ decode,
      Updates (runs.transferRows false) (fun _ => ()) target update ∧
        Decodes (runs.queryRows (fun _ => ())) target decode := by
  rintro ⟨target, update, decode, updated, decoded⟩
  have conflict : Conflicts (runs.queryRows (fun _ => ())) false true := by
    refine ⟨(), .first, _, _, runs.query_member (fun _ => ()) false .first,
      runs.query_member (fun _ => ()) true .first, ?_⟩
    rw [runs.field_eq, runs.field_eq]
    decide
  exact decoded.separates conflict
    (updated.compatible (runs.transfer_member false false) (runs.transfer_member false true) rfl rfl)

end ShortRuns

end Minerva.Verification.IssuedProjectionLifetime


/-- info: 'Minerva.Verification.IssuedProjectionLifetime.pending_operand_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionLifetime.pending_operand_eq

/-- info: 'Minerva.Verification.IssuedProjectionLifetime.pending_read_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionLifetime.pending_read_exact

/-- info: 'Minerva.Verification.IssuedProjectionLifetime.actual_short_handoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionLifetime.actual_short_handoff

/-- info: 'Minerva.Verification.IssuedProjectionLifetime.first_field_replay_refutes_raw_handoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionLifetime.first_field_replay_refutes_raw_handoff

/-- info: 'Minerva.Verification.IssuedProjectionLifetime.actual_short_second_receipt_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionLifetime.actual_short_second_receipt_read

/-- info: 'Minerva.Verification.IssuedProjectionLifetime.ShortRuns.exists_runs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionLifetime.ShortRuns.exists_runs

/-- info: 'Minerva.Verification.IssuedProjectionLifetime.ShortRuns.operand_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionLifetime.ShortRuns.operand_eq

/-- info: 'Minerva.Verification.IssuedProjectionLifetime.ShortRuns.field_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionLifetime.ShortRuns.field_eq

/-- info: 'Minerva.Verification.IssuedProjectionLifetime.ShortRuns.pending_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionLifetime.ShortRuns.pending_exact

/-- info: 'Minerva.Verification.IssuedProjectionLifetime.ShortRuns.copy_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionLifetime.ShortRuns.copy_exact

/-- info: 'Minerva.Verification.IssuedProjectionLifetime.ShortRuns.scalar_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionLifetime.ShortRuns.scalar_exact

/-- info: 'Minerva.Verification.IssuedProjectionLifetime.ShortRuns.handoff_tables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionLifetime.ShortRuns.handoff_tables

/-- info: 'Minerva.Verification.IssuedProjectionLifetime.ShortRuns.expiry_no_handoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionLifetime.ShortRuns.expiry_no_handoff
