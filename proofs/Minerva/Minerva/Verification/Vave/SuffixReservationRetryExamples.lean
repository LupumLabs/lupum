import Minerva.Verification.Vave.SuffixReservationRetry
import Minerva.Verification.Vave.ReceiptIndexedBindExamples

/-! The completed two-write execution supplies both a historical receipt and
the current owner. A separately allocated suffix can consume only the latter. -/

namespace Minerva.Verification.Vave.SuffixReservationRetry.Examples

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence
open Minerva.Verification.Vave.Sequence
open Minerva.Verification.Vave.ReceiptIndexedBind

local notation "Prefix" => ReceiptIndexedBind.Examples.Replay false true true

private theorem second_has_owner {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    {limits : desc.prepared.Limits} {start : Residual} {before after : desc.Store} {entry final : I}
    {execution : Execution} {receipt : desc.prepared.Receipt}
    (run : Run invoker limits start before entry (.Stopped execution) after final [receipt] 1)
    (done : execution.stop = .Completed) : ∃ owner, receipt.owner = some owner := by
  cases run with
  | stopped _ _ _ _ _ _ _ _ _ stop _ _ _ _ _ _ _ _ tagged =>
    rcases tagged with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases done
  | continued => exact ⟨_, by assumption⟩

private theorem last_owner {plan : Prepared} {execution : Execution} {first second : desc.prepared.Receipt}
    (stopped : StoppedAt plan [first, second] execution) (done : execution.stop = .Completed) :
    Execution.owner execution = ok second.owner := by
  have filled : execution.journal.filled = 2#usize := UScalar.eq_of_val_eq stopped.2.1.2.1
  have previous : execution.journal.filled - 1#usize = ok 1#usize := by
    obtain ⟨index, sub, val⟩ := WP.spec_imp_exists
      (Usize.sub_spec (x := 2#usize) (y := 1#usize) (by decide))
    have eq : index = 1#usize := UScalar.eq_of_val_eq (by scalar_tac)
    simpa only [filled, eq] using sub
  have last : Journal.receipt execution.journal 1#usize = ok (some second) :=
    VavSequenceFamily.Receipt.journal_receipt _ [first, second] _ stopped.2.1 1#usize
  simp only [Execution.owner, done, Execution.last, Journal.last, previous, bind_tc_ok, last,
    desc.prepared.Receipt.impl.owner]

/-- The live handle comes from the last native receipt in the completed prefix. -/
theorem prefix_owner (native : Prefix) :
    ∃ owner, Execution.owner native.execution = ok (some owner) ∧ native.second.owner = some owner := by
  obtain ⟨owner, returned⟩ := second_has_owner native.resumeRun native.complete
  have stopped : StoppedAt native.start.prepared [native.first, native.second] native.execution :=
    native.resumeRun.end_at native.start.prepared _ [native.first] native.cut
  exact ⟨owner, (last_owner stopped native.complete).trans (congrArg ok returned), returned⟩

/-- Reservation failures are consumed in order, then an empty backing is available. -/
def scheduled : Storage (List alloc.collections.TryReserveError) where
  alternatives pending _ := ok (.Ok (alloc.vec.Vec.new Alternatives), pending)
  receipts pending _ :=
    match pending with
    | [] => ok (.Ok (alloc.vec.Vec.new (Option desc.prepared.Receipt)), [])
    | error :: rest => ok (.Err error, rest)

private theorem scheduled_denials (count : Usize) (errors : List alloc.collections.TryReserveError) :
    DeniedReservations scheduled count errors errors [] := by
  induction errors with
  | nil => exact .nil []
  | cons error rest ih => exact .cons rfl ih

/-- Instrument the invocation boundary, including calls that return a denial. -/
def recording {I E : Type} (inner : vave.continuation.protected.Invoker I E) :
    vave.continuation.protected.Invoker (List (desc.Program × desc.Handle) × I) E where
  invoke state store program owner limits := do
    let (result, next, after) ← inner.invoke state.2 store program owner limits
    ok (result, (state.1 ++ [(program, owner)], next), after)

/-- Stop on the second reservation failure. The actual record still reads
from the first slot. Even a provider which logs every invocation is untouched. -/
theorem two_denials_preserve_first {I E : Type} (inner : vave.continuation.protected.Invoker I E)
    (limits : desc.prepared.Limits) (suffix : Prepared) {count : Usize}
    (size : suffix.invocations = ok count) (firstError secondError : alloc.collections.TryReserveError)
    (log : List (desc.Program × desc.Handle)) (provider : I) :
    ∃ (native : Prefix) (owner : desc.Handle),
      let handoff : Handoff _ := ⟨native.execution, suffix, native.after, owner, (log, provider)⟩
      Execution.owner handoff.prefixExecution = ok (some owner) ∧
      retry scheduled (recording inner) limits 1 handoff [firstError, secondError] =
        ok ([firstError], .reservationDenied secondError handoff []) ∧
      handoff.store.trace.val = [.Write 0#usize true, .Write 0#usize false] ∧
      Journal.receipt handoff.prefixExecution.journal 0#usize = ok (some native.first) ∧
      Execution.record_for_tail handoff.prefixExecution 0#usize = ok (some native.value) ∧
      native.value.witness = native.first ∧ native.value.witness ≠ native.second := by
  obtain ⟨native⟩ := ReceiptIndexedBind.Examples.native_field_pause_resume false true true
  obtain ⟨owner, current, _⟩ := prefix_owner native
  let handoff : Handoff _ := ⟨native.execution, suffix, native.after, owner, (log, provider)⟩
  refine ⟨native, owner, current, ?_, native.writes.2, native.order.1, native.readAfter,
    native.observes.witness, ?_⟩
  · change retry scheduled (recording inner) limits 1 handoff _ = _
    have first := attempt_denied scheduled (recording inner) limits handoff size
      (show scheduled.receipts [firstError, secondError] count = ok (.Err firstError, [secondError]) from rfl)
    have second := attempt_denied scheduled (recording inner) limits handoff size
      (show scheduled.receipts [secondError] count = ok (.Err secondError, []) from rfl)
    simp only [retry, first, second, bind_tc_ok]
    rfl
  · intro same
    exact native.wrongReceipt ((native.observes.witness.symm.trans same) ▸ native.observes)

private theorem scheduled_contents : StorageContents scheduled := by
  constructor
  · intro initial count values next call
    cases call
    rfl
  · intro initial count values next call
    cases initial <;> cases call
    rfl

/-- After any finite denial list, exactly the suffix call is added to the log.
The last prefix run supplies the store, and its installed history identifies the old record. -/
theorem retry_calls_only_suffix {I E : Type} (inner : vave.continuation.protected.Invoker I E)
    {prefixLimits : desc.prepared.Limits} {start : Residual} {store before : desc.Store}
    {provider initialProvider : I} {execution : Execution} {committed prior : List desc.prepared.Receipt}
    {attempts : Nat} (prefixRun : Run inner prefixLimits start before initialProvider
      (.Stopped execution) store provider committed attempts)
    {prefixPlan : Prepared} {entry : desc.Handle} (cut : AtCut prefixPlan entry prior start)
    {first second : desc.prepared.Receipt} (history : prior ++ committed = [first, second])
    (done : execution.stop = .Completed) {owner : desc.Handle}
    (current : Execution.owner execution = ok (some owner)) {value : record.Record desc.prepared.Receipt}
    (read : Execution.record_for_tail execution 0#usize = ok (some value))
    (limits : desc.prepared.Limits) (suffix : Prepared) (compiled : Compiled suffix)
    (single : suffix.tails.val.length = 0) (failures : List alloc.collections.TryReserveError)
    (log : List (desc.Program × desc.Handle)) {next : I}
    {receipt : desc.prepared.Receipt} {after : desc.Store} {returnedOwner : desc.Handle}
    (call : inner.invoke provider store suffix.first owner limits = ok (.Ok receipt, next, after))
    (tagged : receipt.outcome.tag = .Ok) (returned : receipt.owner = some returnedOwner) :
    let handoff : Handoff _ := ⟨execution, suffix, store, owner, (log, provider)⟩
    let final := (log ++ [(suffix.first, owner)], next)
    ∃ completed : OneCall (recording inner) limits handoff receipt after final,
      retry scheduled (recording inner) limits failures.length handoff failures =
        ok (failures, .started execution (.Stopped completed.execution) after [] final) ∧
      second.owner = some owner ∧ Execution.receipt completed.execution 0#usize = ok (some receipt) ∧
      Execution.record_for_tail execution 0#usize = ok (some value) ∧ value.witness = first := by
  have stopped : StoppedAt prefixPlan [first, second] execution := by
    rw [← history]
    exact prefixRun.end_at prefixPlan entry prior cut
  obtain ⟨_, contact⟩ := (VavSequenceFamily.Receipt.execution_record_iff _ _ _ stopped _ _).mp read
  have witness : value.witness = first := Option.some.inj contact.occurrence.symm
  let handoff : Handoff _ := ⟨execution, suffix, store, owner, (log, provider)⟩
  have observed : (recording inner).invoke handoff.provider handoff.store handoff.suffix.first
      handoff.attempted limits = ok (.Ok receipt, (log ++ [(suffix.first, owner)], next), after) := by
    simp only [recording, handoff, call, bind_tc_ok]
    rfl
  obtain ⟨completed, result⟩ := one_call_after_retries scheduled (recording inner) limits handoff
    (scheduled_denials 1#usize failures) scheduled_contents compiled single rfl observed tagged returned
  exact ⟨completed, result, Result.ok.inj ((last_owner stopped done).symm.trans current),
    completed.firstReceipt, read, witness⟩

end Minerva.Verification.Vave.SuffixReservationRetry.Examples

/-- info: 'Minerva.Verification.Vave.SuffixReservationRetry.Examples.prefix_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.SuffixReservationRetry.Examples.prefix_owner

/-- info: 'Minerva.Verification.Vave.SuffixReservationRetry.Examples.scheduled' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.SuffixReservationRetry.Examples.scheduled

/-- info: 'Minerva.Verification.Vave.SuffixReservationRetry.Examples.recording' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.SuffixReservationRetry.Examples.recording

/-- info: 'Minerva.Verification.Vave.SuffixReservationRetry.Examples.two_denials_preserve_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.SuffixReservationRetry.Examples.two_denials_preserve_first

/-- info: 'Minerva.Verification.Vave.SuffixReservationRetry.Examples.retry_calls_only_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.SuffixReservationRetry.Examples.retry_calls_only_suffix
