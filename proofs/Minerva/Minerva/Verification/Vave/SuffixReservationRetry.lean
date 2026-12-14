import Minerva.Verification.VavSequenceFamily.Receipt

/-! A late suffix journal reservation and its retries use the same postprefix
store and owner. A failed reservation returns its updated storage provider
before the suffix invocation loop starts. -/

namespace Minerva.Verification.Vave.SuffixReservationRetry

open Aeneas Aeneas.Std Result WP affectio vav_core
open vave.continuation.sequence
open Minerva.Verification.Vave.Sequence
open Minerva.Verification.VavSequenceFamily

/-- The handoff retains the prefix execution and takes the postprefix inputs
supplied for the already prepared suffix. -/
structure Handoff (I : Type) where
  prefixExecution : Execution
  suffix : Prepared
  store : desc.Store
  attempted : desc.Handle
  provider : I

inductive Attempt (S I E : Type) where
  | reservationDenied (error : alloc.collections.TryReserveError) (recovered : Handoff I) (storage : S)
  | started (prefixExecution : Execution) (progress : Progress E) (store : desc.Store) (storage : S) (provider : I)

/-- A failed start recovers the submitted suffix and owner through the
generated failure destructor. -/
def attempt {S I E : Type} (storage : Storage S) (invoker : vave.continuation.protected.Invoker I E)
    (limits : desc.prepared.Limits) (handoff : Handoff I) (initial : S) : Result (Attempt S I E) := do
  let (result, store, next, provider) ← handoff.suffix.start_backed
    storage invoker handoff.store handoff.attempted limits initial handoff.provider
  match result with
  | .Err failure =>
    let (error, prepared, attempted) ← failure.into_parts
    ok (.reservationDenied error ⟨handoff.prefixExecution, prepared, store, attempted, provider⟩ next)
  | .Ok progress => ok (.started handoff.prefixExecution progress store next provider)

/-- Return the final attempt and the failures preceding it. An allocated
journal ends reservation retries and returns the generated progress. -/
def retry {S I E : Type} (storage : Storage S) (invoker : vave.continuation.protected.Invoker I E)
    (limits : desc.prepared.Limits) :
    Nat → Handoff I → S → Result (List alloc.collections.TryReserveError × Attempt S I E)
  | 0, handoff, initial => do
    let result ← attempt storage invoker limits handoff initial
    ok ([], result)
  | count + 1, handoff, initial => do
    let result ← attempt storage invoker limits handoff initial
    match result with
    | .started .. => ok ([], result)
    | .reservationDenied error recovered next =>
      let (failures, final) ← retry storage invoker limits count recovered next
      ok (error :: failures, final)

/-- Each failed call advances only the storage state supplied to the next
journal reservation. -/
inductive DeniedReservations {S : Type} (storage : Storage S) (count : Usize) :
    S → List alloc.collections.TryReserveError → S → Prop where
  | nil (storageState : S) : DeniedReservations storage count storageState [] storageState
  | cons {initial next recovered error failures}
      (failed : storage.receipts initial count = ok (.Err error, next))
      (rest : DeniedReservations storage count next failures recovered) :
      DeniedReservations storage count initial (error :: failures) recovered

/-- This equation holds for every invocation provider. Reservation denial
takes the generated branch preceding construction of the first residual. -/
theorem attempt_denied {S I E : Type} (storage : Storage S)
    (invoker : vave.continuation.protected.Invoker I E) (limits : desc.prepared.Limits)
    (handoff : Handoff I) {initial next : S} {count : Usize} {error : alloc.collections.TryReserveError}
    (size : handoff.suffix.invocations = ok count)
    (denied : storage.receipts initial count = ok (.Err error, next)) :
    attempt storage invoker limits handoff initial = ok (.reservationDenied error handoff next) := by
  have failed := start_denial storage invoker handoff.suffix handoff.store handoff.attempted limits
    count initial next handoff.provider error size denied
  cases handoff
  simp only [attempt, failed, StartFailure.into_parts, bind_tc_ok]
  rfl

/-- The attempts after a finite sequence of denials use the exact recovered
handoff and the final storage state from those actual failed reservations. -/
theorem retry_after_denials {S I E : Type} (storage : Storage S)
    (invoker : vave.continuation.protected.Invoker I E) (limits : desc.prepared.Limits)
    (handoff : Handoff I) {count : Usize} {initial recovered : S} {failures : List alloc.collections.TryReserveError}
    (size : handoff.suffix.invocations = ok count)
    (denied : DeniedReservations storage count initial failures recovered) :
    retry storage invoker limits failures.length handoff initial =
      (do let result ← attempt storage invoker limits handoff recovered
          ok (failures, result)) := by
  induction denied with
  | nil => rfl
  | cons failed _ ih =>
    simp only [List.length_cons, retry, attempt_denied storage invoker limits handoff size failed, bind_tc_ok, ih]
    cases attempt storage invoker limits handoff _ <;> rfl


/-- One returned invocation from the fresh, physical slot-zero suffix cut.
The prefix execution remains in the handoff. -/
structure OneCall {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (limits : desc.prepared.Limits) (handoff : Handoff I) (receipt : desc.prepared.Receipt)
    (after : desc.Store) (final : I) where
  initial : Residual
  execution : Execution
  cut : AtCut handoff.suffix handoff.attempted [] initial
  pending : Residual.pending initial = ok handoff.suffix.first
  run : Run invoker limits initial handoff.store handoff.provider
    (.Stopped execution) after final [receipt] 1
  completed : execution.stop = .Completed
  firstReceipt : Execution.receipt execution 0#usize = ok (some receipt)

/-- A successful journal allocation creates the actual suffix entry cut.
One accepted invocation then returns its receipt and the retained prefix. -/
theorem one_call_after_retries {S I E : Type} (storage : Storage S)
    (invoker : vave.continuation.protected.Invoker I E) (limits : desc.prepared.Limits)
    (handoff : Handoff I) {initial recovered ready : S} {failures : List alloc.collections.TryReserveError}
    (denied : DeniedReservations storage 1#usize initial failures recovered)
    (contents : StorageContents storage) (compiled : Compiled handoff.suffix)
    (single : handoff.suffix.tails.val.length = 0) {backing : alloc.vec.Vec (Option desc.prepared.Receipt)}
    (allocated : storage.receipts recovered 1#usize = ok (.Ok backing, ready))
    {receipt : desc.prepared.Receipt} {after : desc.Store} {final : I} {owner : desc.Handle}
    (call : invoker.invoke handoff.provider handoff.store handoff.suffix.first handoff.attempted limits =
      ok (.Ok receipt, final, after))
    (tagged : receipt.outcome.tag = .Ok) (returned : receipt.owner = some owner) :
    ∃ completed : OneCall invoker limits handoff receipt after final,
      retry storage invoker limits failures.length handoff initial =
        ok (failures, .started handoff.prefixExecution (.Stopped completed.execution) after ready final) := by
  obtain ⟨count, counted, size, _⟩ := compiled_count handoff.suffix compiled
  have same : count = 1#usize := UScalar.eq_of_val_eq (by simpa [single] using size)
  subst count
  obtain ⟨journal, created, journalAt⟩ := journal_created storage contents 1#usize recovered ready backing allocated
  let start : Residual := ⟨handoff.suffix, 0#usize, false, handoff.attempted, journal⟩
  let finished := nextResidual start 1#usize false owner receipt
  let execution : Execution := ⟨handoff.suffix, finished.journal, .Completed⟩
  have cut : AtCut handoff.suffix handoff.attempted [] start :=
    initial_cut handoff.suffix compiled handoff.attempted journal (by simpa [single] using journalAt)
  have picked : Residual.pending start = ok handoff.suffix.first :=
    pending_first handoff.suffix false handoff.attempted journal
  have filled : start.journal.filled = start.next := UScalar.eq_of_val_eq journalAt.2.1
  have advance : start.next + 1#usize = ok 1#usize := by
    change 0#usize + 1#usize = ok 1#usize
    obtain ⟨next, advanced, distance⟩ := spec_imp_exists
      (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have sameNext : next = 1#usize := UScalar.eq_of_val_eq (by scalar_tac)
    exact sameNext ▸ advanced
  have completed : Run invoker limits start handoff.store handoff.provider
      (.Stopped execution) after final [receipt] 1 :=
    .continued start handoff.store handoff.provider 1#usize 1#usize _ after final receipt owner false
      _ after final [] 0 counted (by change 0#usize < 1#usize; decide) (journal_length journalAt) filled
      advance rfl picked call tagged returned
      (by intro impossible; change 1 < 1 at impossible; omega) (fun _ => rfl)
      (.completed finished after final 1#usize counted (by change ¬ 1#usize < 1#usize; decide))
  have installed : StoppedAt handoff.suffix [receipt] execution :=
    completed.end_at handoff.suffix handoff.attempted [] cut
  have first : Execution.receipt execution 0#usize = ok (some receipt) :=
    Receipt.journal_receipt _ _ _ installed.2.1 0#usize
  have started : handoff.suffix.start_backed storage invoker handoff.store handoff.attempted limits
      recovered handoff.provider = ok (.Ok (.Stopped execution), after, ready, final) := by
    simp only [Prepared.start_backed, counted, created, bind_tc_ok]
    change (do
      let (progress, store, provider) ← Residual.resume_with invoker start handoff.store limits handoff.provider
      ok (core.result.Result.Ok progress, store, ready, provider)) = _
    rw [completed.emitted]
    rfl
  refine ⟨⟨start, execution, cut, picked, completed, rfl, first⟩, ?_⟩
  rw [retry_after_denials storage invoker limits handoff counted denied]
  simp [attempt, started]

/-- The trace delta is exactly the outcome trace of the one suffix receipt. -/
theorem OneCall.trace {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    {limits : desc.prepared.Limits} {handoff : Handoff I} {receipt : desc.prepared.Receipt}
    {after : desc.Store} {final : I}
    (completed : OneCall invoker limits handoff receipt after final)
    (law : InvocationLaw invoker) (wf : Desc.Wf handoff.store) :
    Desc.Wf after ∧ after.trace.val = handoff.store.trace.val ++ receipt.outcome.trace.val := by
  simpa [receiptTrace] using completed.run.store_trace law handoff.suffix handoff.attempted [] completed.cut wf

/-- If the prefix is linked by its actual native run, the combined trace
uses that run and precisely the one newly committed suffix receipt. -/
theorem OneCall.joined_trace {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    {limits prefixLimits : desc.prepared.Limits} {handoff : Handoff I} {receipt : desc.prepared.Receipt}
    {after : desc.Store} {final : I}
    (completed : OneCall invoker limits handoff receipt after final)
    (law : InvocationLaw invoker)
    {prefixStart : Residual} {before : desc.Store} {initial : I}
    {committed : List desc.prepared.Receipt} {attempts : Nat}
    (prefixRun : Run invoker prefixLimits prefixStart before initial
      (.Stopped handoff.prefixExecution) handoff.store handoff.provider committed attempts)
    {prepared : Prepared} {entry : desc.Handle} {prior : List desc.prepared.Receipt}
    (prefixCut : AtCut prepared entry prior prefixStart) (wf : Desc.Wf before) :
    Desc.Wf after ∧ after.trace.val = before.trace.val ++ receiptTrace (committed ++ [receipt]) := by
  obtain ⟨live, prefixTrace⟩ := prefixRun.store_trace law prepared entry prior prefixCut wf
  obtain ⟨finalWf, suffixTrace⟩ := completed.trace law live
  exact ⟨finalWf, by rw [suffixTrace, prefixTrace]; simp [receiptTrace, List.append_assoc]⟩

end Minerva.Verification.Vave.SuffixReservationRetry

/-- info: 'Minerva.Verification.Vave.SuffixReservationRetry.attempt_denied' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.SuffixReservationRetry.attempt_denied

/-- info: 'Minerva.Verification.Vave.SuffixReservationRetry.retry_after_denials' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.SuffixReservationRetry.retry_after_denials

/-- info: 'Minerva.Verification.Vave.SuffixReservationRetry.one_call_after_retries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.SuffixReservationRetry.one_call_after_retries

/-- info: 'Minerva.Verification.Vave.SuffixReservationRetry.OneCall.trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.SuffixReservationRetry.OneCall.trace

/-- info: 'Minerva.Verification.Vave.SuffixReservationRetry.OneCall.joined_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.SuffixReservationRetry.OneCall.joined_trace
