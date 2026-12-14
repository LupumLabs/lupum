import Minerva.Verification.Vave.SuffixStart
import Minerva.Verification.Vave.SequenceReadoutExamples

/-! A failed reservation, a preparation denial and a terminal receipt have
different observable effects at the generated startup boundary. -/

namespace Minerva.Verification.Vave.SuffixStart.Examples

open Aeneas Aeneas.Std Result WP affectio vav_core
open vave.continuation.sequence
open Minerva.Verification.Vave.Sequence
open Minerva.Verification.VavSequenceFamily

private def plan (op : owned.Operation) (bit : Bool) : Prepared :=
  ⟨⟨⟨⟨0#u8, ⟨op, .Constant bit⟩, alloc.vec.Vec.new _⟩⟩, alloc.vec.Vec.new Bool⟩,
    Desc.Source.primitive op bit, alloc.vec.Vec.new _⟩

private theorem compiled (op : owned.Operation) (bit : Bool) : Compiled (plan op bit) := by
  refine ⟨⟨?_, rfl⟩, by change 1 ≤ Usize.max; scalar_tac, rfl, bit, rfl, rfl⟩
  simp [plan, SourceScoped, Vav.Owned.PureScoped, alloc.vec.Vec.new]

private theorem size (op : owned.Operation) (bit : Bool) : (plan op bit).invocations = ok 1#usize := by
  obtain ⟨count, size, value, _⟩ := compiled_count _ (compiled op bit)
  exact UScalar.eq_of_val_eq (j := 1#usize) value ▸ size

private def storage (failure : Option alloc.collections.TryReserveError) : Storage Unit where
  alternatives _ _ := ok (.Ok (alloc.vec.Vec.new Alternatives), ())
  receipts _ _ := match failure with
    | some error => ok (.Err error, ())
    | none => ok (.Ok (alloc.vec.Vec.new (Option desc.prepared.Receipt)), ())

private theorem contents (failure : Option alloc.collections.TryReserveError) : StorageContents (storage failure) := by
  constructor
  · intro initial count values next call
    cases call
    rfl
  · intro initial count values next call
    cases failure <;> cases call
    rfl

private def origin : Desc.Claim :=
  ⟨⟨0#u32, 0#usize, 0#u64⟩, ⟨0#usize, 0#u64, alloc.vec.Vec.new Bool, 1#u64, true⟩⟩

private def fresh : desc.Store :=
  ⟨0#u32, ⟨[origin.state], by scalar_tac⟩, ⟨[0#u64], by scalar_tac⟩, alloc.vec.Vec.new desc.Event⟩

private def marked : desc.Store := { fresh with trace := ⟨[.Fault], by scalar_tac⟩ }

/-- A diagnostic provider deliberately returns a different store on denial. -/
private def deny : vave.continuation.protected.Invoker Nat Unit where
  invoke state _ _ _ _ := ok (.Err .StepCount, state + 1, marked)

/-- Only reservation denial preserves all invocation inputs for an arbitrary provider.
The granted start reaches the provider once and returns its writeback with an empty slot. -/
theorem denial_writebacks_differ (error : alloc.collections.TryReserveError) (limits : desc.prepared.Limits) :
    let p := plan .Append true
    p.start_backed (storage (some error)) deny fresh origin.handle limits () 0 =
      ok (.Err ⟨error, p, origin.handle⟩, fresh, (), 0) ∧
    ∃ paused, p.start_backed (storage none) deny fresh origin.handle limits () 0 =
      ok (.Ok (.Paused .StepCount paused), marked, (), 1) ∧
      paused.attempted = origin.handle ∧ Residual.pending paused = ok p.first ∧
      Journal.receipt paused.journal 0#usize = ok none ∧ marked ≠ fresh := by
  let p := plan .Append true
  have denied := start_denial (storage (some error)) deny p fresh origin.handle limits 1#usize
    () () 0 error (size _ _) rfl
  obtain ⟨journal, created, shape⟩ := journal_created (storage none) (contents none) 1#usize
    () () (alloc.vec.Vec.new _) rfl
  let paused : Residual := ⟨p, 0#usize, false, origin.handle, journal⟩
  have picked : Residual.pending paused = ok p.first := pending_first p false origin.handle journal
  have emitted := resume_denied deny paused fresh marked limits 0 1 .StepCount 1#usize p.first
    (size _ _) (by change 0#usize < 1#usize; decide) picked rfl
  refine ⟨denied, paused, ?_, rfl, picked, Receipt.journal_receipt _ [] _ shape _, ?_⟩
  · simp only [Prepared.start_backed, size, created, bind_tc_ok]
    change (do
      let (progress, after, next) ← Residual.resume_with deny paused fresh limits 0
      ok (core.result.Result.Ok progress, after, (), next)) = _
    rw [emitted]
    rfl
  · intro same
    have equal := congrArg (fun s : desc.Store => s.trace.val) same
    contradiction

private def operation (fault : Bool) : owned.Operation := if fault then .FaultAfterAppend else .RefuseAfterAppend
private def stop (fault : Bool) : Stop := if fault then .Faulted else .Refused
private def tag (fault : Bool) : desc.Tag := if fault then .Fault else .Refusal
private def event (fault : Bool) : desc.Event := if fault then .Fault else .RefuseDomain

/-- Both terminal primitives write before stopping. Their actual store-backed
receipts occupy slot zero, even though neither tag is a producing return. -/
theorem terminal_after_write (fault bit : Bool) (limits : desc.prepared.Limits) :
    let p := plan (operation fault) bit
    ∃ execution receipt after,
      p.start_backed (storage none) Readout.Examples.checkedInvoker fresh origin.handle limits () () =
        ok (.Ok (.Stopped execution), after, (), ()) ∧
      execution.stop = stop fault ∧ receipt.outcome.tag = tag fault ∧
      Execution.receipt execution 0#usize = ok (some receipt) ∧
      after.trace.val = [.Write 0#usize bit, event fault] := by
  let op := operation fault
  let p := plan op bit
  have owns : Desc.Owns fresh [origin] := Readout.Examples.start_owns 1#u64
  have room : Desc.StoreRunRoom fresh (Desc.Source.primitive op bit) origin.state := by
    constructor
    · change 0 + 1 ≤ Usize.max; scalar_tac
    · change 0 + 2 * 1 ≤ Usize.max; scalar_tac
  obtain ⟨receipt, after, invoked, _⟩ := Readout.Examples.checked_call fresh origin [] owns op bit room
    (by change 0 < U64.max; scalar_tac) limits
  obtain ⟨post, _, _, positive⟩ := Readout.call_outcome Readout.Examples.checked_law () fresh op bit
    origin [] limits receipt () after invoked owns room
  obtain ⟨_, _, _, refused, faulted⟩ := positive (by decide)
    (Readout.epoch_below _ (by change 1 ≤ U64.max; scalar_tac))
  have facts : receipt.outcome.tag = tag fault ∧ receipt.outcome.trace.val = [.Write 0#usize bit, event fault] := by
    cases fault
    · obtain ⟨tagged, _, traced⟩ := refused rfl
      exact ⟨tagged, traced⟩
    · obtain ⟨tagged, _, traced⟩ := faulted rfl
      exact ⟨tagged, traced⟩
  obtain ⟨journal, created, shape⟩ := journal_created (storage none) (contents none) 1#usize
    () () (alloc.vec.Vec.new _) rfl
  let start : Residual := ⟨p, 0#usize, false, origin.handle, journal⟩
  let execution : Execution := ⟨p, ⟨journal.slots.set 0#usize (some receipt), 1#usize⟩, stop fault⟩
  have advanced : start.next + 1#usize = ok 1#usize := by
    obtain ⟨n, add, val⟩ := spec_imp_exists (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    exact UScalar.eq_of_val_eq (j := 1#usize) (by scalar_tac : n.val = (1#usize).val) ▸ add
  have run : Run Readout.Examples.checkedInvoker limits start fresh () (.Stopped execution) after () [receipt] 1 :=
    .stopped start fresh () 1#usize 1#usize p.first after () receipt (stop fault) (size op bit)
      (by change 0#usize < 1#usize; decide) (journal_length shape) (UScalar.eq_of_val_eq shape.2.1)
      advanced rfl (pending_first p false origin.handle journal) invoked
      (by cases fault <;> simp_all [stop, tag])
  have cut : AtCut p origin.handle [] start := initial_cut p (compiled op bit) origin.handle journal shape
  have ended : StoppedAt p [receipt] execution := run.end_at p origin.handle [] cut
  refine ⟨execution, receipt, after, ?_, rfl, facts.1, Receipt.journal_receipt _ _ _ ended.2.1 0#usize, ?_⟩
  · simp only [Prepared.start_backed, size, created, bind_tc_ok]
    change (do
      let (progress, store, next) ← Residual.resume_with Readout.Examples.checkedInvoker start fresh limits ()
      ok (core.result.Result.Ok progress, store, (), next)) = _
    rw [run.emitted]
    rfl
  · rw [post.trace, facts.2]
    rfl

private def ownerless : desc.prepared.Receipt :=
  ⟨⟨.Ok, alloc.vec.Vec.new _, some origin.state, alloc.vec.Vec.new _⟩, none, origin.state, fresh.trace⟩

private def broken : vave.continuation.protected.Invoker Unit Unit :=
  ⟨fun _ store _ _ _ => ok (.Ok ownerless, (), store)⟩

private theorem impossible_publication (reason : Stop) : ¬ Publication ownerless reason := by
  intro published
  cases published with
  | completed tag owner h => cases h
  | refused h => cases h
  | faulted h => cases h

/-- The raw invocation signature admits a malformed success. Even granted
storage cannot make that provider return an ordinary startup outcome. -/
theorem ownerless_success_cannot_return (past : Execution) (limits : desc.prepared.Limits)
    (result : core.result.Result (Progress Unit) StartFailure) (after : desc.Store) :
    (plan .Append true).start_backed (storage none) broken fresh origin.handle limits () () ≠
      ok (result, after, (), ()) := by
  let handoff : SuffixReservationRetry.Handoff Unit := ⟨past, plan .Append true, fresh, origin.handle, ()⟩
  intro returned
  have classified := returned_start (storage none) (contents none) broken limits handoff (compiled _ _) rfl returned
  cases classified with
  | reservationDenied reserved => cases reserved
  | preparationPaused initialized invoked empty => cases invoked
  | published initialized invoked run publication installed =>
    have receiptEq := congrArg Prod.fst (Result.ok.inj invoked)
    exact impossible_publication _ (core.result.Result.Ok.inj receiptEq ▸ publication)

end Minerva.Verification.Vave.SuffixStart.Examples


/-- info: 'Minerva.Verification.Vave.SuffixStart.Examples.denial_writebacks_differ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.SuffixStart.Examples.denial_writebacks_differ

/-- info: 'Minerva.Verification.Vave.SuffixStart.Examples.terminal_after_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.SuffixStart.Examples.terminal_after_write

/-- info: 'Minerva.Verification.Vave.SuffixStart.Examples.ownerless_success_cannot_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.SuffixStart.Examples.ownerless_success_cannot_return
