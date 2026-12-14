import Minerva.Verification.Vave.SequenceDriver

/-! Actual startup and the admitted full caller share one emitted run. -/

open Aeneas Aeneas.Std Result ControlFlow WP affectio vav_core
open vave.continuation.sequence

namespace Minerva.Verification.Vave.Sequence

private theorem driver_bind_ok {A B : Type} (x : Result A) (f : A → Result B) (b : B) :
    (x >>= f) = ok b ↔ ∃ a, x = ok a ∧ f a = ok b := by
  cases x <;> simp

set_option backward.isDefEq.respectTransparency false in
/-- Startup enters only after the actual journal has been initialized. -/
theorem start_returned {S I E : Type} (storage : Storage S) (contents : StorageContents storage)
    (invoker : vave.continuation.protected.Invoker I E) (law : InvocationLaw invoker)
    (prepared : Prepared) (compiled : Compiled prepared) (checked : RecordsChecked prepared.source)
    (before : desc.Store) (wf : Desc.Wf before) (entry : desc.Handle) (limits : desc.prepared.Limits)
    (initial nextStorage : S) (provider final : I) (progress : Progress E) (after : desc.Store)
    (call : Prepared.start_backed storage invoker prepared before entry limits initial provider =
      ok (.Ok progress, after, nextStorage, final)) :
    ∃ count journal receipts attempts,
      Prepared.invocations prepared = ok count ∧
      Journal.new_with storage count initial = ok (.Ok journal, nextStorage) ∧
      AtCut prepared entry [] ⟨prepared, 0#usize, false, entry, journal⟩ ∧
      Run invoker limits ⟨prepared, 0#usize, false, entry, journal⟩ before provider progress after final receipts attempts ∧
      EndAt prepared entry receipts progress ∧ attempts ≤ count.val := by
  obtain ⟨count, size, countValue, _⟩ := compiled_count prepared compiled
  rw [Prepared.start_backed, size, bind_tc_ok] at call
  obtain ⟨⟨result, actualStorage⟩, construction, call⟩ := (driver_bind_ok _ _ _).mp call
  cases result with
  | Err error => simp at call
  | Ok journal =>
    obtain ⟨⟨actualProgress, actualAfter, actualFinal⟩, emitted, call⟩ := (driver_bind_ok _ _ _).mp call
    have equal := Result.ok.inj call
    have sameProgress : actualProgress = progress := core.result.Result.Ok.inj (congrArg Prod.fst equal)
    have sameAfter : actualAfter = after := congrArg (fun value => value.2.1) equal
    have sameStorage : actualStorage = nextStorage := congrArg (fun value => value.2.2.1) equal
    have sameFinal : actualFinal = final := congrArg (fun value => value.2.2.2) equal
    have shape : JournalAt journal [] (prepared.tails.val.length + 1) := by
      simpa only [countValue] using journal_success storage contents count initial actualStorage journal construction
    have cut := initial_cut prepared compiled entry journal shape
    obtain ⟨receipts, attempts, run⟩ := run_of_emitted invoker law limits prepared entry [] _ cut checked
      before wf provider actualProgress actualAfter actualFinal emitted
    refine ⟨count, journal, receipts, attempts, size, ?_, cut, ?_, ?_, ?_⟩
    · simpa only [sameStorage] using construction
    · simpa only [sameProgress, sameAfter, sameFinal] using run
    · simpa only [sameProgress, List.nil_append] using run.end_at prepared entry [] cut
    · simpa using run.attempts_le count size

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A returned caller retains its submitted source and derives the consuming execution. -/
theorem caller_returned {S I E : Type} (storage : Storage S) (contents : StorageContents storage)
    (invoker : vave.continuation.protected.Invoker I E) (law : InvocationLaw invoker)
    (raw : owned.sequence.Source) (limit : Usize) (captures : alloc.vec.Vec Bool)
    (checked : RecordsChecked ⟨⟨raw⟩, captures⟩)
    (slot returnedSlot : Option Prepared) (before : desc.Store) (wf : Desc.Wf before)
    (entry : desc.Handle) (limits : desc.prepared.Limits) (initial nextStorage : S)
    (provider final : I) (progress : Progress E) (after : desc.Store)
    (call : sequence_caller_with storage invoker raw limit captures slot before entry limits initial provider =
      ok (.Ok progress, returnedSlot, after, nextStorage, final)) :
    ∃ program captured prepared middle count journal receipts attempts,
      owned.sequence.Program.admit raw limit = ok (.Ok program) ∧
      owned.sequence.Program.capture program captures = ok (.Ok captured) ∧
      Prepared.new_with storage captured initial = ok (.Ok prepared, middle) ∧
      returnedSlot = some prepared ∧ prepared.source = ⟨⟨raw⟩, captures⟩ ∧
      Compiled prepared ∧ Prepared.invocations prepared = ok count ∧
      Journal.new_with storage count middle = ok (.Ok journal, nextStorage) ∧
      AtCut prepared entry [] ⟨prepared, 0#usize, false, entry, journal⟩ ∧
      Run invoker limits ⟨prepared, 0#usize, false, entry, journal⟩ before provider progress after final receipts attempts ∧
      EndAt prepared entry receipts progress ∧ attempts ≤ count.val ∧
      Desc.Wf after ∧ after.trace.val = before.trace.val ++ receiptTrace receipts := by
  unfold sequence_caller_with at call
  obtain ⟨admission, admitted, call⟩ := (driver_bind_ok _ _ _).mp call
  cases admission with
  | Err error => simp at call
  | Ok program =>
    change owned.sequence.Program.admit raw limit = ok (.Ok program) at admitted
    obtain ⟨budget, scope, programEq⟩ := (admission_iff raw limit program).mp admitted
    obtain ⟨capture, captured, call⟩ := (driver_bind_ok _ _ _).mp call
    cases capture with
    | Err error => simp at call
    | Ok source =>
      change owned.sequence.Program.capture program captures = ok (.Ok source) at captured
      obtain ⟨captureCount, sourceEq⟩ := (capture_iff program captures source).mp captured
      have exactSource : source = ⟨⟨raw⟩, captures⟩ := by simpa only [programEq] using sourceEq
      have sourceScope : CapturedScoped source := by
        rw [sourceEq]
        exact ⟨by simpa only [programEq] using scope, captureCount⟩
      have room : source.program.source.tails.val.length + 1 ≤ Usize.max := by
        rw [exactSource]
        dsimp only
        exact budget.trans (by have := limit.hmax; scalar_tac)
      obtain ⟨⟨construction, middle⟩, constructed, call⟩ := (driver_bind_ok _ _ _).mp call
      cases construction with
      | Err error => simp at call
      | Ok prepared =>
        obtain ⟨compiled, sourceKept⟩ := prepared_success storage contents source sourceScope room
          initial middle prepared constructed
        have sourceChecked : RecordsChecked prepared.source := by simpa only [sourceKept, exactSource] using checked
        obtain ⟨⟨started, actualAfter, actualStorage, actualFinal⟩, startedCall, call⟩ := (driver_bind_ok _ _ _).mp call
        cases started with
        | Err error => simp at call
        | Ok actualProgress =>
          have equal := Result.ok.inj call
          have sameProgress : actualProgress = progress := core.result.Result.Ok.inj (congrArg Prod.fst equal)
          have sameSlot : returnedSlot = some prepared := (congrArg (fun value => value.2.1) equal).symm
          have sameAfter : actualAfter = after := congrArg (fun value => value.2.2.1) equal
          have sameStorage : actualStorage = nextStorage := congrArg (fun value => value.2.2.2.1) equal
          have sameFinal : actualFinal = final := congrArg (fun value => value.2.2.2.2) equal
          obtain ⟨count, journal, receipts, attempts, size, initialized, cut, run, ended, bound⟩ :=
            start_returned storage contents invoker law prepared compiled sourceChecked before wf entry limits
              middle actualStorage provider actualFinal actualProgress actualAfter startedCall
          obtain ⟨afterWf, trace⟩ := run.store_trace law prepared entry [] cut wf
          refine ⟨program, source, prepared, middle, count, journal, receipts, attempts, admitted, captured,
            constructed, sameSlot, sourceKept.trans exactSource, compiled, size, ?_, cut, ?_, ?_, bound, ?_, ?_⟩
          · simpa only [sameStorage] using initialized
          · simpa only [sameProgress, sameAfter, sameFinal] using run
          · simpa only [sameProgress] using ended
          · simpa only [sameAfter] using afterWf
          · simpa only [sameAfter] using trace

set_option backward.isDefEq.respectTransparency false in
/-- Frame, source, progress, trace and provider bounds concern the same actual caller return. -/
theorem caller_factory_contract {S R E : Type} (storage : Storage S) (contents : StorageContents storage)
    (reserve : desc.prepared.Reservation R E) (reservationContents : Desc.Prepared.ReservationContents reserve)
    (log : R → List Desc.Prepared.Schedule.Attempt) (tracks : Desc.Prepared.Schedule.Tracks reserve log)
    (raw : owned.sequence.Source) (limit : Usize) (captures : alloc.vec.Vec Bool)
    (checked : RecordsChecked ⟨⟨raw⟩, captures⟩) (slot returnedSlot : Option Prepared)
    (before : desc.Store) (origin : Desc.Claim) (frame : List Desc.Claim)
    (owns : Desc.Owns before (origin :: frame))
    (prefixRoom : origin.state.prefix.val.length + (raw.tails.val.length + 1) ≤ Usize.max)
    (traceRoom : before.trace.val.length + 2 * (raw.tails.val.length + 1) ≤ Usize.max)
    (limits : desc.prepared.Limits) (initial nextStorage : S) (provider final : R)
    (progress : Progress E) (after : desc.Store)
    (call : sequence_caller_with storage (Desc.Vave.Protected.factory reserve) raw limit captures slot
      before origin.handle limits initial provider = ok (.Ok progress, returnedSlot, after, nextStorage, final)) :
    ∃ prepared count journal receipts attempts added,
      returnedSlot = some prepared ∧ prepared.source = ⟨⟨raw⟩, captures⟩ ∧
      AtCut prepared origin.handle [] ⟨prepared, 0#usize, false, origin.handle, journal⟩ ∧
      Prepared.invocations prepared = ok count ∧
      Run (Desc.Vave.Protected.factory reserve) limits ⟨prepared, 0#usize, false, origin.handle, journal⟩
        before provider progress after final receipts attempts ∧
      EndAt prepared origin.handle receipts progress ∧ Desc.Owns after frame ∧
      after.trace.val = before.trace.val ++ receiptTrace receipts ∧
      log final = log provider ++ added ∧ added.length ≤ 6 * count.val := by
  let law := factory_law reserve reservationContents
  obtain ⟨_, _, prepared, _, count, journal, receipts, attempts, _, _, _, stored, exactSource,
    compiled, size, _, cut, run, ended, _, _, trace⟩ :=
    caller_returned storage contents (Desc.Vave.Protected.factory reserve) law raw limit captures checked slot
      returnedSlot before owns.invariant.shape origin.handle limits initial nextStorage provider final progress after call
  have tailCount : prepared.tails.val.length = raw.tails.val.length := by
    rw [compiled.2.2.1, List.length_map, exactSource]
  have room : ResumeRoom prepared 0#usize before origin.state := by
    have zero : (0#usize).val = 0 := rfl
    simpa only [ResumeRoom, zero, Nat.sub_zero, tailCount] using And.intro prefixRoom traceRoom
  have retainedFrame := run.frame law prepared origin.handle [] cut origin frame rfl owns room
  obtain ⟨added, providerTrace, bound⟩ := run.factory_request_bound reserve log tracks count size
  exact ⟨prepared, count, journal, receipts, attempts, added, stored, exactSource, cut, size,
    run, ended, retainedFrame, trace, providerTrace, by simpa using bound⟩

end Minerva.Verification.Vave.Sequence

/-- info: 'Minerva.Verification.Vave.Sequence.start_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.start_returned

/-- info: 'Minerva.Verification.Vave.Sequence.caller_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.caller_returned

/-- info: 'Minerva.Verification.Vave.Sequence.caller_factory_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.caller_factory_contract
