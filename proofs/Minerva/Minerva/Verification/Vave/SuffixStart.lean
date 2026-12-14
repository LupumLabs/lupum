import Minerva.Verification.Vave.SuffixReservationRetry

/-! A returned single-call suffix start determines whether reservation failed,
preparation paused at the new journal's first slot, or an invocation published
one terminal receipt. -/

namespace Minerva.Verification.Vave.SuffixStart

open Aeneas Aeneas.Std Result WP affectio vav_core
open vave.continuation.sequence
open Minerva.Verification.Vave.Sequence
open Minerva.Verification.VavSequenceFamily
open SuffixReservationRetry

/-- The actual allocation and the entry cut of the separate suffix journal. -/
structure Initialized {S I : Type} (storage : Storage S) (handoff : Handoff I)
    (initial next : S) where
  backing : alloc.vec.Vec (Option desc.prepared.Receipt)
  journal : Journal
  reserved : storage.receipts initial 1#usize = ok (.Ok backing, next)
  created : Journal.new_with storage 1#usize initial = ok (.Ok journal, next)
  cut : AtCut handoff.suffix handoff.attempted [] ⟨handoff.suffix, 0#usize, false, handoff.attempted, journal⟩

def Initialized.entry {S I : Type} {storage : Storage S} {handoff : Handoff I} {initial next : S}
    (started : Initialized storage handoff initial next) : Residual :=
  ⟨handoff.suffix, 0#usize, false, handoff.attempted, started.journal⟩

theorem Initialized.pending {S I : Type} {storage : Storage S} {handoff : Handoff I} {initial next : S}
    (started : Initialized storage handoff initial next) :
    Residual.pending started.entry = ok handoff.suffix.first :=
  pending_first _ _ _ _

/-- A published receipt records the terminal tag. An Ok receipt supplies the
owner the native driver needs to finish, while the other tags stop directly. -/
inductive Publication (receipt : desc.prepared.Receipt) : Stop → Prop where
  | completed (tag : receipt.outcome.tag = .Ok) (owner : desc.Handle)
      (returned : receipt.owner = some owner) : Publication receipt .Completed
  | refused (tag : receipt.outcome.tag = .Refusal) : Publication receipt .Refused
  | faulted (tag : receipt.outcome.tag = .Fault) : Publication receipt .Faulted

/-- The returned values determine the branch. Reservation denial keeps the
submitted suffix, owner, store and invocation provider. A preparation pause
keeps the initialized cut and returns the invoker's actual writeback. -/
inductive ReturnedStart {S I E : Type} (storage : Storage S)
    (invoker : vave.continuation.protected.Invoker I E) (limits : desc.prepared.Limits)
    (handoff : Handoff I) (initial : S) :
    core.result.Result (Progress E) StartFailure → desc.Store → S → I → Prop where
  | reservationDenied {error next}
      (reserved : storage.receipts initial 1#usize = ok (.Err error, next)) :
      ReturnedStart storage invoker limits handoff initial
        (.Err ⟨error, handoff.suffix, handoff.attempted⟩) handoff.store next handoff.provider
  | preparationPaused {error after next final}
      (started : Initialized storage handoff initial next)
      (invoked : invoker.invoke handoff.provider handoff.store handoff.suffix.first handoff.attempted limits =
        ok (.Err error, final, after))
      (empty : Residual.receipt started.entry 0#usize = ok none) :
      ReturnedStart storage invoker limits handoff initial
        (.Ok (.Paused error started.entry)) after next final
  | published {receipt execution after next final}
      (started : Initialized storage handoff initial next)
      (invoked : invoker.invoke handoff.provider handoff.store handoff.suffix.first handoff.attempted limits =
        ok (.Ok receipt, final, after))
      (run : Run invoker limits started.entry handoff.store handoff.provider
        (.Stopped execution) after final [receipt] 1)
      (publication : Publication receipt execution.stop)
      (firstReceipt : Execution.receipt execution 0#usize = ok (some receipt)) :
      ReturnedStart storage invoker limits handoff initial (.Ok (.Stopped execution)) after next final

private theorem advance_first : 0#usize + 1#usize = ok 1#usize := by
  obtain ⟨next, advanced, value⟩ := spec_imp_exists
    (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have same : next = 1#usize := UScalar.eq_of_val_eq (by scalar_tac)
  simpa only [same] using advanced

private theorem no_owner_cannot_return {S I E : Type} {storage : Storage S} {handoff : Handoff I}
    {initial next : S} (started : Initialized storage handoff initial next)
    (invoker : vave.continuation.protected.Invoker I E) (limits : desc.prepared.Limits)
    (size : handoff.suffix.invocations = ok 1#usize)
    (single : handoff.suffix.tails.val.length = 0)
    {receipt : desc.prepared.Receipt} {after : desc.Store} {final : I}
    (invoked : invoker.invoke handoff.provider handoff.store handoff.suffix.first handoff.attempted limits =
      ok (.Ok receipt, final, after))
    (tagged : receipt.outcome.tag = .Ok) (absent : receipt.owner = none) :
    Residual.resume_with invoker started.entry handoff.store limits handoff.provider = fail Error.panic := by
  have within : (0#usize).val < started.journal.slots.val.length := by
    rw [journal_length started.cut.journal, single]
    decide
  have indexed := Desc.vec_index_mut started.journal.slots 0#usize within
  rw [alloc.vec.Vec.index_mut_slice_index] at indexed
  have installed := installed_lookup started.journal 0#usize receipt within
  rw [alloc.vec.Vec.index_slice_index] at installed
  have filled : started.journal.filled = 0#usize := UScalar.eq_of_val_eq started.cut.journal.2.1
  have predecessor := successor_predecessor 0#usize 1#usize rfl
  unfold Residual.resume_with Residual.resume_with_loop
  rw [loop.eq_1]
  simp [Initialized.entry, Residual.resume_with_loop.body, size, invoked, indexed, filled, advance_first,
    predecessor, installed, desc.prepared.Receipt.impl.outcome, tagged, desc.prepared.Receipt.impl.owner, absent]

set_option backward.isDefEq.respectTransparency false in
private theorem returned_from_entry {S I E : Type} {storage : Storage S} {handoff : Handoff I}
    {initial next : S} (started : Initialized storage handoff initial next)
    (invoker : vave.continuation.protected.Invoker I E) (limits : desc.prepared.Limits)
    (size : handoff.suffix.invocations = ok 1#usize) (single : handoff.suffix.tails.val.length = 0)
    {progress : Progress E} {after : desc.Store} {final : I}
    (emitted : Residual.resume_with invoker started.entry handoff.store limits handoff.provider =
      ok (progress, after, final)) :
    ReturnedStart storage invoker limits handoff initial (.Ok progress) after next final := by
  have active : started.entry.next < 1#usize := by
    change 0#usize < 1#usize
    decide
  have length : started.entry.journal.slots.val.length = (1#usize).val := by
    rw [show started.entry.journal = started.journal from rfl, journal_length started.cut.journal, single]
    rfl
  have filled : started.entry.journal.filled = started.entry.next :=
    UScalar.eq_of_val_eq started.cut.journal.2.1
  have publish {receipt : desc.prepared.Receipt} {execution : Execution} {store : desc.Store} {provider : I}
      (called : invoker.invoke handoff.provider handoff.store handoff.suffix.first handoff.attempted limits =
        ok (.Ok receipt, provider, store))
      (run : Run invoker limits started.entry handoff.store handoff.provider (.Stopped execution)
        store provider [receipt] 1) (tag : Publication receipt execution.stop) :
      ReturnedStart storage invoker limits handoff initial (.Ok progress) after next final := by
    have same := Result.ok.inj (run.emitted.symm.trans emitted)
    simp only [Prod.mk.injEq] at same
    rcases same with ⟨rfl, rfl, rfl⟩
    have ended := run.end_at handoff.suffix handoff.attempted [] started.cut
    exact .published started called run tag (Receipt.journal_receipt _ _ _ ended.2.1 0#usize)
  cases invoked : invoker.invoke handoff.provider handoff.store handoff.suffix.first handoff.attempted limits with
  | fail reason =>
    have failed := body_failed invoker started.entry handoff.store limits handoff.provider 1#usize
      handoff.suffix.first reason size active started.pending invoked
    unfold Residual.resume_with Residual.resume_with_loop at emitted
    rw [loop.eq_1] at emitted
    dsimp only at emitted
    rw [failed] at emitted
    simp at emitted
  | div =>
    have diverged := body_diverged invoker started.entry handoff.store limits handoff.provider 1#usize
      handoff.suffix.first size active started.pending invoked
    unfold Residual.resume_with Residual.resume_with_loop at emitted
    rw [loop.eq_1] at emitted
    dsimp only at emitted
    rw [diverged] at emitted
    simp at emitted
  | ok output =>
    obtain ⟨result, actualFinal, actualAfter⟩ := output
    cases result with
    | Err error =>
      have returned := resume_denied invoker started.entry handoff.store actualAfter limits handoff.provider
        actualFinal error 1#usize handoff.suffix.first size active started.pending invoked
      have same := Result.ok.inj (returned.symm.trans emitted)
      simp only [Prod.mk.injEq] at same
      rcases same with ⟨rfl, rfl, rfl⟩
      exact .preparationPaused started invoked (Receipt.journal_receipt _ [] _ started.cut.journal 0#usize)
    | Ok receipt =>
      cases tagged : receipt.outcome.tag with
      | Ok =>
        cases returned : receipt.owner with
        | none =>
          rw [no_owner_cannot_return started invoker limits size single invoked tagged returned] at emitted
          cases emitted
        | some owner =>
          let finished := nextResidual started.entry 1#usize false owner receipt
          let execution : Execution := ⟨handoff.suffix, finished.journal, .Completed⟩
          have run : Run invoker limits started.entry handoff.store handoff.provider
              (.Stopped execution) actualAfter actualFinal [receipt] 1 :=
            .continued _ _ _ 1#usize 1#usize _ actualAfter actualFinal receipt owner false _ _ _ [] 0
              size active length filled advance_first rfl started.pending invoked tagged returned
              (by intro impossible; change 1 < 1 at impossible; omega) (fun _ => rfl)
              (.completed finished actualAfter actualFinal 1#usize size (by change ¬ 1#usize < 1#usize; decide))
          exact publish invoked run (.completed tagged owner returned)
      | Refusal =>
        let run := Run.stopped (invoker := invoker) (limits := limits) started.entry handoff.store handoff.provider
          1#usize 1#usize handoff.suffix.first actualAfter actualFinal receipt .Refused
          size active length filled advance_first rfl started.pending invoked (.inl ⟨rfl, tagged⟩)
        exact publish invoked run (.refused tagged)
      | Fault =>
        let run := Run.stopped (invoker := invoker) (limits := limits) started.entry handoff.store handoff.provider
          1#usize 1#usize handoff.suffix.first actualAfter actualFinal receipt .Faulted
          size active length filled advance_first rfl started.pending invoked (.inr ⟨rfl, tagged⟩)
        exact publish invoked run (.faulted tagged)

private theorem bind_ok {A B : Type} (value : Result A) (next : A → Result B) (returned : B) :
    (value >>= next) = ok returned ↔ ∃ intermediate, value = ok intermediate ∧ next intermediate = ok returned := by
  cases value <;> simp

set_option backward.isDefEq.respectTransparency false in
/-- Invert the actual generated return of one admitted suffix. The caller
supplies neither the allocator's choice nor an invocation return. -/
theorem returned_start {S I E : Type} (storage : Storage S) (contents : StorageContents storage)
    (invoker : vave.continuation.protected.Invoker I E) (limits : desc.prepared.Limits)
    (handoff : Handoff I) (compiled : Compiled handoff.suffix) (single : handoff.suffix.tails.val.length = 0)
    {initial next : S} {result : core.result.Result (Progress E) StartFailure}
    {after : desc.Store} {final : I}
    (returned : handoff.suffix.start_backed storage invoker handoff.store handoff.attempted limits
      initial handoff.provider = ok (result, after, next, final)) :
    ReturnedStart storage invoker limits handoff initial result after next final := by
  obtain ⟨count, counted, value, _⟩ := compiled_count handoff.suffix compiled
  have size : count = 1#usize := UScalar.eq_of_val_eq (by simpa [single] using value)
  subst count
  cases reserved : storage.receipts initial 1#usize with
  | fail reason =>
    simp [Prepared.start_backed, counted, Journal.new_with, reserved] at returned
  | div =>
    simp [Prepared.start_backed, counted, Journal.new_with, reserved] at returned
  | ok output =>
    obtain ⟨reservation, storageAfter⟩ := output
    cases reservation with
    | Err error =>
      have denied := start_denial storage invoker handoff.suffix handoff.store handoff.attempted limits
        1#usize initial storageAfter handoff.provider error counted reserved
      have same := Result.ok.inj (denied.symm.trans returned)
      simp only [Prod.mk.injEq] at same
      rcases same with ⟨rfl, rfl, rfl, rfl⟩
      exact .reservationDenied reserved
    | Ok backing =>
      obtain ⟨journal, created, journalAt⟩ :=
        journal_created storage contents 1#usize initial storageAfter backing reserved
      let started : Initialized storage handoff initial storageAfter :=
        ⟨backing, journal, reserved, created, initial_cut _ compiled _ _ (by simpa [single] using journalAt)⟩
      simp only [Prepared.start_backed, counted, created, bind_tc_ok] at returned
      obtain ⟨⟨progress, actualAfter, actualFinal⟩, emitted, matched⟩ := (bind_ok _ _ _).mp returned
      have same := Result.ok.inj matched
      simp only [Prod.mk.injEq] at same
      rcases same with ⟨rfl, rfl, rfl, rfl⟩
      exact returned_from_entry started invoker limits counted single emitted

/-- For a lawful invoker, denials preserve the store. An entered stop adds
exactly the trace of the receipt installed in the suffix journal. -/
theorem ReturnedStart.store_effects {S I E : Type} {storage : Storage S}
    {invoker : vave.continuation.protected.Invoker I E} {limits : desc.prepared.Limits}
    {handoff : Handoff I} {initial next : S} {result : core.result.Result (Progress E) StartFailure}
    {after : desc.Store} {final : I}
    (outcome : ReturnedStart storage invoker limits handoff initial result after next final)
    (law : InvocationLaw invoker) (wf : Desc.Wf handoff.store) :
    Desc.Wf after ∧
      match result with
      | .Err _ | .Ok (.Paused ..) => after = handoff.store
      | .Ok (.Stopped execution) =>
        ∃ receipt, Execution.receipt execution 0#usize = ok (some receipt) ∧
          Publication receipt execution.stop ∧ after.trace.val = handoff.store.trace.val ++ receipt.outcome.trace.val := by
  cases outcome with
  | reservationDenied => exact ⟨wf, rfl⟩
  | preparationPaused _ invoked _ =>
    have same := law.denied handoff.provider handoff.store handoff.suffix.first handoff.attempted limits
      _ _ _ invoked
    change Desc.Wf after ∧ after = handoff.store
    exact ⟨same.symm ▸ wf, same⟩
  | published started _ run publication first =>
    obtain ⟨finalWf, trace⟩ := run.store_trace law handoff.suffix handoff.attempted [] started.cut wf
    exact ⟨finalWf, _, first, publication, by simpa [receiptTrace] using trace⟩

/-- The historical execution retained by the handoff wrapper in any returned attempt. -/
def retainedPrefix {S I E : Type} : Attempt S I E → Execution
  | .reservationDenied _ recovered _ => recovered.prefixExecution
  | .started prefixExecution .. => prefixExecution

/-- The wrapper keeps the same historical execution in every returned branch.
Its pure getters still address that execution, independently of current ownership. -/
theorem attempt_retains_prefix {S I E : Type} (storage : Storage S)
    (invoker : vave.continuation.protected.Invoker I E) (limits : desc.prepared.Limits)
    (handoff : Handoff I)
    {initial next : S} {result : core.result.Result (Progress E) StartFailure}
    {after : desc.Store} {final : I}
    (returned : handoff.suffix.start_backed storage invoker handoff.store handoff.attempted limits
      initial handoff.provider = ok (result, after, next, final)) :
    ∃ observed, attempt storage invoker limits handoff initial = ok observed ∧
      retainedPrefix observed = handoff.prefixExecution := by
  cases result with
  | Err failure =>
    let recovered : Handoff I :=
      ⟨handoff.prefixExecution, failure.prepared, after, failure.attempted, final⟩
    exact ⟨.reservationDenied failure.error recovered next, by simp [attempt, returned, StartFailure.into_parts,
      recovered], rfl⟩
  | Ok progress =>
    exact ⟨.started handoff.prefixExecution progress after next final, by simp [attempt, returned], rfl⟩

end Minerva.Verification.Vave.SuffixStart

/-- info: 'Minerva.Verification.Vave.SuffixStart.Initialized.pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.SuffixStart.Initialized.pending

/-- info: 'Minerva.Verification.Vave.SuffixStart.ReturnedStart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.SuffixStart.ReturnedStart

/-- info: 'Minerva.Verification.Vave.SuffixStart.returned_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.SuffixStart.returned_start

/-- info: 'Minerva.Verification.Vave.SuffixStart.ReturnedStart.store_effects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.SuffixStart.ReturnedStart.store_effects

/-- info: 'Minerva.Verification.Vave.SuffixStart.attempt_retains_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.SuffixStart.attempt_retains_prefix
