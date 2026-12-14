import Minerva.Verification.VavSequenceFamily.Receipt

/-! The native record of a two-invocation sequence uses its committed producer
at ordinal zero. Sequence progress and the current store remain part of the
operational return. -/

namespace Minerva.Verification.Vave.ReceiptIndexedBind

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence
open Minerva.Verification.Vave.Sequence
open Minerva.Verification.VavSequenceFamily

/-- A complete ordered native observation at a given receipt. -/
structure Observes (result : record.Record desc.prepared.Receipt)
    (receipt : desc.prepared.Receipt) (entries : List Bool) : Prop where
  witness : result.witness = receipt
  length : result.length.val = entries.length
  get : ∀ index : Usize, get_record result index = ok entries[index.val]?

/-- Equal reads force the same witness and the same list of entries. -/
theorem Observes.unique {result : record.Record desc.prepared.Receipt}
    {first second : desc.prepared.Receipt} {left right : List Bool}
    (a : Observes result first left) (b : Observes result second right) :
    first = second ∧ left = right := by
  refine ⟨a.witness.symm.trans b.witness, ?_⟩
  apply List.ext_getElem?
  intro index
  by_cases within : index < left.length
  · have representable : index ≤ Usize.max := by
      rw [← a.length] at within
      have := result.length.hmax
      scalar_tac
    let machine := Usize.ofNatCore index (by scalar_tac)
    exact Result.ok.inj ((a.get machine).symm.trans (b.get machine))
  · have same := a.length.symm.trans b.length
    rw [List.getElem?_eq_none (Nat.le_of_not_lt within),
      List.getElem?_eq_none (by omega)]

/-- The source entry function, in the order used by native record getters. -/
def sourceEntries {template : record.Program} {consumer : record.continuation.Continuation}
    (checked : Desc.Vave.Record.Checked template consumer)
    (values : Vav.Indexed.Env checked.declaration.«parameters».val) (readout : Bool) : List Bool :=
  List.ofFn ((checked.realized.checked.code.recordCode checked.entry).eval values readout).2

set_option backward.isDefEq.respectTransparency false in
theorem observe_contact (prepared : Prepared) (history : List desc.prepared.Receipt)
    (index : Usize) (result : record.Record desc.prepared.Receipt) (state : desc.State)
    (contact : Receipt.Contact prepared history index result state)
    (checked : Desc.Vave.Record.Checked
      (prepared.source.program.source.tails.val[index.val]'contact.within).template
      (prepared.source.program.source.tails.val[index.val]'contact.within).consumer)
    (values : Vav.Indexed.Env checked.declaration.«parameters».val)
    (agree : Vav.Evaluation.Captures values (alloc.vec.Vec.deref prepared.source.captures)) :
    Observes result result.witness (sourceEntries checked values (Readout.odd state.prefix.val.length)) := by
  let tail := prepared.source.program.source.tails.val[index.val]'contact.within
  let captures := alloc.vec.Vec.deref prepared.source.captures
  let readout := Readout.odd state.prefix.val.length
  have count : Slice.len captures = checked.declaration.«parameters» :=
    UScalar.eq_of_val_eq agree.1
  have declaration : assignment.Quotation.declaration tail.template.assignment = ok checked.declaration :=
    checked.view
  have returned : bind_record tail.template result.witness readout captures = ok (.Ok result) := by
    simp only [bind_record, record.Program.bind, declaration, bind_tc_ok, count,
      assignment.Declaration.impl.parameters, bne_self_eq_false, Bool.false_eq_true, if_false]
    have bound : record.Program.bind_captures tail.template result.witness readout captures = ok result :=
      contact.bound
    rw [bound]
    rfl
  obtain ⟨_, length, get⟩ := Vav.RecordBinding.bind_get tail.template checked.declaration checked.view
    checked.realized checked.entry checked.body result.witness readout values captures agree result returned
  refine ⟨rfl, by simpa only [sourceEntries, List.length_ofFn] using length, ?_⟩
  intro offset
  change get_record result offset = ok (sourceEntries checked values readout)[offset.val]?
  rw [sourceEntries, List.getElem?_ofFn, get offset]
  split <;> simp_all

/-- One native getter yields the ordered entries and exact witness of its source tail. -/
theorem paused_record (prepared : Prepared) (entry : desc.Handle)
    (history : List desc.prepared.Receipt) (paused : Residual)
    (cut : AtCut prepared entry history paused) (records : RecordsChecked prepared.source) (index : Usize)
    (result : record.Record desc.prepared.Receipt)
    (actual : Residual.record_for_tail paused index = ok (some result)) :
    ∃ (state : desc.State) (contact : Receipt.Contact prepared history index result state)
      (checked : Desc.Vave.Record.Checked
        (prepared.source.program.source.tails.val[index.val]'contact.within).template
        (prepared.source.program.source.tails.val[index.val]'contact.within).consumer)
      (values : Vav.Indexed.Env checked.declaration.«parameters».val),
      Vav.Evaluation.Captures values (alloc.vec.Vec.deref prepared.source.captures) ∧
      Observes result result.witness (sourceEntries checked values (Readout.odd state.prefix.val.length)) := by
  obtain ⟨state, contact⟩ := (Receipt.residual_record_iff prepared entry history paused cut index result).mp actual
  obtain ⟨checked, values, agree⟩ := records _ (List.getElem_mem contact.within)
  exact ⟨state, contact, checked, values, agree,
    observe_contact prepared history index result state contact checked values agree⟩

/-- The two attempts in an actual prefix pause are the first commit and the
denied prepared tail. The latter returns the store produced by the commit. -/
theorem prefix_pause_calls {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    {limits : desc.prepared.Limits} {start paused : Residual} {before middle : desc.Store}
    {initial next : I} {receipt : desc.prepared.Receipt}
    (law : InvocationLaw invoker)
    (run : Run invoker limits start before initial (.Paused .PrefixLimit paused) middle next [receipt] 2) :
    ∃ (first tail : desc.Program) (provider : I),
      Residual.pending start = ok first ∧
      Residual.pending paused = ok tail ∧
      invoker.invoke initial before first start.attempted limits = ok (.Ok receipt, provider, middle) ∧
      invoker.invoke provider middle tail paused.attempted limits = ok (.Err .PrefixLimit, next, middle) := by
  cases run with
  | continued residual store initial count index first committed provider receipt owner selected
      progress after next receipts attempts size within length filled advance distance firstPicked
      firstCall tagged returned selection finished rest =>
    cases rest with
    | denied residual' store' provider' count' tail after' next' error size' within' tailPicked denied =>
      have same := law.denied _ _ _ _ _ _ _ _ denied
      subst committed
      exact ⟨first, tail, provider, firstPicked, tailPicked, firstCall, denied⟩

/-- A completed return at the one-tail cut enters exactly one call. It retains
the original ordinal-zero record and appends only the tail receipt and trace. -/
theorem resume_completed {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    {limits : desc.prepared.Limits} {prepared : Prepared} {entry : desc.Handle}
    {paused : Residual} {middle after : desc.Store} {provider final : I}
    {first : desc.prepared.Receipt} {value : record.Record desc.prepared.Receipt} {execution : Execution}
    (law : InvocationLaw invoker) (checked : RecordsChecked prepared.source)
    (cut : AtCut prepared entry [first] paused) (oneTail : prepared.tails.val.length = 1)
    (wf : Desc.Wf middle) (got : Residual.record_for_tail paused 0#usize = ok (some value))
    (resumed : Residual.resume_with invoker paused middle limits provider = ok (.Stopped execution, after, final))
    (completed : execution.stop = .Completed) :
    ∃ tail,
      Run invoker limits paused middle provider (.Stopped execution) after final [tail] 1 ∧
      execution.prepared = prepared ∧
      Journal.receipt execution.journal 0#usize = ok (some first) ∧
      Journal.receipt execution.journal 1#usize = ok (some tail) ∧
      Execution.record_for_tail execution 0#usize = ok (some value) ∧
      Desc.Wf after ∧ after.trace.val = middle.trace.val ++ tail.outcome.trace.val := by
  obtain ⟨receipts, attempts, run⟩ := run_of_emitted invoker law limits prepared entry [first]
    paused cut checked middle wf provider _ after final resumed
  have ended := run.end_at prepared entry [first] cut
  have stopped : StoppedAt prepared ([first] ++ receipts) execution := ended
  have size := stopped.2.2
  rw [completed] at size
  have one : receipts.length = 1 := by
    simp only [List.length_append, List.length_singleton, oneTail] at size
    omega
  obtain ⟨tail, rfl⟩ := List.length_eq_one_iff.mp one
  obtain ⟨count, counted, countVal, _⟩ := compiled_count prepared cut.compiled
  have cutIndex : paused.next.val = 1 := cut.index
  have countVal : count.val = 2 := by simpa only [oneTail] using countVal
  rw [← cut.prepared_eq] at counted
  have atMost := run.attempts_le count counted
  have atLeast := run.receipts_le_attempts
  rw [countVal, cutIndex] at atMost
  have single : attempts = 1 := by
    simp only [List.length_singleton] at atLeast
    omega
  subst attempts
  obtain ⟨state, contact⟩ :=
    (Receipt.residual_record_iff prepared entry [first] paused cut 0#usize value).mp got
  let extended : Receipt.Contact prepared ([first] ++ [tail]) 0#usize value state :=
    { contact with occurrence := by simpa using contact.occurrence }
  obtain ⟨afterWf, trace⟩ := run.store_trace law prepared entry [first] cut wf
  exact ⟨tail, run, stopped.1, Receipt.journal_receipt _ _ _ stopped.2.1 0#usize,
    Receipt.journal_receipt _ _ _ stopped.2.1 1#usize,
    (Receipt.execution_record_iff prepared ([first] ++ [tail]) execution stopped _ _).mpr ⟨state, extended⟩,
    afterWf, by simpa only [receiptTrace, List.flatMap_cons, List.flatMap_nil, List.append_nil] using trace⟩

/-- Historical receipts remain readable when the same pending handle is
rejected by the generated factory on a foreign store. -/
theorem foreign_resume {R E : Type} (reserve : desc.prepared.Reservation R E)
    {prepared : Prepared} {entry : desc.Handle} {history : List desc.prepared.Receipt}
    {paused : Residual} (cut : AtCut prepared entry history paused)
    (unfinished : paused.next.val < prepared.tails.val.length + 1)
    (other : desc.Store) (foreign : paused.attempted.store ≠ other.identity)
    (limits : desc.prepared.Limits) (provider : R) :
    Residual.resume_with (Desc.Vave.Protected.factory reserve) paused other limits provider =
      ok (.Paused (.Refused .Foreign) paused, other, provider) := by
  obtain ⟨count, counted, countVal, _⟩ := compiled_count prepared cut.compiled
  rw [← cut.prepared_eq] at counted
  have within : paused.next < count := by
    change paused.next.val < count.val
    rwa [countVal]
  have active : paused.next.val < paused.prepared.tails.val.length + 1 := by
    rwa [cut.prepared_eq]
  obtain ⟨program, picked⟩ := pending_total paused.prepared paused.next paused.selected paused.attempted
    paused.journal active
  have admitted : desc.prepared.admit E other program paused.attempted (Slice.new Bool) limits =
      ok (.Err (.Refused .Foreign)) := by simp [desc.prepared.admit, Desc.view_foreign foreign]
  have factory : desc.prepared.prepared_factory_extraction_root reserve other program paused.attempted
      (Slice.new Bool) limits provider = ok (.Err (.Refused .Foreign), fun _ => other, provider) := by
    simp [desc.prepared.prepared_factory_extraction_root, desc.prepared.prepare,
      desc.prepared.materialize, admitted, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  exact resume_factory_denied reserve paused other other limits provider provider (.Refused .Foreign)
    count program counted within picked
    (Desc.Vave.Protected.factory_error reserve other program paused.attempted limits provider provider
      (.Refused .Foreign) (fun _ => other) factory)

end Minerva.Verification.Vave.ReceiptIndexedBind

/-- info: 'Minerva.Verification.Vave.ReceiptIndexedBind.Observes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ReceiptIndexedBind.Observes

/-- info: 'Minerva.Verification.Vave.ReceiptIndexedBind.Observes.unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ReceiptIndexedBind.Observes.unique

/-- info: 'Minerva.Verification.Vave.ReceiptIndexedBind.sourceEntries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ReceiptIndexedBind.sourceEntries

/-- info: 'Minerva.Verification.Vave.ReceiptIndexedBind.observe_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ReceiptIndexedBind.observe_contact

/-- info: 'Minerva.Verification.Vave.ReceiptIndexedBind.paused_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ReceiptIndexedBind.paused_record

/-- info: 'Minerva.Verification.Vave.ReceiptIndexedBind.prefix_pause_calls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ReceiptIndexedBind.prefix_pause_calls

/-- info: 'Minerva.Verification.Vave.ReceiptIndexedBind.resume_completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ReceiptIndexedBind.resume_completed

/-- info: 'Minerva.Verification.Vave.ReceiptIndexedBind.foreign_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ReceiptIndexedBind.foreign_resume
