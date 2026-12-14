import Minerva.Verification.Vave.SequenceCaller
import Vav.RecordConstruction
import Vav.Checker.Canonical

/-! Admitted finite sources and actual-call pause controls. Native backing is separate. -/

open Aeneas Aeneas.Std Result ControlFlow WP affectio vav_core
open vave.continuation.sequence

namespace Minerva.Verification.Vave.Sequence.Examples

open Vav Vav.Indexed Vav.Observation

private def term (arity : Usize) (bit : Bool) : term.Term := ⟨arity, .Literal bit⟩

private def bytes (bit : Bool) : alloc.vec.Vec U8 :=
  ⟨targetCanonicalBytes (.Literal bit), by
    cases bit <;> simp only [targetCanonicalBytes, Indexed.literalBytes, Bool.false_eq_true,
      ↓reduceIte, List.length_append, List.length_cons, List.length_nil] <;> scalar_tac⟩

private def quotation (arity : Usize) (bit : Bool) : encoding.Quotation :=
  ⟨⟨arity, .Literal bit⟩, term arity bit, bytes bit⟩

private theorem quoted (arity : Usize) (bit : Bool) :
    quote_encoding (term arity bit) (bytes bit) = ok (.Ok (quotation arity bit)) :=
  (Vav.Quotation.construct_iff _ _ _).mpr
    ⟨Vav.Checker.validate_canonical _ _ _ rfl (by cases bit <;> decide), rfl⟩

private def lengths : assignment.Lengths := ⟨1#usize, 1#usize⟩

private def declaration : assignment.Declaration :=
  ⟨⟨term 1#usize true, alloc.vec.Vec.deref (bytes true)⟩, 0#usize, lengths⟩

private def assignment : assignment.Quotation := ⟨quotation 1#usize true, 0#usize, lengths⟩

private theorem declared : admit_assignment declaration.condition lengths = ok (.Ok declaration) :=
  (Vav.AssignmentAdmission.admit_iff _ _ _).mpr ⟨rfl, rfl, rfl, by decide⟩

private theorem realized :
    Vav.AssignmentRealization.Realizes (.Literal true) ⟨1, by decide⟩ declaration :=
  Vav.Quotation.realizes (term 1#usize true) (bytes true) (quotation 1#usize true) ⟨1, by decide⟩ rfl
    trivial (quoted 1#usize true) _ rfl lengths declaration declared

private def template (body : record.Body) : record.Program := ⟨assignment, body⟩

private def consumer (bit : Bool) : record.continuation.Continuation := ⟨bit, quotation 2#usize bit⟩

private def checked (body : record.Body) (bodyChecked : Vav.RecordSource.Checked body (.first : Entry 1))
    (bit : Bool) : Desc.Vave.Record.Checked (template body) (consumer bit) where
  declaration := declaration
  view := rfl
  scope := ⟨1, by decide⟩
  realized := realized
  entry := .first
  body := bodyChecked
  cases := ⟨bit, .lit bit⟩
  selector := ⟨rfl, rfl, .literal bit, quoted 2#usize bit⟩

private def raw (body : record.Body) : owned.sequence.Source :=
  ⟨0#u8, ⟨.Append, .Constant false⟩,
    ⟨[⟨.Append, template body, consumer true⟩, ⟨.Append, template body, consumer false⟩], by scalar_tac⟩⟩

private def captured (body : record.Body) : owned.sequence.Captured :=
  ⟨⟨raw body⟩, alloc.vec.Vec.new Bool⟩

private theorem records_checked (body : record.Body)
    (bodyChecked : Vav.RecordSource.Checked body (.first : Entry 1)) : RecordsChecked (captured body) := by
  intro tail member
  simp only [captured, raw, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl
  all_goals exact ⟨checked body bodyChecked _, (), rfl, fun slot => Fin.elim0 slot⟩

/-- All three source stages and their existing record-realization premises are inhabited. -/
theorem three_stage_admission :
    ∃ body, first_record 1#usize = ok (.Ok body) ∧
      owned.sequence.Program.admit (raw body) 3#usize = ok (.Ok ⟨raw body⟩) ∧
      owned.sequence.Program.capture ⟨raw body⟩ (alloc.vec.Vec.new Bool) = ok (.Ok (captured body)) ∧
      RecordsChecked (captured body) := by
  obtain ⟨body, constructed, bodyChecked⟩ := Vav.RecordConstruction.first 1#usize (by decide)
  refine ⟨body, constructed, (admission_iff _ _ _).mpr ?_, (capture_iff _ _ _).mpr ⟨rfl, rfl⟩,
    records_checked body bodyChecked⟩
  exact ⟨by change 3 ≤ 3; decide,
    by simp [SourceScoped, TailScoped, Vav.Owned.PureScoped, raw, template, assignment], rfl⟩

private theorem constant_selection (body : record.Body)
    (bodyChecked : Vav.RecordSource.Checked body (.first : Entry 1)) (receipt : desc.prepared.Receipt)
    (readout bit : Bool) :
    owned.continuation.TailView.select ⟨.Append, template body, consumer bit, Slice.new Bool⟩ receipt readout = ok bit := by
  have selected := view_selection_eq .Append (template body) (consumer bit) (checked body bodyChecked bit)
    () (Slice.new Bool) ⟨rfl, fun slot => Fin.elim0 slot⟩ receipt readout
  simpa [checked, Vav.RecordContinuation.Cases.eval, Vav.Indexed.eval] using selected

/-- Each submitted consumer selects its own constant, independently of the later Store. -/
theorem distinct_tail_selection (body : record.Body)
    (bodyChecked : Vav.RecordSource.Checked body (.first : Entry 1)) (receipt : desc.prepared.Receipt)
    (readout : Bool) :
    owned.continuation.TailView.select ⟨.Append, template body, consumer true, Slice.new Bool⟩ receipt readout = ok true ∧
    owned.continuation.TailView.select ⟨.Append, template body, consumer false, Slice.new Bool⟩ receipt readout = ok false := by
  exact ⟨constant_selection body bodyChecked receipt readout true,
    constant_selection body bodyChecked receipt readout false⟩

theorem zero_budget_rejected (body : record.Body) :
    ¬ ∃ program, owned.sequence.Program.admit (raw body) 0#usize = ok (.Ok program) := by
  rintro ⟨program, actual⟩
  have bound := ((admission_iff _ _ _).mp actual).1
  change 3 ≤ 0 at bound
  omega

/-- A forged occupied reservation cannot establish initialized journal contents. -/
theorem occupied_storage_rejected :
    ¬ StorageContents (S := Unit)
      ⟨fun _ _ => ok (.Ok ⟨[⟨Desc.Source.primitive .Append false, Desc.Source.primitive .Append true⟩], by scalar_tac⟩, ()),
        fun _ _ => ok (.Ok (alloc.vec.Vec.new (Option desc.prepared.Receipt)), ())⟩ := by
  intro law
  have empty := law.alternatives () 0#usize _ () rfl
  simp at empty

/-- Arbitrary returning preparation errors retain an initialized cut and provider writeback. -/
theorem returning_error_keeps_pending {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (residual : Residual) (before after : desc.Store) (limits : desc.prepared.Limits)
    (provider next : I) (error : desc.prepared.PrepareError E) (count : Usize) (program : desc.Program)
    (size : Prepared.invocations residual.prepared = ok count) (within : residual.next < count)
    (picked : Residual.pending residual = ok program)
    (call : invoker.invoke provider before program residual.attempted limits = ok (.Err error, next, after)) :
    Residual.resume_with invoker residual before limits provider = ok (.Paused error residual, after, next) ∧
      Residual.pending residual = ok program :=
  ⟨resume_denied invoker residual before after limits provider next error count program size within picked call, picked⟩

/-- A strict unfinished journal cannot be reported as completed by an actual return. -/
theorem premature_completion_rejected {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    {limits : desc.prepared.Limits} {residual : Residual} {before after : desc.Store} {provider final : I}
    {execution : Execution} {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits residual before provider (.Stopped execution) after final receipts attempts)
    (prepared : Prepared) (entry : desc.Handle) (history : List desc.prepared.Receipt)
    (cut : AtCut prepared entry history residual)
    (short : (history ++ receipts).length < prepared.tails.val.length + 1) : execution.stop ≠ .Completed := by
  intro complete
  have post := run.end_at prepared entry history cut
  simp only [EndAt, StoppedAt, complete] at post
  omega

/-- The bound counts one attempt here, not a globally bounded number of retries. -/
theorem denial_may_advance_provider (before : desc.Store) (program : desc.Program)
    (owner : desc.Handle) (limits : desc.prepared.Limits) (attempts : Nat) :
    (vave.continuation.protected.Invoker.mk
      (fun state store _ _ _ => ok (.Err (.Storage ()), state + 1, store)) :
      vave.continuation.protected.Invoker Nat Unit).invoke attempts before program owner limits =
      ok (.Err (.Storage ()), attempts + 1, before) := rfl

private def plan (body : record.Body) : Prepared :=
  ⟨captured body, Desc.Source.primitive .Append false,
    ⟨[⟨Desc.Source.primitive .Append false, Desc.Source.primitive .Append true⟩,
      ⟨Desc.Source.primitive .Append false, Desc.Source.primitive .Append true⟩], by scalar_tac⟩⟩

private def emptyJournal : Journal := ⟨⟨[none, none, none], by scalar_tac⟩, 0#usize⟩

private theorem small_successor (index next : Usize) (distance : next.val = index.val + 1) :
    index + 1#usize = ok next := by
  obtain ⟨value, actual, added⟩ := spec_imp_exists
    (Usize.add_spec (x := index) (y := 1#usize) (by have := next.hmax; scalar_tac))
  have same : value = next := UScalar.eq_of_val_eq (by scalar_tac)
  simpa only [same] using actual

private theorem plan_count (body : record.Body) : Prepared.invocations (plan body) = ok 3#usize := by
  have compiled : Compiled (plan body) := by
    refine ⟨⟨?_, rfl⟩, by change 3 ≤ Usize.max; scalar_tac, rfl, false, rfl, rfl⟩
    simp [SourceScoped, TailScoped, Vav.Owned.PureScoped, plan, captured, raw, template, assignment]
  obtain ⟨count, size, value, _⟩ := compiled_count (plan body) compiled
  have same : count = 3#usize := UScalar.eq_of_val_eq value
  simpa only [same] using size

private theorem plan_selected (body : record.Body)
    (bodyChecked : Vav.RecordSource.Checked body (.first : Entry 1))
    (receipt : desc.prepared.Receipt) (state : desc.State)
    (snapshot : receipt.outcome.resource = some state) :
    Prepared.selected (plan body) 0#usize receipt = ok true ∧
    Prepared.selected (plan body) 1#usize receipt = ok false := by
  let readout : Bool := ¬ ((alloc.vec.Vec.len state.prefix).val % (2#usize).val == 0)
  have first := Desc.vec_index (plan body).source.program.source.tails 0#usize (by change 0 < 2; decide)
  have second := Desc.vec_index (plan body).source.program.source.tails 1#usize (by change 1 < 2; decide)
  have withinFirst : 0#usize < alloc.vec.Vec.len (plan body).source.program.source.tails := by change 0 < 2; decide
  have withinSecond : 1#usize < alloc.vec.Vec.len (plan body).source.program.source.tails := by change 1 < 2; decide
  have firstTail : owned.sequence.Captured.tail (plan body).source 0#usize =
      ok (some ⟨.Append, template body, consumer true, Slice.new Bool⟩) := by
    simp only [owned.sequence.Captured.tail, withinFirst, if_true, first,
      owned.continuation.TailView.new, bind_tc_ok]
    rfl
  have secondTail : owned.sequence.Captured.tail (plan body).source 1#usize =
      ok (some ⟨.Append, template body, consumer false, Slice.new Bool⟩) := by
    simp only [owned.sequence.Captured.tail, withinSecond, if_true, second,
      owned.continuation.TailView.new, bind_tc_ok]
    rfl
  constructor
  · simpa only [Prepared.selected, vav.owned.sequence.Captured.tail, firstTail, bind_tc_ok,
      desc.prepared.Receipt.impl.outcome, snapshot,
      core.num.Usize.is_multiple_of, UScalar.is_multiple_of, vav.owned.continuation.TailView.select,
      readout] using constant_selection body bodyChecked receipt readout true
  · simpa only [Prepared.selected, vav.owned.sequence.Captured.tail, secondTail, bind_tc_ok,
      desc.prepared.Receipt.impl.outcome, snapshot,
      core.num.Usize.is_multiple_of, UScalar.is_multiple_of, vav.owned.continuation.TailView.select,
      readout] using constant_selection body bodyChecked receipt readout false

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual factory returns give A, a B denial, then B+C, without a second A call. -/
theorem three_stage_pause_resume {R E : Type} (reserve : desc.prepared.Reservation R E)
    (body : record.Body) (bodyChecked : Vav.RecordSource.Checked body (.first : Entry 1))
    (before middle afterB afterC : desc.Store) (entry ownerA ownerB ownerC : desc.Handle)
    (small large : desc.prepared.Limits) (initial second third final : R)
    (a b c : desc.prepared.Receipt) (stateA stateB : desc.State)
    (firstCall : (Desc.Vave.Protected.factory reserve).invoke initial before
      (Desc.Source.primitive .Append false) entry small = ok (.Ok a, second, middle))
    (denied : (Desc.Vave.Protected.factory reserve).invoke second middle
      (Desc.Source.primitive .Append true) ownerA small = ok (.Err .PrefixLimit, second, middle))
    (secondCall : (Desc.Vave.Protected.factory reserve).invoke second middle
      (Desc.Source.primitive .Append true) ownerA large = ok (.Ok b, third, afterB))
    (thirdCall : (Desc.Vave.Protected.factory reserve).invoke third afterB
      (Desc.Source.primitive .Append false) ownerB large = ok (.Ok c, final, afterC))
    (aTag : a.outcome.tag = .Ok) (bTag : b.outcome.tag = .Ok) (cTag : c.outcome.tag = .Ok)
    (aOwner : a.owner = some ownerA) (bOwner : b.owner = some ownerB) (cOwner : c.owner = some ownerC)
    (aState : a.outcome.resource = some stateA) (bState : b.outcome.resource = some stateB) :
    let start : Residual := ⟨plan body, 0#usize, false, entry, emptyJournal⟩
    let paused : Residual := nextResidual start 1#usize true ownerA a
    let advanced : Residual := nextResidual paused 2#usize false ownerB b
    let completed : Residual := nextResidual advanced 3#usize false ownerC c
    Residual.resume_with (Desc.Vave.Protected.factory reserve) start before small initial =
      ok (.Paused .PrefixLimit paused, middle, second) ∧
    Residual.resume_with (Desc.Vave.Protected.factory reserve) paused middle large second =
      ok (.Stopped ⟨plan body, completed.journal, .Completed⟩, afterC, final) ∧
    JournalAt paused.journal [a] 3 ∧ JournalAt completed.journal [a, b, c] 3 := by
  dsimp only
  let start : Residual := ⟨plan body, 0#usize, false, entry, emptyJournal⟩
  let paused := nextResidual start 1#usize true ownerA a
  let advanced := nextResidual paused 2#usize false ownerB b
  let completed := nextResidual advanced 3#usize false ownerC c
  have pickedA : Residual.pending start = ok (Desc.Source.primitive .Append false) := rfl
  have pickedB : Residual.pending paused = ok (Desc.Source.primitive .Append true) := by
    exact pending_tail (plan body) 1#usize true ownerA paused.journal 0#usize _ (by decide)
      (successor_predecessor 0#usize 1#usize rfl)
      (Desc.vec_index (plan body).tails 0#usize (by change 0 < 2; decide))
  have pickedC : Residual.pending advanced = ok (Desc.Source.primitive .Append false) := by
    exact pending_tail (plan body) 2#usize false ownerB advanced.journal 1#usize _ (by decide)
      (successor_predecessor 1#usize 2#usize rfl)
      (Desc.vec_index (plan body).tails 1#usize (by change 1 < 2; decide))
  have size := plan_count body
  have pauseRun := Run.continued (invoker := Desc.Vave.Protected.factory reserve) (limits := small)
    start before initial 3#usize 1#usize _ middle second a ownerA true _ middle second [] 1 size
    (by change 0 < 3; decide) rfl rfl (small_successor 0#usize 1#usize rfl) rfl pickedA firstCall aTag aOwner
    (fun _ => (plan_selected body bodyChecked a stateA aState).1) (by intro impossible; change 3 ≤ 1 at impossible; omega)
    (.denied paused middle second 3#usize _ middle second .PrefixLimit size (by change 1 < 3; decide) pickedB denied)
  have finalRun := Run.completed (invoker := Desc.Vave.Protected.factory reserve) (limits := large)
    completed afterC final 3#usize size (by change ¬ (3 < 3); decide)
  have lastRun := Run.continued advanced afterB third 3#usize 3#usize _ afterC final c ownerC false _ afterC
    final [] 0 size (by change 2 < 3; decide) (by simp [advanced, paused, nextResidual, start, emptyJournal]) rfl
    (small_successor 2#usize 3#usize rfl) rfl pickedC thirdCall cTag cOwner
    (by intro impossible; change 3 < 3 at impossible; omega) (fun _ => rfl) finalRun
  have restRun := Run.continued paused middle second 3#usize 2#usize _ afterB third b ownerB false _ afterC final
    [c] 1 size (by change 1 < 3; decide) (by simp [paused, nextResidual, start, emptyJournal]) rfl
    (small_successor 1#usize 2#usize rfl) rfl pickedB secondCall bTag bOwner
    (fun _ => (plan_selected body bodyChecked b stateB bState).2)
    (by intro impossible; change 3 ≤ 2 at impossible; omega) lastRun
  refine ⟨pauseRun.emitted, restRun.emitted, ?_, ?_⟩
  · exact journal_installed emptyJournal [] 3 (by exact ⟨by decide, rfl, rfl⟩)
      0#usize 1#usize rfl (by decide) rfl a
  · exact journal_installed advanced.journal [a, b] 3
      (journal_installed paused.journal [a] 3
        (journal_installed emptyJournal [] 3 ⟨by decide, rfl, rfl⟩ 0#usize 1#usize rfl (by decide) rfl a)
        1#usize 2#usize rfl (by change 1 < 3; decide) rfl b)
      2#usize 3#usize rfl (by change 2 < 3; decide) rfl c

end Minerva.Verification.Vave.Sequence.Examples

/-- info: 'Minerva.Verification.Vave.Sequence.Examples.three_stage_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Examples.three_stage_admission

/-- info: 'Minerva.Verification.Vave.Sequence.Examples.distinct_tail_selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Examples.distinct_tail_selection

/-- info: 'Minerva.Verification.Vave.Sequence.Examples.zero_budget_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Examples.zero_budget_rejected

/-- info: 'Minerva.Verification.Vave.Sequence.Examples.occupied_storage_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Examples.occupied_storage_rejected

/-- info: 'Minerva.Verification.Vave.Sequence.Examples.returning_error_keeps_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Examples.returning_error_keeps_pending

/-- info: 'Minerva.Verification.Vave.Sequence.Examples.premature_completion_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Examples.premature_completion_rejected

/-- info: 'Minerva.Verification.Vave.Sequence.Examples.denial_may_advance_provider' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Examples.denial_may_advance_provider

/-- info: 'Minerva.Verification.Vave.Sequence.Examples.three_stage_pause_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Examples.three_stage_pause_resume
