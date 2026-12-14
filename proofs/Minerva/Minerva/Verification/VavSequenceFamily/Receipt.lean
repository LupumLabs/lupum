import Minerva.Verification.Vave.SequenceDescent

/-! Actual record getters retain one indexed successful journal receipt and its
complete resource snapshot. These observations grant no current store authority. -/

open Aeneas Aeneas.Std Result ControlFlow WP affectio vav_core
open vave.continuation.sequence
open Minerva.Verification.Vave.Sequence

namespace Minerva.Verification.VavSequenceFamily.Receipt

private theorem bind_ok {A B : Type} (x : Result A) (f : A → Result B) (b : B) :
    (x >>= f) = ok b ↔ ∃ a, x = ok a ∧ f a = ok b := by
  cases x <;> simp

private theorem bind_some {A : Type} (x : Result A) (a : A) :
    (do let b ← x; ok (some b)) = ok (some a) ↔ x = ok a := by
  cases x <;> simp

/-- A getter addresses the committed prefix, rather than searching by receipt equality. -/
theorem journal_receipt (journal : Journal) (history : List desc.prepared.Receipt)
    (count : Nat) (shape : JournalAt journal history count) (index : Usize) :
    Journal.receipt journal index = ok history[index.val]? := by
  by_cases within : index.val < history.length
  · have slots : index.val < journal.slots.val.length := by
      rw [journal_length shape]
      have bounded := shape.1
      omega
    have active : index < journal.filled := by
      change index.val < journal.filled.val
      simpa only [shape.2.1] using within
    have entry : journal.slots.val[index.val] = some history[index.val] := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem slots, shape.2.2]
      rw [List.getElem?_append_left (by simpa using within)]
      simp only [List.getElem?_map, List.getElem?_eq_getElem within, Option.map_some]
    simp only [Journal.receipt, active, if_true, Desc.vec_index _ _ slots, entry, bind_tc_ok,
      List.getElem?_eq_getElem within]
  · have inactive : ¬ index < journal.filled := by
      change ¬ index.val < journal.filled.val
      simpa only [shape.2.1] using within
    simp [Journal.receipt, inactive, List.getElem?_eq_none (Nat.le_of_not_gt within)]

/-- The returned getter selects the old prefix followed by this resume's actual
receipts. In the suffix its ordinal selects the corresponding emitted call. -/
theorem resume_journal_calls {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (law : InvocationLaw invoker) (limits : desc.prepared.Limits)
    (prepared : Prepared) (entry : desc.Handle) (history : List desc.prepared.Receipt)
    (start : Residual) (cut : AtCut prepared entry history start)
    (checked : RecordsChecked prepared.source) (before : desc.Store) (wf : Desc.Wf before)
    (provider : I) (progress : Progress E) (after : desc.Store) (final : I)
    (emitted : Residual.resume_with invoker start before limits provider = ok (progress, after, final)) :
    let getter := match progress with
      | .Paused _ residual => Residual.receipt residual
      | .Stopped execution => Execution.receipt execution
    ∃ (suffix : List desc.prepared.Receipt) (attempts : Nat),
      Run invoker limits start before provider progress after final suffix attempts ∧
      (∀ ordinal : Usize, getter ordinal = ok (history ++ suffix)[ordinal.val]?) ∧
      ∀ (offset : Nat) (ordinal : Usize) (receipt : desc.prepared.Receipt),
        ordinal.val = start.next.val + offset → getter ordinal = ok (some receipt) →
        ∃ (reached : Residual) (store : desc.Store) (current : I) (program : desc.Program)
          (nextStore : desc.Store) (nextProvider : I),
          ResumePrefix invoker limits start before provider offset reached store current ∧
          reached.next = ordinal ∧ Residual.pending reached = ok program ∧
          invoker.invoke current store program reached.attempted limits =
            ok (.Ok receipt, nextProvider, nextStore) := by
  obtain ⟨suffix, attempts, run⟩ := run_of_emitted invoker law limits prepared entry history start cut
    checked before wf provider progress after final emitted
  have ended := run.end_at prepared entry history cut
  have getter (ordinal : Usize) :
      (match (motive := Progress E → Usize → Result (Option desc.prepared.Receipt)) progress with
        | .Paused _ residual => Residual.receipt residual
        | .Stopped execution => Execution.receipt execution) ordinal =
        ok (history ++ suffix)[ordinal.val]? := by
    cases progress with
    | Paused error residual => exact journal_receipt _ _ _ ended.1.journal ordinal
    | Stopped execution => exact journal_receipt _ _ _ ended.2.1 ordinal
  refine ⟨suffix, attempts, run, getter, ?_⟩
  intro offset ordinal receipt index found
  have lookup := Result.ok.inj ((getter ordinal).symm.trans found)
  have initial := cut.index
  rw [List.getElem?_append_right (by omega), show ordinal.val - history.length = offset by omega]
    at lookup
  obtain ⟨reached, store, current, program, nextStore, nextProvider, priorSteps, position, pending, call⟩ :=
    run.committed_call_at lookup
  exact ⟨reached, store, current, program, nextStore, nextProvider, priorSteps,
    UScalar.eq_of_val_eq (position.trans index.symm), pending, call⟩

theorem tail_at (source : owned.sequence.Captured) (index : Usize)
    (within : index.val < source.program.source.tails.val.length) :
    owned.sequence.Captured.tail source index = ok (some
      ⟨source.program.source.tails.val[index.val].operation,
        source.program.source.tails.val[index.val].template,
        source.program.source.tails.val[index.val].consumer,
        alloc.vec.Vec.deref source.captures⟩) := by
  have active : index < alloc.vec.Vec.len source.program.source.tails := by simpa using within
  simp only [owned.sequence.Captured.tail, active, if_true, Desc.vec_index _ _ within,
    owned.continuation.TailView.new, bind_tc_ok]

private theorem binding_fields {W : Type} (view : owned.continuation.TailView)
    (witness : W) (readout : Bool) (result : record.Record W)
    (actual : owned.continuation.TailView.bind view witness readout = ok result) :
    result.witness = witness ∧ result.body = view.template.body ∧
      result.captures = view.captures := by
  unfold owned.continuation.TailView.bind record.Program.bind_captures at actual
  obtain ⟨declaration, _, remaining⟩ := (bind_ok _ _ _).mp actual
  simp only [assignment.Declaration.impl.condition, encoding.CheckedBytes.impl.term,
    bind_tc_ok] at remaining
  obtain ⟨label, _, remaining⟩ := (bind_ok _ _ _).mp remaining
  simp only [assignment.Declaration.impl.lengths, bind_tc_ok] at remaining
  cases label <;> simp only [Bool.false_eq_true, if_false, if_true] at remaining
  all_goals cases Result.ok.inj remaining; exact ⟨rfl, rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem bound_record_at (prepared : Prepared) (journal : Journal)
    (history : List desc.prepared.Receipt) (count : Nat)
    (shape : JournalAt journal history count) (index : Usize)
    (within : index.val < prepared.source.program.source.tails.val.length)
    (receipt : desc.prepared.Receipt) (occurrence : history[index.val]? = some receipt) :
    bound_record prepared journal index =
      match receipt.outcome.tag with
      | .Ok => match receipt.outcome.resource with
        | none => fail Error.panic
        | some state => do
          let result ← owned.continuation.TailView.bind
            ⟨prepared.source.program.source.tails.val[index.val].operation,
              prepared.source.program.source.tails.val[index.val].template,
              prepared.source.program.source.tails.val[index.val].consumer,
              alloc.vec.Vec.deref prepared.source.captures⟩ receipt
            (Readout.odd state.prefix.val.length)
          ok (some result)
      | .Refusal | .Fault => ok none := by
  cases tagged : receipt.outcome.tag <;>
    simp [bound_record, vav.owned.sequence.Captured.tail, tail_at _ _ within,
      bind_tc_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      journal_receipt _ _ _ shape, occurrence, desc.prepared.Receipt.impl.outcome,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      desc.Tag.Insts.CoreCmpPartialEqTag.eq, tagged, core.num.Usize.is_multiple_of,
      UScalar.is_multiple_of, Readout.odd,
      vav.owned.continuation.TailView.bind] <;>
    first | rfl | intro impossible; simp [desc.Tag.read_discriminant] at impossible

/-- One actual journal occurrence, with the complete witness and resource snapshot. -/
structure Contact (prepared : Prepared) (history : List desc.prepared.Receipt)
    (index : Usize) (result : record.Record desc.prepared.Receipt) (state : desc.State) : Prop where
  within : index.val < prepared.source.program.source.tails.val.length
  occurrence : history[index.val]? = some result.witness
  tagged : result.witness.outcome.tag = .Ok
  snapshot : result.witness.outcome.resource = some state
  bound : owned.continuation.TailView.bind
    ⟨prepared.source.program.source.tails.val[index.val].operation,
      prepared.source.program.source.tails.val[index.val].template,
      prepared.source.program.source.tails.val[index.val].consumer,
      alloc.vec.Vec.deref prepared.source.captures⟩ result.witness
    (Readout.odd state.prefix.val.length) = ok result
  body : result.body = prepared.source.program.source.tails.val[index.val].template.body
  captures : result.captures = alloc.vec.Vec.deref prepared.source.captures

set_option backward.isDefEq.respectTransparency false in
/-- Success of the emitted getter is equivalent to an indexed successful receipt binding. -/
theorem bound_record_iff (prepared : Prepared) (journal : Journal)
    (history : List desc.prepared.Receipt) (count : Nat)
    (shape : JournalAt journal history count) (index : Usize)
    (result : record.Record desc.prepared.Receipt) :
    bound_record prepared journal index = ok (some result) ↔
      ∃ state, Contact prepared history index result state := by
  constructor
  · intro actual
    have within : index.val < prepared.source.program.source.tails.val.length := by
      by_contra outside
      have inactive : ¬ index < alloc.vec.Vec.len prepared.source.program.source.tails := outside
      simp [bound_record, vav.owned.sequence.Captured.tail, owned.sequence.Captured.tail,
        inactive, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at actual
    cases occurrence : history[index.val]? with
    | none =>
      simp [bound_record, vav.owned.sequence.Captured.tail, tail_at _ _ within,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch, journal_receipt _ _ _ shape,
        occurrence, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at actual
    | some receipt =>
      rw [bound_record_at _ _ _ _ shape index within receipt occurrence] at actual
      have tagged : receipt.outcome.tag = .Ok := by
        cases tag : receipt.outcome.tag <;> simp_all
      rw [tagged] at actual
      cases snapshot : receipt.outcome.resource with
      | none => simp [snapshot] at actual
      | some state =>
        rw [snapshot] at actual
        have binding := (bind_some _ _).mp actual
        have fields := binding_fields _ _ _ _ binding
        refine ⟨state, within, ?_, ?_, ?_, ?_, fields.2.1, fields.2.2⟩
        · simpa only [fields.1] using occurrence
        · simpa only [fields.1] using tagged
        · simpa only [fields.1] using snapshot
        · simpa only [fields.1] using binding
  · rintro ⟨state, contact⟩
    rw [bound_record_at _ _ _ _ shape index contact.within result.witness contact.occurrence,
      contact.tagged, contact.snapshot]
    simp only [contact.bound, bind_tc_ok]

theorem bound_record_exists (prepared : Prepared) (checked : RecordsChecked prepared.source)
    (journal : Journal) (history : List desc.prepared.Receipt) (count : Nat)
    (shape : JournalAt journal history count) (index : Usize)
    (within : index.val < prepared.source.program.source.tails.val.length)
    (receipt : desc.prepared.Receipt) (occurrence : history[index.val]? = some receipt)
    (tagged : receipt.outcome.tag = .Ok) (state : desc.State)
    (snapshot : receipt.outcome.resource = some state) :
    ∃ result, bound_record prepared journal index = ok (some result) ∧
      Contact prepared history index result state := by
  let tail := prepared.source.program.source.tails.val[index.val]
  obtain ⟨recordChecked, values, agree⟩ := checked tail (List.getElem_mem within)
  obtain ⟨bit, selected⟩ := view_selection tail.operation tail.template tail.consumer
    recordChecked values (alloc.vec.Vec.deref prepared.source.captures) agree receipt
    (Readout.odd state.prefix.val.length)
  unfold owned.continuation.TailView.select at selected
  obtain ⟨result, binding, _⟩ := (bind_ok _ _ _).mp selected
  have fields := binding_fields _ _ _ _ binding
  have contact : Contact prepared history index result state := by
    refine ⟨within, ?_, ?_, ?_, ?_, fields.2.1, fields.2.2⟩
    · simpa only [fields.1] using occurrence
    · simpa only [fields.1] using tagged
    · simpa only [fields.1] using snapshot
    · simpa only [fields.1] using binding
  exact ⟨result, (bound_record_iff _ _ _ _ shape _ _).mpr ⟨state, contact⟩, contact⟩

theorem non_success_none (prepared : Prepared) (journal : Journal)
    (history : List desc.prepared.Receipt) (count : Nat)
    (shape : JournalAt journal history count) (index : Usize)
    (receipt : desc.prepared.Receipt) (occurrence : history[index.val]? = some receipt)
    (stopped : receipt.outcome.tag ≠ .Ok) : bound_record prepared journal index = ok none := by
  by_cases within : index.val < prepared.source.program.source.tails.val.length
  · rw [bound_record_at _ _ _ _ shape _ within _ occurrence]
    cases tagged : receipt.outcome.tag <;> simp_all
  · have inactive : ¬ index < alloc.vec.Vec.len prepared.source.program.source.tails := within
    simp [bound_record, vav.owned.sequence.Captured.tail, owned.sequence.Captured.tail,
      inactive, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]

theorem residual_record_iff (prepared : Prepared) (entry : desc.Handle)
    (history : List desc.prepared.Receipt) (residual : Residual)
    (cut : AtCut prepared entry history residual) (index : Usize)
    (result : record.Record desc.prepared.Receipt) :
    Residual.record_for_tail residual index = ok (some result) ↔
      ∃ state, Contact prepared history index result state := by
  simpa only [Residual.record_for_tail, cut.prepared_eq] using
    bound_record_iff prepared residual.journal history _ cut.journal index result

theorem execution_record_iff (prepared : Prepared) (history : List desc.prepared.Receipt)
    (execution : Execution) (stopped : StoppedAt prepared history execution)
    (index : Usize) (result : record.Record desc.prepared.Receipt) :
    Execution.record_for_tail execution index = ok (some result) ↔
      ∃ state, Contact prepared history index result state := by
  simpa only [Execution.record_for_tail, stopped.1] using
    bound_record_iff prepared execution.journal history _ stopped.2.1 index result

/-- Denial and terminal stop tags stay in the original `EndAt`; only an actual
successful getter supplies this contact. -/
theorem end_record_iff {E : Type} (prepared : Prepared) (entry : desc.Handle)
    (history : List desc.prepared.Receipt) (progress : Progress E)
    (ended : EndAt prepared entry history progress) (index : Usize)
    (result : record.Record desc.prepared.Receipt) :
    (match progress with
      | .Paused _ residual => Residual.record_for_tail residual index
      | .Stopped execution => Execution.record_for_tail execution index) = ok (some result) ↔
      ∃ state, Contact prepared history index result state := by
  cases progress with
  | Paused error residual => exact residual_record_iff _ _ _ _ ended.1 _ _
  | Stopped execution => exact execution_record_iff _ _ _ ended _ _

end Minerva.Verification.VavSequenceFamily.Receipt

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.journal_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.journal_receipt

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.resume_journal_calls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.resume_journal_calls

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.tail_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.tail_at

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.bound_record_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.bound_record_at

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.Contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.Contact

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.bound_record_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.bound_record_iff

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.bound_record_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.bound_record_exists

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.non_success_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.non_success_none

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.residual_record_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.residual_record_iff

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.execution_record_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.execution_record_iff

/-- info: 'Minerva.Verification.VavSequenceFamily.Receipt.end_record_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Receipt.end_record_iff
