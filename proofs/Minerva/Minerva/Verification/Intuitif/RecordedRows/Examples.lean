import Minerva.Verification.Intuitif.RecordedRows.Protocol

/-!
Concrete admitted sources and actual generated transition/phase traces. The
optimistic proposal observes End; complete absence needs actual reachable Ends;
the positive target can be Forced while the original root atom is false.
These examples establish generated functional returns, not native execution.
-/

namespace Minerva.Verification.Intuitif.RecordedRows.Examples

open Aeneas Aeneas.Std Result ControlFlow WP intuitif_capture recorded_rows recorded_rows_runtime

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def lengths : Array Std.Usize 3#usize := Array.make 3#usize [2#usize, 1#usize, 0#usize]
def slots : Array (Option Std.Usize) 6#usize :=
  Array.make 6#usize [none, some 1#usize, some 2#usize, none, none, none]
def values : Array Bool 3#usize := Array.make 3#usize [false, false, true]
def source : Source := ⟨lengths, slots, values⟩

theorem source_valid : Runtime.SourceValid source := by
  intro world inside
  have cases : world = 0 ∨ world = 1 ∨ world = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · change 2 ≤ 2 ∧ ∀ index, index < 2 → Runtime.SlotValid source 0 index
    refine ⟨by omega, ?_⟩
    intro index bound
    have positions : index = 0 ∨ index = 1 := by omega
    rcases positions with rfl | rfl <;>
      simp [Runtime.SlotValid, Runtime.slot, Runtime.value, source, slots, values, Array.make]
  · change 1 ≤ 2 ∧ ∀ index, index < 1 → Runtime.SlotValid source 1 index
    refine ⟨by omega, ?_⟩
    intro index bound
    have zero : index = 0 := by omega
    subst index
    simp [Runtime.SlotValid, Runtime.slot, Runtime.value, source, slots, values, Array.make]
  · change 0 ≤ 2 ∧ ∀ index, index < 0 → Runtime.SlotValid source 2 index
    simp

theorem source_admitted : rows_source lengths slots values = ok (.Ok source) := by
  obtain ⟨answer, run, checked⟩ := Runtime.source_new lengths slots values
  cases answer with
  | Err error => exact False.elim (checked source_valid)
  | Ok admitted =>
    have same : admitted = source := checked.1
    simpa only [same] using run

theorem origin : Runtime.History (Runtime.initial source) 0 [] :=
  .start lengths slots values source (Runtime.initial source) source_admitted (Runtime.owner_new source)

def output : Slice Observation := ⟨[.End, .Step 99#usize], by scalar_tac⟩

theorem disabled_read :
    ∃ owner receipt updated,
      rows_owner_inspect (Runtime.initial source) ⟨0#usize, 0#usize⟩ output 1#usize =
        ok (.Observed owner receipt, updated) ∧ receipt.observation = .Disabled ∧
      Runtime.History owner 1 [receipt] ∧ Runtime.exhausted owner.«record» 0 = false ∧
      updated.val = [.Disabled, .Step 99#usize] := by
  have valid := Runtime.history_valid _ _ _ origin
  have eligible : Runtime.Eligible (Runtime.initial source) ⟨0#usize, 0#usize⟩ := by
    simp [Runtime.Eligible, Runtime.initial, Runtime.exhausted, Array.repeat]
  obtain ⟨next, increment, run⟩ := Runtime.inspect_slot (Runtime.initial source) valid
    ⟨0#usize, 0#usize⟩ output 1#usize eligible (by decide) (by decide) (by decide)
  refine ⟨_, _, _, run, rfl, Runtime.History.observed origin run, ?_, ?_⟩
  · simp [Runtime.exhausted, Runtime.advance, Runtime.initial, Array.repeat]
  · rfl

private def afterDisabled : Owner :=
  ⟨source, ⟨Array.make 3#usize [1#usize, 0#usize, 0#usize], Array.repeat 3#usize false⟩⟩

private def afterFirstStep : Owner :=
  ⟨source, ⟨Array.make 3#usize [2#usize, 0#usize, 0#usize], Array.repeat 3#usize false⟩⟩

private def afterRootEnd : Owner :=
  ⟨source, ⟨Array.make 3#usize [2#usize, 0#usize, 0#usize], Array.make 3#usize [true, false, false]⟩⟩

private def afterTarget : Owner :=
  ⟨source, ⟨Array.make 3#usize [2#usize, 1#usize, 0#usize], Array.make 3#usize [true, false, false]⟩⟩

private def disabledReceipt : Receipt :=
  ⟨source, ⟨0#usize, 0#usize⟩, .Disabled, (Runtime.initial source).«record», afterDisabled.«record»⟩

private def firstReceipt : Receipt :=
  ⟨source, ⟨0#usize, 1#usize⟩, .Step 1#usize, afterDisabled.«record», afterFirstStep.«record»⟩

private def rootEndReceipt : Receipt :=
  ⟨source, ⟨0#usize, 2#usize⟩, .End, afterFirstStep.«record», afterRootEnd.«record»⟩

private def targetReceipt : Receipt :=
  ⟨source, ⟨1#usize, 0#usize⟩, .Step 2#usize, afterRootEnd.«record», afterTarget.«record»⟩

private def disabledOutput : Slice Observation := ⟨[.Disabled, .Step 99#usize], by scalar_tac⟩
private def firstOutput : Slice Observation := ⟨[.Step 1#usize, .Step 99#usize], by scalar_tac⟩
private def targetOutput : Slice Observation := ⟨[.Step 2#usize, .Step 99#usize], by scalar_tac⟩

theorem disabled_exact :
    rows_owner_inspect (Runtime.initial source) ⟨0#usize, 0#usize⟩ output 1#usize =
      ok (.Observed afterDisabled disabledReceipt, disabledOutput) := by
  have eligible : Runtime.Eligible (Runtime.initial source) ⟨0#usize, 0#usize⟩ := by
    simp [Runtime.Eligible, Runtime.initial, Runtime.exhausted, Array.repeat]
  obtain ⟨next, increment, run⟩ := Runtime.inspect_slot (Runtime.initial source) (Runtime.history_valid _ _ _ origin)
    ⟨0#usize, 0#usize⟩ output 1#usize eligible (by decide) (by decide) (by decide)
  have same : next = 1#usize := UScalar.eq_of_val_eq (by simpa using increment)
  subst next
  simpa [afterDisabled, disabledReceipt, disabledOutput, Runtime.initial, Runtime.advance,
    Runtime.slot, Runtime.slotObservation, source, slots, output, Array.repeat, Array.make,
    Aeneas.Std.Array.set, Slice.setAtNat] using run

theorem disabled_history : Runtime.History afterDisabled 1 [disabledReceipt] :=
  .observed origin disabled_exact

theorem first_step_exact :
    rows_owner_inspect afterDisabled ⟨0#usize, 1#usize⟩ disabledOutput 1#usize =
      ok (.Observed afterFirstStep firstReceipt, firstOutput) := by
  have eligible : Runtime.Eligible afterDisabled ⟨0#usize, 1#usize⟩ := by
    simp [Runtime.Eligible, afterDisabled, Runtime.exhausted, Array.repeat, Array.make]
  obtain ⟨next, increment, run⟩ := Runtime.inspect_slot afterDisabled (Runtime.history_valid _ _ _ disabled_history)
    ⟨0#usize, 1#usize⟩ disabledOutput 1#usize eligible (by decide) (by decide) (by decide)
  have same : next = 2#usize := UScalar.eq_of_val_eq (by simpa using increment)
  subst next
  simpa [afterFirstStep, afterDisabled, firstReceipt, firstOutput, disabledOutput, Runtime.advance,
    Runtime.slot, Runtime.slotObservation, source, slots, Array.repeat, Array.make,
    Aeneas.Std.Array.set, Slice.setAtNat] using run

theorem first_step_history : Runtime.History afterFirstStep 2 [firstReceipt, disabledReceipt] :=
  .observed disabled_history first_step_exact

theorem root_end_exact :
    rows_owner_inspect afterFirstStep ⟨0#usize, 2#usize⟩ firstOutput 1#usize =
      ok (.Observed afterRootEnd rootEndReceipt, output) := by
  have eligible : Runtime.Eligible afterFirstStep ⟨0#usize, 2#usize⟩ := by
    simp [Runtime.Eligible, afterFirstStep, Runtime.exhausted, Array.repeat, Array.make]
  simpa [afterRootEnd, afterFirstStep, rootEndReceipt, Runtime.sealRecord, firstOutput, output,
    Array.repeat, Array.make, Aeneas.Std.Array.set, Slice.setAtNat] using
    Runtime.inspect_end afterFirstStep ⟨0#usize, 2#usize⟩ firstOutput 1#usize eligible
      (by decide) (by decide) (by decide)

theorem root_end_history : Runtime.History afterRootEnd 3 [rootEndReceipt, firstReceipt, disabledReceipt] :=
  .observed first_step_history root_end_exact

theorem target_step_exact :
    rows_owner_inspect afterRootEnd ⟨1#usize, 0#usize⟩ output 1#usize =
      ok (.Observed afterTarget targetReceipt, targetOutput) := by
  have eligible : Runtime.Eligible afterRootEnd ⟨1#usize, 0#usize⟩ := by
    simp [Runtime.Eligible, afterRootEnd, Runtime.exhausted, Array.make]
  obtain ⟨next, increment, run⟩ := Runtime.inspect_slot afterRootEnd (Runtime.history_valid _ _ _ root_end_history)
    ⟨1#usize, 0#usize⟩ output 1#usize eligible (by decide) (by decide) (by decide)
  have same : next = 1#usize := UScalar.eq_of_val_eq (by simpa using increment)
  subst next
  simpa [afterTarget, afterRootEnd, targetReceipt, targetOutput, output, Runtime.advance,
    Runtime.slot, Runtime.slotObservation, source, slots, Array.make,
    Aeneas.Std.Array.set, Slice.setAtNat] using run

theorem target_history : Runtime.History afterTarget 4 [targetReceipt, rootEndReceipt, firstReceipt, disabledReceipt] :=
  .observed root_end_history target_step_exact

theorem positive_recorded_prefix :
    Runtime.cursor afterTarget.«record» 0 = 2 ∧ Runtime.cursor afterTarget.«record» 1 = 1 ∧
      Runtime.slot afterTarget.source 0 1 = some 1#usize ∧
      Runtime.slot afterTarget.source 1 0 = some 2#usize ∧
      Runtime.value afterTarget.source 0 = false ∧ Runtime.value afterTarget.source 2 = true := by
  decide

def reachedOwner : Owner := afterTarget

theorem reached_history :
    Runtime.History reachedOwner 4 [targetReceipt, rootEndReceipt, firstReceipt, disabledReceipt] := target_history

private def emptyLengths : Array Std.Usize 3#usize := Array.repeat 3#usize 0#usize
private def emptySlots : Array (Option Std.Usize) 6#usize := Array.repeat 6#usize none
private def emptySource : Source := ⟨emptyLengths, emptySlots, values⟩
private def emptyEnded : Owner :=
  ⟨emptySource, ⟨Array.repeat 3#usize 0#usize, Array.make 3#usize [true, false, false]⟩⟩
private def emptyReceipt : Receipt :=
  ⟨emptySource, ⟨0#usize, 0#usize⟩, .End, (Runtime.initial emptySource).«record», emptyEnded.«record»⟩

theorem empty_source_valid : Runtime.SourceValid emptySource := by
  intro world inside
  have cases : world = 0 ∨ world = 1 ∨ world = 2 := by omega
  rcases cases with rfl | rfl | rfl <;>
    simp [Runtime.RowValid, Runtime.length, emptySource, emptyLengths, Array.repeat]

theorem empty_source_admitted : rows_source emptyLengths emptySlots values = ok (.Ok emptySource) := by
  obtain ⟨answer, run, checked⟩ := Runtime.source_new emptyLengths emptySlots values
  cases answer with
  | Err error => exact False.elim (checked empty_source_valid)
  | Ok admitted => simpa only [checked.1, emptySource] using run

theorem empty_origin : Runtime.History (Runtime.initial emptySource) 0 [] :=
  .start emptyLengths emptySlots values emptySource (Runtime.initial emptySource)
    empty_source_admitted (Runtime.owner_new emptySource)

theorem empty_root_end :
    rows_owner_inspect (Runtime.initial emptySource) ⟨0#usize, 0#usize⟩ output 1#usize =
      ok (.Observed emptyEnded emptyReceipt, output) := by
  have eligible : Runtime.Eligible (Runtime.initial emptySource) ⟨0#usize, 0#usize⟩ := by
    simp [Runtime.Eligible, Runtime.initial, Runtime.exhausted, Array.repeat]
  simpa [emptyEnded, emptyReceipt, Runtime.initial, Runtime.sealRecord, output,
    Array.repeat, Array.make, Aeneas.Std.Array.set, Slice.setAtNat] using
    Runtime.inspect_end (Runtime.initial emptySource) ⟨0#usize, 0#usize⟩ output 1#usize eligible
      (by decide) (by decide) (by decide)

theorem empty_end_history : Runtime.History emptyEnded 1 [emptyReceipt] :=
  .observed empty_origin empty_root_end

theorem work_refusal_cannot_seal :
    rows_owner_inspect (Runtime.initial emptySource) ⟨0#usize, 0#usize⟩ output 0#usize =
      ok (.Failed (Runtime.initial emptySource) (.Refused .Work), output) ∧
      Runtime.exhausted (Runtime.initial emptySource).«record» 0 = false ∧
      Runtime.History (Runtime.initial emptySource) 0 [] := by
  have eligible : Runtime.Eligible (Runtime.initial emptySource) ⟨0#usize, 0#usize⟩ := by
    simp [Runtime.Eligible, Runtime.initial, Runtime.exhausted, Array.repeat]
  have run := Runtime.refuse_work (Runtime.initial emptySource) ⟨0#usize, 0#usize⟩ output eligible
  exact ⟨run, by decide, .failed empty_origin run⟩

theorem only_reachable_end_needed :
    Runtime.exhausted emptyEnded.«record» 0 = true ∧
      Runtime.exhausted emptyEnded.«record» 1 = false ∧
      Runtime.exhausted emptyEnded.«record» 2 = false ∧
      Runtime.value emptyEnded.source 2 = true := by
  decide

private theorem increment0 : (0#usize + 1#usize) = ok 1#usize := by
  obtain ⟨next, run, value⟩ := spec_imp_exists
    (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have same : next = 1#usize := UScalar.eq_of_val_eq (by simpa using value)
  simpa only [same] using run

private theorem increment1 : (1#usize + 1#usize) = ok 2#usize := by
  obtain ⟨next, run, value⟩ := spec_imp_exists
    (Usize.add_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
  have same : next = 2#usize := UScalar.eq_of_val_eq (by simpa using value)
  simpa only [same] using run

private theorem increment2 : (2#usize + 1#usize) = ok 3#usize := by
  obtain ⟨next, run, value⟩ := spec_imp_exists
    (Usize.add_spec (x := 2#usize) (y := 1#usize) (by scalar_tac))
  have same : next = 3#usize := UScalar.eq_of_val_eq (by simpa using value)
  simpa only [same] using run

attribute [local simp] increment0 increment1 increment2

private def rootOnly : Array Bool 3#usize := Array.make 3#usize [true, false, false]
private def blocked : Plan := ⟨Array.repeat 3#usize false, Array.repeat 3#usize true⟩
private def emptySnapshot : Snapshot :=
  ⟨emptySource, emptyEnded.«record», blocked,
    Array.make 3#usize [⟨0#usize, true⟩, ⟨0#usize, false⟩, ⟨0#usize, false⟩],
    emptySlots, 0#usize, values, Array.make 1#usize [.Atom 0#usize], rootOnly,
    Array.repeat 3#usize ⟨0#usize, 0#usize⟩, Array.repeat 3#usize ⟨0#usize, 0#usize⟩,
    Array.repeat 3#usize false, 0#usize⟩

private theorem empty_relax_row (reachable : Array Bool 3#usize) (world : Std.Usize)
    (inside : world.val < 3) : recorded_rows.relax_row emptyEnded reachable world = ok reachable := by
  obtain ⟨entry, indexed, content⟩ := spec_imp_exists
    (Array.index_usize_spec reachable world (by simpa using inside))
  simp only [recorded_rows.relax_row, Owner.impl.source, Owner.impl.record, Source.impl.slots,
    Record.impl.cursors, bind_tc_ok, indexed]
  cases entry with
  | false => rfl
  | true =>
    rw [recorded_rows.relax_row_loop, loop]
    have worlds : world = 0#usize ∨ world = 1#usize ∨ world = 2#usize := by scalar_tac
    rcases worlds with rfl | rfl | rfl <;>
      simp [recorded_rows.relax_row_loop.body, emptyEnded, Aeneas.Std.Array.index_usize,
        Array.repeat]

private theorem empty_relax : recorded_rows.relax emptyEnded rootOnly = ok rootOnly := by
  have total : ∃ result, recorded_rows.relax_loop emptyEnded rootOnly 0#usize = ok result ∧ result = rootOnly := by
    unfold recorded_rows.relax_loop
    apply spec_imp_exists
    apply loop.spec_decr_nat (inv := fun state : Array Bool 3#usize × Std.Usize =>
      state.1 = rootOnly ∧ state.2.val ≤ 3) (measure := fun state => 3 - state.2.val)
    · rintro ⟨reachable, world⟩ ⟨same, upper⟩
      dsimp only at same upper ⊢
      simp only [same]
      rw [recorded_rows.relax_loop.body]
      by_cases inside : world.val < 3
      · have test : world < WORLDS := by simpa [WORLDS] using inside
        rw [if_pos test, empty_relax_row rootOnly world inside]
        obtain ⟨next, run, value⟩ := spec_imp_exists
          (Usize.add_spec (x := world) (y := 1#usize) (by scalar_tac))
        simp only [bind_tc_ok, run, spec_ok]
        exact ⟨⟨by trivial, by scalar_tac⟩, by scalar_tac⟩
      · have test : ¬world < WORLDS := by simpa [WORLDS] using inside
        simp [test, spec_ok]
    · exact ⟨rfl, by decide⟩
  obtain ⟨result, run, same⟩ := total
  simpa only [recorded_rows.relax, same] using run

private theorem empty_reach : recorded_rows.recorded_reachable emptyEnded = ok rootOnly := by
  have updated : Array.update (Array.repeat 3#usize false) 0#usize true = ok rootOnly := by
    simp [Aeneas.Std.Array.update, Array.repeat, rootOnly, Array.make]
  rw [recorded_rows.recorded_reachable, updated]
  simp only [bind_tc_ok]
  have total : ∃ result, recorded_rows.recorded_reachable_loop emptyEnded rootOnly 0#usize = ok result ∧
      result = rootOnly := by
    unfold recorded_rows.recorded_reachable_loop
    apply spec_imp_exists
    apply loop.spec_decr_nat (inv := fun state : Array Bool 3#usize × Std.Usize =>
      state.1 = rootOnly ∧ state.2.val ≤ 3) (measure := fun state => 3 - state.2.val)
    · rintro ⟨reachable, pass⟩ ⟨same, upper⟩
      dsimp only at same upper ⊢
      simp only [same]
      rw [recorded_rows.recorded_reachable_loop.body]
      by_cases inside : pass.val < 3
      · have test : pass < WORLDS := by simpa [WORLDS] using inside
        rw [if_pos test, empty_relax]
        obtain ⟨next, run, value⟩ := spec_imp_exists
          (Usize.add_spec (x := pass) (y := 1#usize) (by scalar_tac))
        simp only [bind_tc_ok, run, spec_ok]
        exact ⟨⟨by trivial, by scalar_tac⟩, by scalar_tac⟩
      · have test : ¬pass < WORLDS := by simpa [WORLDS] using inside
        simp [test, spec_ok]
    · exact ⟨rfl, by decide⟩
  obtain ⟨result, run, same⟩ := total
  simpa only [same] using run

private def emptyInitialSnapshot : Snapshot :=
  { emptySnapshot with prefixes := Array.repeat 3#usize ⟨0#usize, false⟩ }

private theorem empty_append (world : Std.Usize) (inside : world.val < 3) :
    Snapshot.append_row emptySnapshot world = ok emptySnapshot := by
  unfold Snapshot.append_row
  simp only [Record.impl.cursors, Record.impl.exhausted, Source.impl.slots, bind_tc_ok]
  rw [Snapshot.append_row_loop, loop]
  have worlds : world = 0#usize ∨ world = 1#usize ∨ world = 2#usize := by scalar_tac
  rcases worlds with rfl | rfl | rfl <;>
    simp [Snapshot.append_row_loop.body, emptySnapshot, emptyEnded, emptySource, blocked,
      Array.repeat, Array.make, Aeneas.Std.Array.index_usize, Aeneas.Std.Array.index_mut_usize,
      Aeneas.Std.Array.set]

private theorem empty_append_zero : Snapshot.append_row emptyInitialSnapshot 0#usize = ok emptySnapshot := by
  unfold Snapshot.append_row
  simp only [Record.impl.cursors, Record.impl.exhausted, Source.impl.slots, bind_tc_ok]
  rw [Snapshot.append_row_loop, loop]
  simp [Snapshot.append_row_loop.body, emptyInitialSnapshot, emptySnapshot, emptyEnded, emptySource, blocked,
    Array.repeat, Array.make, Aeneas.Std.Array.index_usize, Aeneas.Std.Array.index_mut_usize,
    Aeneas.Std.Array.set]

private theorem empty_snapshot_rest : Snapshot.new_loop emptySnapshot 1#usize = ok emptySnapshot := by
  have total : ∃ result, Snapshot.new_loop emptySnapshot 1#usize = ok result ∧ result = emptySnapshot := by
    unfold Snapshot.new_loop
    apply spec_imp_exists
    apply loop.spec_decr_nat (inv := fun state : Snapshot × Std.Usize =>
      state.1 = emptySnapshot ∧ state.2.val ≤ 3) (measure := fun state => 3 - state.2.val)
    · rintro ⟨snapshot, world⟩ ⟨same, upper⟩
      dsimp only at same upper ⊢
      simp only [same]
      rw [Snapshot.new_loop.body]
      by_cases inside : world.val < 3
      · have test : world < WORLDS := by simpa [WORLDS] using inside
        rw [if_pos test, empty_append world inside]
        obtain ⟨next, run, value⟩ := spec_imp_exists
          (Usize.add_spec (x := world) (y := 1#usize) (by scalar_tac))
        simp only [bind_tc_ok, run, spec_ok]
        exact ⟨⟨by trivial, by scalar_tac⟩, by scalar_tac⟩
      · have test : ¬world < WORLDS := by simpa [WORLDS] using inside
        simp [test, spec_ok]
    · exact ⟨rfl, by decide⟩
  obtain ⟨result, run, same⟩ := total
  simpa only [same] using run

theorem empty_snapshot_actual : rows_snapshot ⟨emptyEnded⟩ blocked = ok emptySnapshot := by
  simp only [rows_snapshot, Continuation.snapshot, Snapshot.new, Owner.impl.source, Owner.impl.record,
    Source.impl.values, bind_tc_ok, empty_reach]
  change Snapshot.new_loop emptyInitialSnapshot 0#usize = ok emptySnapshot
  unfold Snapshot.new_loop
  rw [loop]
  simp only [Snapshot.new_loop.body, show (0#usize < WORLDS) from by simp [WORLDS], ite_true,
    empty_append_zero, increment0, bind_tc_ok]
  exact empty_snapshot_rest

private def limits : intuit.error.Limits := ⟨3#usize, 1#usize, 1#usize, 9#usize, 128#usize⟩
private def round : RoundLimits :=
  ⟨limits, limits, limits, ⟨3#usize, 3#usize⟩, { limits with work := 8#usize }, 27#usize⟩
private def closure : Slice Bool := ⟨[false, false, false, false, false, false, false, false, false, true], by scalar_tac⟩
private def scratch : Slice Bool := ⟨[true, true, true, true], by scalar_tac⟩
private def atom : intuit.formula.Formula := ⟨1#usize, ⟨[.Atom 0#usize], by scalar_tac⟩⟩
private def emptyRows : intuit.rows.Rows := Presentation.rowsData emptySnapshot
private def identityAccess : Slice Bool := ⟨[true, false, false, false, true, false, false, false, true], by scalar_tac⟩
private def emptyReachability : intuit.reachability.Reachability := ⟨emptyRows, ⟨3#usize, identityAccess⟩⟩
private def emptyPoint : intuit.presentation.Presentation := ⟨emptyReachability, 1#usize, Array.to_slice values⟩
private def emptySubject : intuit.frontier.FrontierQuery :=
  ⟨emptyPoint, ⟨Intuit.Presentation.rawModel emptyPoint, atom, 0#usize, 3#usize⟩⟩

private theorem empty_snapshot_valid : Presentation.SnapshotValid emptyEnded emptySnapshot :=
  (Presentation.snapshot_history _ _ _ empty_end_history blocked emptySnapshot empty_snapshot_actual).1

private theorem atom_valid : Intuit.Formula.Valid atom.atoms.val atom.nodes := by
  intro index
  fin_cases index
  simp [atom, Intuit.Formula.NodeValid]

private theorem atom_run : intuit.formula.Formula.new 1#usize (Array.to_slice emptySnapshot.nodes) limits = ok (.Ok atom) := by
  apply (Intuit.Formula.new_eq_ok_iff _ _ _ _).mpr
  exact ⟨rfl, by decide, by decide, by decide, atom_valid, by decide⟩

private theorem empty_rows_valid : Intuit.Rows.Valid emptyRows :=
  Presentation.rows_valid emptyEnded emptySnapshot empty_snapshot_valid

private theorem empty_rows_run : intuit.rows.Rows.new (Array.to_slice emptySnapshot.prefixes)
    emptyRows.entries limits = ok (.Ok emptyRows) := by
  apply (Intuit.Rows.new_eq_ok_iff _ _ _ _).mpr
  exact ⟨rfl, by decide, by decide, empty_rows_valid, by decide⟩

private theorem empty_built : Intuit.Reachability.Construction.Built emptyRows empty_rows_valid
    identityAccess emptyReachability := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro source target
  fin_cases source <;> fin_cases target <;> decide

private theorem empty_model_valid : Intuit.Model.Valid (Intuit.Presentation.rawModel emptyPoint) := by
  refine ⟨empty_built.frame_valid, rfl, ?_⟩
  intro source hs target ht atomIndex ha
  have a : atomIndex = 0 := by change atomIndex < 1 at ha; omega
  have s : source = 0 ∨ source = 1 ∨ source = 2 := by change source < 3 at hs; omega
  have t : target = 0 ∨ target = 1 ∨ target = 2 := by change target < 3 at ht; omega
  subst atomIndex
  rcases s with rfl | rfl | rfl <;> rcases t with rfl | rfl | rfl <;>
    simp [Intuit.Model.PersistentAt, emptyPoint,
      emptyReachability, identityAccess, Intuit.Frame.access, Intuit.Model.value, values, Array.to_slice, Array.make]

private theorem empty_point_valid : Intuit.Presentation.Valid emptyPoint :=
  ⟨empty_rows_valid, empty_built, empty_model_valid⟩

private theorem empty_reachability_run :
    ∃ after, intuit.reachability.Rows.reachability emptyRows closure limits = ok (.Ok emptyReachability, after) ∧
      Intuit.Preserves closure after 0 9 ∧ after.val.take 9 = identityAccess.val := by
  have ready : Intuit.Reachability.Construction.Ready emptyRows closure limits :=
    ⟨⟨by decide, by decide, by decide, by decide⟩, by decide⟩
  obtain ⟨⟨answer, after⟩, actual, checked⟩ :=
    Intuit.Reachability.Construction.construct emptyRows empty_rows_valid closure limits
  cases answer with
  | Err error => exact False.elim (checked.2.2.1 ready)
  | Ok returned =>
    have returnedBuilt := checked.2.2.2
    have access : returned.frame.access = identityAccess := by
      apply Subtype.ext
      apply List.ext_getElem
      · exact returnedBuilt.shape
      · intro index hi hj
        have bound : index < 9 := by rw [returnedBuilt.shape] at hi; exact hi
        let s : Fin emptyRows.prefixes.val.length := ⟨index / 3, by change index / 3 < 3; omega⟩
        let t : Fin emptyRows.prefixes.val.length := ⟨index % 3, by change index % 3 < 3; omega⟩
        have content := (returnedBuilt.content s t).trans (empty_built.content s t).symm
        have address : index / 3 * 3 + index % 3 = index := by omega
        change returned.frame.access.val.getD (index / 3 * 3 + index % 3) false =
          identityAccess.val.getD (index / 3 * 3 + index % 3) false at content
        rw [address] at content
        simpa only [List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
          Option.getD_some] using content
    have same : returned = emptyReachability := by
      cases returned with
      | mk rows frame =>
        cases frame with
        | mk worlds entries =>
          have rowsSame := returnedBuilt.rows
          have worldsSame := returnedBuilt.worlds
          simp only at rowsSame worldsSame access
          subst rows
          subst worlds
          cases access
          rfl
    subst returned
    exact ⟨after, actual, checked.1, returnedBuilt.storage.symm⟩

private theorem empty_point_run : intuit.presentation.Reachability.with_valuation emptyReachability
    1#usize (Array.to_slice emptySnapshot.values) limits = ok (.Ok emptyPoint) := by
  have ready : Intuit.Model.Ready emptyReachability.frame 1#usize (Array.to_slice values) limits :=
    ⟨by decide, by decide, by decide, by decide, empty_model_valid, by decide⟩
  obtain ⟨answer, actual, checked⟩ := Intuit.Presentation.construct emptyReachability empty_rows_valid
    empty_built 1#usize (Array.to_slice values) limits
  cases answer with
  | Err error => exact False.elim (checked ready)
  | Ok returned => simpa only [checked.1, emptyPoint, emptySnapshot] using actual

private theorem empty_subject_run : intuit.frontier.Presentation.frontier_query emptyPoint atom 0#usize = ok (.Ok emptySubject) := by
  have query : intuit.query.Model.query (Intuit.Presentation.rawModel emptyPoint) atom 0#usize =
      ok (.Ok emptySubject.query) := by
    apply (Intuit.Query.new_eq_ok_iff _ _ _ _).mpr
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, by decide, by change 3 ≤ core.num.Usize.MAX.val; scalar_tac⟩
  rw [intuit.frontier.Presentation.frontier_query, intuit.presentation.Presentation.model]
  simp only [intuit.reachability.Reachability.impl.frame, bind_tc_ok, query]
  rfl

private theorem empty_subject_valid : Intuit.Frontier.Query.Valid emptySubject :=
  (Intuit.Frontier.Query.valid_of_construction emptyPoint empty_point_valid atom atom_valid
    (by decide) 0#usize emptySubject empty_subject_run).2.2

private theorem empty_positive_target : recorded_rows.positive_target emptySnapshot identityAccess = ok (.Ok none) := by
  obtain ⟨answer, run, checked⟩ := Protocol.positive_target_run emptySnapshot identityAccess (by decide)
  have agreement : Protocol.agreesThrough emptySnapshot identityAccess 3 := by
    intro index inside
    have cases : index = 0 ∨ index = 1 ∨ index = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> rfl
  have noPositive : ∀ index, index < 3 → ¬Protocol.positive emptySnapshot identityAccess index := by
    intro index inside
    have cases : index = 0 ∨ index = 1 ∨ index = 2 := by omega
    rcases cases with rfl | rfl | rfl <;>
      simp [Protocol.positive, Protocol.coordinate, emptySnapshot, identityAccess, values, Array.make]
  cases answer with
  | Err error => exact False.elim (checked.2.choose_spec.2 (agreement _ checked.2.choose_spec.1))
  | Ok selected =>
    cases selected with
    | none => exact run
    | some target => exact False.elim (noPositive target.val checked.2.1 checked.2.2.1)

private theorem empty_evaluation :
    ∃ judgement after, intuit.evaluate.Query.evaluate emptySubject.query scratch limits = ok (.Ok judgement, after) ∧
      judgement.query = emptySubject.query ∧ judgement.truth = .NegationForced ∧
      Intuit.Preserves scratch after 0 3 := by
  have space : Intuit.Evaluation.Capacity emptySubject.query scratch limits :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have enough : Intuit.Evaluation.work emptySubject.query empty_model_valid empty_subject_valid.query ≤ limits.work.val := by
    decide
  obtain ⟨⟨answer, after⟩, actual, frame, checked⟩ := Intuit.Evaluation.run emptySubject.query
    empty_model_valid empty_subject_valid.query scratch limits space
  cases answer with
  | Err error => exact False.elim (Nat.not_lt_of_ge enough checked.2)
  | Ok judgement =>
    have negative := (Intuit.Model.semantic _ empty_model_valid).evaluate_iff_forces
      (Intuit.Evaluation.rootFormula empty_subject_valid.query.subject).neg
      ⟨0, by decide⟩
    have positive := (Intuit.Model.semantic _ empty_model_valid).evaluate_iff_forces
      (Intuit.Evaluation.rootFormula empty_subject_valid.query.subject)
      ⟨0, by decide⟩
    have negativeValue : (Intuit.Model.semantic _ empty_model_valid).evaluate
        (Intuit.Evaluation.rootFormula empty_subject_valid.query.subject).neg ⟨0, by decide⟩ = true := by decide
    have positiveValue : (Intuit.Model.semantic _ empty_model_valid).evaluate
        (Intuit.Evaluation.rootFormula empty_subject_valid.query.subject) ⟨0, by decide⟩ = false := by decide
    have meaning := checked.2.2.2
    have truth : judgement.truth = .NegationForced := by
      cases classification : judgement.truth with
      | Forced =>
        simp only [classification, Intuit.ForcesTruth] at meaning
        exact False.elim (Bool.false_ne_true (positiveValue.symm.trans (positive.mpr meaning)))
      | Neither =>
        simp only [classification, Intuit.ForcesTruth] at meaning
        exact False.elim (meaning.2 (negative.mp negativeValue))
      | NegationForced => rfl
    exact ⟨judgement, after, actual, checked.1, truth, frame⟩

private def emptyCone : intuit.reachability.ClosedCone := ⟨emptyReachability, 0#usize⟩

private theorem empty_cone_run : intuit.reachability.Reachability.closed_cone emptyReachability
    0#usize limits = ok (.Ok (some emptyCone)) := by
  apply (Intuit.Reachability.closed_cone_some_iff emptyReachability ⟨rfl, rfl⟩ 0#usize limits emptyCone).mpr
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, rfl, rfl, ?_⟩
  intro target inside
  have cases : target = 0 ∨ target = 1 ∨ target = 2 := by change target < 3 at inside; omega
  rcases cases with rfl | rfl | rfl <;>
    simp [Intuit.Reachability.ClosedAt, Intuit.Frame.access, emptyReachability, identityAccess,
      emptyRows, Presentation.rowsData, emptySnapshot, Intuit.Rows.header, Array.to_slice, Array.make]

private theorem record_self (record : Record) : Record.agrees record record = ok true := by
  have total : ∃ result, Record.agrees_loop record record 0#usize = ok result ∧ result = true := by
    unfold Record.agrees_loop
    apply spec_imp_exists
    apply loop.spec_decr_nat (inv := fun index : Std.Usize => index.val ≤ 3)
      (measure := fun index => 3 - index.val)
    · intro index upper
      rw [Record.agrees_loop.body]
      by_cases inside : index.val < 3
      · have test : index < WORLDS := by simpa [WORLDS] using inside
        obtain ⟨cursor, indexed, _⟩ := spec_imp_exists (Array.index_usize_spec record.cursors index (by simpa using inside))
        obtain ⟨ended, indexedEnd, _⟩ := spec_imp_exists (Array.index_usize_spec record.exhausted index (by simpa using inside))
        simp only [test, ite_true, indexed, indexedEnd, bind_tc_ok, bne_self_eq_false, Bool.false_eq_true, ite_false]
        obtain ⟨next, added, value⟩ := spec_imp_exists (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        simp only [added, bind_tc_ok, spec_ok]
        constructor <;> scalar_tac
      · have test : ¬index < WORLDS := by simpa [WORLDS] using inside
        simp [test, spec_ok]
    · simp
  obtain ⟨result, run, same⟩ := total
  simpa only [Record.agrees, same] using run

private theorem headers_self (snapshot : Snapshot) : Snapshot.headers_match snapshot snapshot = ok true := by
  have total : ∃ result, Snapshot.headers_match_loop snapshot snapshot 0#usize = ok result ∧ result = true := by
    unfold Snapshot.headers_match_loop
    apply spec_imp_exists
    apply loop.spec_decr_nat (inv := fun index : Std.Usize => index.val ≤ 3)
      (measure := fun index => 3 - index.val)
    · intro index upper
      rw [Snapshot.headers_match_loop.body]
      by_cases inside : index.val < 3
      · have test : index < WORLDS := by simpa [WORLDS] using inside
        obtain ⟨header, prefixRun, _⟩ := spec_imp_exists (Array.index_usize_spec snapshot.prefixes index (by simpa using inside))
        obtain ⟨value, valueRun, _⟩ := spec_imp_exists (Array.index_usize_spec snapshot.values index (by simpa using inside))
        obtain ⟨reach, reachRun, _⟩ := spec_imp_exists (Array.index_usize_spec snapshot.reachable index (by simpa using inside))
        obtain ⟨probe, probeRun, _⟩ := spec_imp_exists (Array.index_usize_spec snapshot.probes index (by simpa using inside))
        obtain ⟨action, actionRun, _⟩ := spec_imp_exists (Array.index_usize_spec snapshot.actions index (by simpa using inside))
        obtain ⟨profile, profileRun, _⟩ := spec_imp_exists (Array.index_usize_spec snapshot.profiles index (by simpa using inside))
        simp only [test, ite_true, prefixRun, valueRun, reachRun, probeRun, actionRun, profileRun,
          bind_tc_ok, bne_self_eq_false, Bool.false_eq_true, ite_false]
        obtain ⟨next, added, value⟩ := spec_imp_exists (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        simp only [added, bind_tc_ok, spec_ok]
        constructor <;> scalar_tac
      · have test : ¬index < WORLDS := by simpa [WORLDS] using inside
        simp [test, spec_ok]
    · simp
  obtain ⟨result, run, same⟩ := total
  simpa only [Snapshot.headers_match, same] using run

private theorem slots_constant : SLOTS = ok 6#usize := by
  simp only [SLOTS, WORLDS, SLOTS_PER_ROW]
  obtain ⟨product, multiply, value⟩ := spec_imp_exists (Usize.mul_spec (x := 3#usize) (y := 2#usize) (by scalar_tac))
  have same : product = 6#usize := UScalar.eq_of_val_eq (by simpa using value)
  simpa only [same] using multiply

private theorem entries_self (snapshot : Snapshot) : Snapshot.entries_match snapshot snapshot = ok true := by
  have total : ∃ result, Snapshot.entries_match_loop snapshot snapshot 0#usize = ok result ∧ result = true := by
    unfold Snapshot.entries_match_loop
    apply spec_imp_exists
    apply loop.spec_decr_nat (inv := fun index : Std.Usize => index.val ≤ 6)
      (measure := fun index => 6 - index.val)
    · intro index upper
      rw [Snapshot.entries_match_loop.body, slots_constant]
      simp only [bind_tc_ok]
      by_cases inside : index.val < 6
      · have test : index < 6#usize := inside
        obtain ⟨entry, indexed, _⟩ := spec_imp_exists (Array.index_usize_spec snapshot.entries index (by simpa using inside))
        have same : same_target entry entry = ok true := by cases entry <;> simp [same_target]
        simp only [test, ite_true, indexed, bind_tc_ok, same]
        obtain ⟨next, added, value⟩ := spec_imp_exists (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        simp only [added, bind_tc_ok, spec_ok]
        constructor <;> scalar_tac
      · have test : ¬index < 6#usize := inside
        simp [test, spec_ok]
    · simp
  obtain ⟨result, run, same⟩ := total
  simpa only [Snapshot.entries_match, same] using run

private theorem snapshot_matches_self (owner : Owner) (policy : Plan) (snapshot : Snapshot)
    (actual : rows_snapshot ⟨owner⟩ policy = ok snapshot) (plan : snapshot.plan = policy)
    (nodes : snapshot.nodes = Array.make 1#usize [.Atom 0#usize]) : Snapshot.matches snapshot owner = ok true := by
  obtain ⟨sameSource, sourceRun, checked⟩ := Presentation.source_agrees snapshot.source snapshot.source
  have accepted : sameSource = true := checked.mpr rfl
  have newCall : Snapshot.new owner policy = ok snapshot := actual
  have expected : Snapshot.new owner snapshot.plan = ok snapshot := by simpa only [plan] using newCall
  rw [Snapshot.matches, expected]
  simp only [sourceRun, accepted, record_self, bind_tc_ok, ite_true, bne_self_eq_false,
    Bool.false_eq_true, ite_false, nodes, Array.make, headers_self, entries_self]
  rfl

theorem complete_absence_actual :
    ∃ result afterClosure afterScratch,
      rows_prepare ⟨emptyEnded⟩ emptySnapshot closure scratch round = ok (.CompleteAbsent result, afterClosure, afterScratch) ∧
      result.retained = ⟨emptyEnded⟩ ∧ result.judgement.truth = .NegationForced ∧
      result.cone = emptyCone ∧ Intuit.Preserves closure afterClosure 0 9 ∧
      Intuit.Preserves scratch afterScratch 0 3 := by
  obtain ⟨afterClosure, closureRun, closureFrame, _⟩ := empty_reachability_run
  obtain ⟨judgement, afterScratch, evaluated, query, truth, scratchFrame⟩ := empty_evaluation
  refine ⟨⟨⟨emptyEnded⟩, emptySnapshot, judgement, emptyCone,
    Protocol.preparationUsage round 4#usize 1#usize true false⟩, afterClosure, afterScratch, ?_, rfl, truth, rfl,
    closureFrame, scratchFrame⟩
  have matching : Snapshot.matches emptySnapshot emptyEnded = ok true :=
    snapshot_matches_self emptyEnded blocked emptySnapshot empty_snapshot_actual rfl rfl
  have entries := Presentation.snapshot_entries emptyEnded emptySnapshot empty_snapshot_valid
  unfold rows_prepare Continuation.prepare
  rw [matching]
  simp only [bind_tc_ok, ite_true, lift, round]
  rw [show Snapshot.impl.entries emptySnapshot = ok emptyRows.entries from entries]
  simp only [bind_tc_ok]
  rw [empty_rows_run]
  simp only [bind_tc_ok]
  rw [closureRun]
  simp only [bind_tc_ok, uncurry]
  rw [empty_point_run]
  simp only [bind_tc_ok]
  rw [atom_run]
  simp only [bind_tc_ok]
  rw [empty_subject_run]
  simp only [bind_tc_ok, intuit.frontier.FrontierQuery.impl.query, intuit.query.Query.impl.model,
    intuit.model.Model.impl.frame, intuit.frame.Frame.accessibility]
  rw [show recorded_rows.positive_target emptySnapshot emptySubject.query.model.frame.access = ok (.Ok none)
    from empty_positive_target]
  simp only [bind_tc_ok]
  rw [evaluated]
  simp only [bind_tc_ok, uncurry, intuit.frontier.FrontierQuery.impl.observation,
    intuit.presentation.Presentation.impl.reachability]
  rw [show intuit.reachability.Reachability.closed_cone emptySubject.observation.reachability
    0#usize limits = ok (.Ok (some emptyCone)) from empty_cone_run]
  simp only [bind_tc_ok, intuit.evaluate.Judgement.impl.truth, truth, ite_true]
  rfl

private def optimistic : Plan := ⟨Array.repeat 3#usize true, Array.repeat 3#usize true⟩
private def openSnapshot : Snapshot :=
  { emptySnapshot with
    «record» := (Runtime.initial emptySource).«record», plan := optimistic,
    prefixes := Array.repeat 3#usize ⟨0#usize, false⟩,
    profiles := Array.make 3#usize [true, false, false], offer_count := 1#usize }
private def openSeed : Snapshot :=
  { openSnapshot with profiles := Array.repeat 3#usize false, offer_count := 0#usize }

private theorem open_reach : recorded_rows.recorded_reachable (Runtime.initial emptySource) = ok rootOnly := by
  change recorded_rows.recorded_reachable emptyEnded = ok rootOnly
  exact empty_reach

private theorem open_append_zero : Snapshot.append_row openSeed 0#usize = ok openSnapshot := by
  unfold Snapshot.append_row
  simp only [Record.impl.cursors, Record.impl.exhausted, Source.impl.slots, bind_tc_ok]
  rw [Snapshot.append_row_loop, loop]
  simp [Snapshot.append_row_loop.body, openSeed, openSnapshot, emptySnapshot, Runtime.initial,
    emptySource, optimistic, rootOnly, Array.repeat, Array.make, Aeneas.Std.Array.index_usize,
    Aeneas.Std.Array.index_mut_usize, Aeneas.Std.Array.update, Aeneas.Std.Array.set]

private theorem open_append_rest (world : Std.Usize) (inside : 1 ≤ world.val ∧ world.val < 3) :
    Snapshot.append_row openSnapshot world = ok openSnapshot := by
  unfold Snapshot.append_row
  simp only [Record.impl.cursors, Record.impl.exhausted, Source.impl.slots, bind_tc_ok]
  rw [Snapshot.append_row_loop, loop]
  have worlds : world = 1#usize ∨ world = 2#usize := by scalar_tac
  rcases worlds with rfl | rfl <;>
    simp [Snapshot.append_row_loop.body, openSnapshot, emptySnapshot, Runtime.initial,
      emptySource, optimistic, rootOnly, Array.repeat, Array.make, Aeneas.Std.Array.index_usize,
      Aeneas.Std.Array.index_mut_usize, Aeneas.Std.Array.set]

private theorem open_snapshot_rest : Snapshot.new_loop openSnapshot 1#usize = ok openSnapshot := by
  have total : ∃ result, Snapshot.new_loop openSnapshot 1#usize = ok result ∧ result = openSnapshot := by
    unfold Snapshot.new_loop
    apply spec_imp_exists
    apply loop.spec_decr_nat (inv := fun state : Snapshot × Std.Usize =>
      state.1 = openSnapshot ∧ 1 ≤ state.2.val ∧ state.2.val ≤ 3) (measure := fun state => 3 - state.2.val)
    · rintro ⟨snapshot, world⟩ ⟨same, lower, upper⟩
      dsimp only at same lower upper ⊢
      simp only [same]
      rw [Snapshot.new_loop.body]
      by_cases inside : world.val < 3
      · have test : world < WORLDS := by simpa [WORLDS] using inside
        rw [if_pos test, open_append_rest world ⟨lower, inside⟩]
        obtain ⟨next, run, value⟩ := spec_imp_exists (Usize.add_spec (x := world) (y := 1#usize) (by scalar_tac))
        simp only [bind_tc_ok, run, spec_ok]
        exact ⟨⟨by trivial, by scalar_tac, by scalar_tac⟩, by scalar_tac⟩
      · have test : ¬world < WORLDS := by simpa [WORLDS] using inside
        simp [test, spec_ok]
    · exact ⟨rfl, by decide, by decide⟩
  obtain ⟨result, run, same⟩ := total
  simpa only [same] using run

theorem open_snapshot_actual : rows_snapshot ⟨Runtime.initial emptySource⟩ optimistic = ok openSnapshot := by
  simp only [rows_snapshot, Continuation.snapshot, Snapshot.new, Owner.impl.source, Owner.impl.record,
    Source.impl.values, bind_tc_ok, open_reach]
  change Snapshot.new_loop openSeed 0#usize = ok openSnapshot
  unfold Snapshot.new_loop
  rw [loop]
  simp only [Snapshot.new_loop.body, show (0#usize < WORLDS) from by simp [WORLDS], ite_true,
    open_append_zero, increment0, bind_tc_ok]
  exact open_snapshot_rest

private def openRows : intuit.rows.Rows := Presentation.rowsData openSnapshot
private def openReachability : intuit.reachability.Reachability := ⟨openRows, ⟨3#usize, identityAccess⟩⟩
private def openPoint : intuit.presentation.Presentation := ⟨openReachability, 1#usize, Array.to_slice values⟩
private def openSubject : intuit.frontier.FrontierQuery :=
  ⟨openPoint, ⟨Intuit.Presentation.rawModel openPoint, atom, 0#usize, 3#usize⟩⟩
private def openCatalog : intuitif.catalog.Catalog :=
  ⟨openSubject, Presentation.prefixSlice openSnapshot.probes openSnapshot.offer_count,
    Presentation.prefixSlice openSnapshot.profiles openSnapshot.offer_count⟩
private def openPrepared (judgement : intuit.evaluate.Judgement) : Prepared :=
  ⟨⟨Runtime.initial emptySource⟩, openSnapshot, judgement,
    Protocol.preparationUsage round 4#usize 1#usize true true,
    ⟨openCatalog, round.checker, round.search_work, ⟨0#usize, 0#usize⟩⟩⟩

private theorem open_snapshot_valid : Presentation.SnapshotValid (Runtime.initial emptySource) openSnapshot :=
  (Presentation.snapshot_history _ _ _ empty_origin optimistic openSnapshot open_snapshot_actual).1

private theorem open_rows_valid : Intuit.Rows.Valid openRows :=
  Presentation.rows_valid _ _ open_snapshot_valid

private theorem open_rows_run : intuit.rows.Rows.new (Array.to_slice openSnapshot.prefixes)
    openRows.entries limits = ok (.Ok openRows) := by
  apply (Intuit.Rows.new_eq_ok_iff _ _ _ _).mpr
  exact ⟨rfl, by decide, by decide, open_rows_valid, by decide⟩

private theorem open_built : Intuit.Reachability.Construction.Built openRows open_rows_valid
    identityAccess openReachability := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro source target
  fin_cases source <;> fin_cases target <;> decide

private theorem open_point_valid : Intuit.Presentation.Valid openPoint :=
  ⟨open_rows_valid, open_built, empty_model_valid⟩

private theorem open_reachability_run :
    ∃ after, intuit.reachability.Rows.reachability openRows closure limits = ok (.Ok openReachability, after) ∧
      Intuit.Preserves closure after 0 9 := by
  have ready : Intuit.Reachability.Construction.Ready openRows closure limits :=
    ⟨⟨by decide, by decide, by decide, by decide⟩, by decide⟩
  obtain ⟨⟨answer, after⟩, actual, checked⟩ :=
    Intuit.Reachability.Construction.construct openRows open_rows_valid closure limits
  cases answer with
  | Err error => exact False.elim (checked.2.2.1 ready)
  | Ok returned =>
    have returnedBuilt := checked.2.2.2
    have access : returned.frame.access = identityAccess := by
      apply Subtype.ext
      apply List.ext_getElem
      · exact returnedBuilt.shape
      · intro index hi hj
        have bound : index < 9 := by rw [returnedBuilt.shape] at hi; exact hi
        let s : Fin openRows.prefixes.val.length := ⟨index / 3, by change index / 3 < 3; omega⟩
        let t : Fin openRows.prefixes.val.length := ⟨index % 3, by change index % 3 < 3; omega⟩
        have content := (returnedBuilt.content s t).trans (open_built.content s t).symm
        have address : index / 3 * 3 + index % 3 = index := by omega
        change returned.frame.access.val.getD (index / 3 * 3 + index % 3) false =
          identityAccess.val.getD (index / 3 * 3 + index % 3) false at content
        rw [address] at content
        simpa only [List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
          Option.getD_some] using content
    have same : returned = openReachability := by
      cases returned with
      | mk rows frame =>
        cases frame with
        | mk worlds entries =>
          have rowsSame := returnedBuilt.rows
          have worldsSame := returnedBuilt.worlds
          simp only at rowsSame worldsSame access
          subst rows
          subst worlds
          cases access
          rfl
    subst returned
    exact ⟨after, actual, checked.1⟩

private theorem open_point_run : intuit.presentation.Reachability.with_valuation openReachability
    1#usize (Array.to_slice openSnapshot.values) limits = ok (.Ok openPoint) := by
  have ready : Intuit.Model.Ready openReachability.frame 1#usize (Array.to_slice values) limits :=
    ⟨by decide, by decide, by decide, by decide, empty_model_valid, by decide⟩
  obtain ⟨answer, actual, checked⟩ := Intuit.Presentation.construct openReachability open_rows_valid
    open_built 1#usize (Array.to_slice values) limits
  cases answer with
  | Err error => exact False.elim (checked ready)
  | Ok returned => simpa only [checked.1, openPoint, openSnapshot, emptySnapshot] using actual

private theorem open_subject_run : intuit.frontier.Presentation.frontier_query openPoint atom 0#usize = ok (.Ok openSubject) := by
  have query : intuit.query.Model.query (Intuit.Presentation.rawModel openPoint) atom 0#usize =
      ok (.Ok openSubject.query) := by
    apply (Intuit.Query.new_eq_ok_iff _ _ _ _).mpr
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, by decide, by change 3 ≤ core.num.Usize.MAX.val; scalar_tac⟩
  rw [intuit.frontier.Presentation.frontier_query, intuit.presentation.Presentation.model]
  simp only [intuit.reachability.Reachability.impl.frame, bind_tc_ok, query]
  rfl

private theorem open_subject_valid : Intuit.Frontier.Query.Valid openSubject :=
  (Intuit.Frontier.Query.valid_of_construction openPoint open_point_valid atom atom_valid
    (by decide) 0#usize openSubject open_subject_run).2.2

private theorem open_cone_none : intuit.reachability.Reachability.closed_cone openReachability
    0#usize limits = ok (.Ok none) := by
  have ready : Intuit.Reachability.Ready openReachability 0#usize limits :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  have notClosed : ¬Intuit.Reachability.Closed openReachability 0 := by
    intro closed
    have self := closed 0 (by decide) (by rfl)
    cases self
  obtain ⟨answer, run, checked⟩ := Intuit.Reachability.closed_cone openReachability ⟨rfl, rfl⟩ 0#usize limits
  cases answer with
  | Err error => exact False.elim (checked ready)
  | Ok cone =>
    cases cone with
    | none => exact run
    | some current => exact False.elim (notClosed checked.2.2.2)

private theorem open_catalog_valid : Admission.Valid openCatalog := by
  intro index
  fin_cases index
  simp [Admission.HeaderValid, openCatalog, openSubject, openPoint, openReachability, atom,
    Presentation.prefixSlice, openSnapshot, emptySnapshot, Array.repeat, Array.make, Slice.len]

private theorem open_catalog_run : intuitif.catalog.Catalog.new openSubject
    (Presentation.prefixSlice openSnapshot.probes openSnapshot.offer_count)
    (Presentation.prefixSlice openSnapshot.profiles openSnapshot.offer_count) round.admission = ok (.Ok openCatalog) := by
  obtain ⟨answer, run, checked⟩ := Admission.run openSubject
    (Presentation.prefixSlice openSnapshot.probes openSnapshot.offer_count)
    (Presentation.prefixSlice openSnapshot.profiles openSnapshot.offer_count) round.admission
  change intuitif.catalog.Catalog.new _ _ _ _ = _ at run
  cases answer with
  | Err error => exact False.elim (checked ⟨by decide, by decide, open_catalog_valid⟩)
  | Ok admitted => simpa only [checked.1, openCatalog] using run

theorem open_preparation_actual :
    ∃ judgement afterClosure afterScratch,
      rows_prepare ⟨Runtime.initial emptySource⟩ openSnapshot closure scratch round =
        ok (.Ready (openPrepared judgement), afterClosure, afterScratch) ∧
      judgement.truth = .NegationForced ∧ Protocol.PreparedValid (openPrepared judgement) ∧
      Runtime.History (openPrepared judgement).retained.owner 0 [] ∧
      Intuit.Preserves closure afterClosure 0 9 ∧ Intuit.Preserves scratch afterScratch 0 3 := by
  obtain ⟨afterClosure, closureRun, closureFrame⟩ := open_reachability_run
  obtain ⟨judgement, afterScratch, evaluated, _, truth, scratchFrame⟩ := empty_evaluation
  have matching := snapshot_matches_self (Runtime.initial emptySource) optimistic openSnapshot open_snapshot_actual rfl rfl
  have entries := Presentation.snapshot_entries _ _ open_snapshot_valid
  have probes := Presentation.snapshot_probes _ _ open_snapshot_valid
  have profiles := Presentation.snapshot_profiles _ _ open_snapshot_valid
  have executed : rows_prepare ⟨Runtime.initial emptySource⟩ openSnapshot closure scratch round =
      ok (.Ready (openPrepared judgement), afterClosure, afterScratch) := by
    unfold rows_prepare Continuation.prepare
    rw [matching]
    simp only [bind_tc_ok, ite_true, lift, round]
    rw [show Snapshot.impl.entries openSnapshot = ok openRows.entries from entries]
    simp only [bind_tc_ok]
    rw [open_rows_run]
    simp only [bind_tc_ok]
    rw [closureRun]
    simp only [bind_tc_ok, uncurry]
    rw [open_point_run]
    simp only [bind_tc_ok]
    rw [show intuit.formula.Formula.new 1#usize (Array.to_slice openSnapshot.nodes) limits = ok (.Ok atom) from atom_run]
    simp only [bind_tc_ok]
    rw [open_subject_run]
    simp only [bind_tc_ok, intuit.frontier.FrontierQuery.impl.query, intuit.query.Query.impl.model,
      intuit.model.Model.impl.frame, intuit.frame.Frame.accessibility]
    rw [show recorded_rows.positive_target openSnapshot openSubject.query.model.frame.access = ok (.Ok none)
      from empty_positive_target]
    simp only [bind_tc_ok]
    rw [show intuit.evaluate.Query.evaluate openSubject.query scratch limits = ok (.Ok judgement, afterScratch) from evaluated]
    simp only [bind_tc_ok, uncurry, intuit.frontier.FrontierQuery.impl.observation,
      intuit.presentation.Presentation.impl.reachability]
    rw [show intuit.reachability.Reachability.closed_cone openSubject.observation.reachability 0#usize limits =
      ok (.Ok none) from open_cone_none]
    simp only [bind_tc_ok, show openSnapshot.offer_count ≠ 0#usize from by decide, ite_false]
    rw [show Snapshot.impl.probes openSnapshot = ok (Presentation.prefixSlice openSnapshot.probes openSnapshot.offer_count) from probes,
      show Snapshot.impl.profiles openSnapshot = ok (Presentation.prefixSlice openSnapshot.profiles openSnapshot.offer_count) from profiles]
    simp only [bind_tc_ok]
    rw [show intuitif.catalog.Catalog.new openSubject
      (Presentation.prefixSlice openSnapshot.probes openSnapshot.offer_count)
      (Presentation.prefixSlice openSnapshot.profiles openSnapshot.offer_count) ⟨3#usize, 3#usize⟩ = ok (.Ok openCatalog)
      from open_catalog_run]
    rfl
  have derived := Protocol.prepared_from_history ⟨Runtime.initial emptySource⟩ 0 [] empty_origin
    optimistic openSnapshot open_snapshot_actual closure scratch afterClosure afterScratch round _ executed
  exact ⟨judgement, afterClosure, afterScratch, executed, truth, derived.1, derived.2, closureFrame, scratchFrame⟩

private def proposedTrue : Slice Bool := ⟨[true], by scalar_tac⟩

private theorem open_profile : Selection.ProfileAt openCatalog 0 proposedTrue := rfl

private theorem open_checker_ready (before : Slice Bool) (space : 1 ≤ before.val.length) :
    Intuit.Frontier.Check.Ready openSubject 0#usize proposedTrue before round.checker := by
  let input : Intuit.Frontier.Classical.Input atom proposedTrue := ⟨atom_valid, by decide, rfl⟩
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, space⟩,
    input, by decide, ?_, by decide, by decide⟩
  refine ⟨rfl, ?_, ?_⟩
  · intro atomIndex inside
    have zero : atomIndex = 0 := by change atomIndex < 1 at inside; omega
    subst atomIndex
    simp [Intuit.Frontier.Scan.AtomAt, Intuit.Frontier.CheckedProfile.pending, openSubject,
      openPoint, openReachability, openRows, Presentation.rowsData, openSnapshot, Runtime.initial,
      Array.repeat, Array.to_slice, Intuit.Rows.header, Intuit.Model.value, values, Array.make]
  · intro impossible
    cases impossible

private theorem open_candidate : Selection.CandidateAt openCatalog 0 := by
  have ready := open_checker_ready scratch (by decide)
  exact ⟨proposedTrue, open_profile, ready.2.choose, ready.2.choose_spec.1,
    ready.2.choose_spec.2.1, ready.2.choose_spec.2.2.1⟩

private theorem open_contact_success (before after : Slice Bool) (space : 1 ≤ before.val.length)
    (answer : core.result.Result (Option intuit.frontier.FrontierWitness) intuit.error.Error)
    (contact : Selection.Contact (openPrepared (⟨emptySubject.query, .NegationForced, 0#usize⟩)).search before after answer) :
    ∃ witness, answer = .Ok (some witness) := by
  obtain ⟨offered, profile, checked⟩ := contact
  have same : offered = proposedTrue := Subtype.ext (profile.trans open_profile.symm)
  subst offered
  obtain ⟨witness, updated, success⟩ :=
    (Intuit.Frontier.Check.accepts_iff openSubject open_subject_valid 0#usize proposedTrue before round.checker).mpr
      (open_checker_ready before space)
  have equal := Result.ok.inj (checked.symm.trans success)
  exact ⟨witness, congrArg Prod.fst equal⟩

private theorem open_search_selected (judgement : intuit.evaluate.Judgement)
    (valid : Protocol.PreparedValid (openPrepared judgement)) (before : Slice Bool)
    (space : 1 ≤ before.val.length) :
    ∃ selected after, intuitif_capture.step (openPrepared judgement).search before = ok (.Ok (.Selected selected), after) ∧
      selected.index = 0#usize := by
  obtain ⟨⟨answer, after⟩, run, frame, checked⟩ := Selection.step_run (openPrepared judgement).search valid.search before
  cases answer with
  | Err error =>
    cases error with
    | Refused index cause usage =>
      rcases checked.2.2.2 with overflow | refused
      · have impossible := overflow.2
        change Usize.max < 9 at impossible
        exact False.elim (by scalar_tac)
      · have impossible := refused.2.2
        change 27 - 0 < 9 at impossible
        omega
    | Checker index error usage =>
      obtain ⟨witness, same⟩ := open_contact_success before after space (.Err error) checked.2.2
      cases same
  | Ok outcome =>
    cases outcome with
    | Continue next =>
      obtain ⟨witness, same⟩ := open_contact_success before after space (.Ok none) checked.2.2.2.2.2.2
      cases same
    | NoMatch usage =>
      have impossible := checked.2.2.1 0 (by change 0 < 1; decide)
      exact False.elim (impossible open_candidate)
    | Selected selected => exact ⟨selected, after, run, checked.2.1⟩

private def openPending (judgement : intuit.evaluate.Judgement) (selected : intuitif.select.Selection) : Pending :=
  ⟨⟨Runtime.initial emptySource⟩, openSnapshot, judgement,
    Protocol.preparationUsage round 4#usize 1#usize true true, selected, ⟨0#usize, 0#usize⟩⟩

theorem optimistic_end_round :
    ∃ judgement afterClosure afterPreparation selected afterProbe history,
      rows_prepare ⟨Runtime.initial emptySource⟩ openSnapshot closure scratch round =
        ok (.Ready (openPrepared judgement), afterClosure, afterPreparation) ∧
      rows_step (openPrepared judgement) afterPreparation = ok (.Selected (openPending judgement selected), afterProbe) ∧
      rows_observe (openPending judgement selected) output 1#usize = ok (.Observed ⟨emptyEnded⟩ emptyReceipt history, output) ∧
      Protocol.PendingValid (openPending judgement selected) ∧
      Runtime.History emptyEnded 1 [emptyReceipt] ∧
      selected.witness.values.val = [true] ∧ emptyReceipt.observation = .End ∧
      history.snapshot = openSnapshot ∧ history.judgement = judgement ∧
      Intuit.Preserves scratch afterPreparation 0 3 ∧ Intuit.Preserves afterPreparation afterProbe 0 1 := by
  obtain ⟨judgement, afterClosure, afterPreparation, prepared, _, preparedValid, origin, _, preparationFrame⟩ :=
    open_preparation_actual
  have space : 1 ≤ afterPreparation.val.length := by rw [preparationFrame.1]; decide
  obtain ⟨selected, afterProbe, selectedCall, index⟩ := open_search_selected judgement preparedValid afterPreparation space
  have stepCall : rows_step (openPrepared judgement) afterPreparation =
      ok (.Selected (openPending judgement selected), afterProbe) := by
    unfold rows_step Prepared.step
    rw [show intuitif.select.Search.step (openPrepared judgement).search afterPreparation =
      ok (.Ok (.Selected selected), afterProbe) from selectedCall]
    simp only [bind_tc_ok, uncurry, intuitif.select.Selection.impl.index, index]
    rfl
  have stepFacts := Protocol.probe_checked (openPrepared judgement) preparedValid afterPreparation afterProbe _ stepCall
  have pendingValid : Protocol.PendingValid (openPending judgement selected) := stepFacts.2.2.2.2.2.1
  have observed : rows_observe (openPending judgement selected) output 1#usize =
      ok (.Observed ⟨emptyEnded⟩ emptyReceipt
        ⟨openSnapshot, judgement, Protocol.preparationUsage round 4#usize 1#usize true true, selected, emptyReceipt⟩, output) := by
    unfold rows_observe Pending.observe
    rw [show Owner.inspect (openPending judgement selected).retained.owner (openPending judgement selected).action
      output 1#usize = ok (.Observed emptyEnded emptyReceipt, output) from empty_root_end]
    rfl
  have history := Protocol.observed_history (openPending judgement selected) 0 [] origin output output 1#usize
    ⟨emptyEnded⟩ emptyReceipt _ observed
  have selectedContract := Contract.selected_contract (openPrepared judgement).search preparedValid.search
    afterPreparation afterProbe selected selectedCall
  have profile := selectedContract.profile
  have offered : selected.witness.values.val = [true] := by
    rw [selectedContract.catalog, index] at profile
    exact profile
  exact ⟨judgement, afterClosure, afterPreparation, selected, afterProbe, _, prepared, stepCall, observed,
    pendingValid, history.1, offered, rfl, history.2.1, history.2.2.1, preparationFrame, stepFacts.1⟩

theorem complete_absence_owned_end :
    ∃ result afterClosure afterScratch subject, ∃ binding : Presentation.QueryBinding emptyEnded emptySnapshot subject,
      rows_prepare ⟨emptyEnded⟩ emptySnapshot closure scratch round = ok (.CompleteAbsent result, afterClosure, afterScratch) ∧
      (Presentation.sourceCompletion 1 [emptyReceipt] empty_end_history binding).model.Forces
        ⟨⟨subject.query.world.val, binding.checked.query.subject.world⟩⟩
        (MinervaOrder.Intuitionistic.Formula.atom (Presentation.atomZero binding)).neg ∧
      ∀ target : Fin subject.query.model.frame.worlds.val,
        (Presentation.sourceSystem emptyEnded.source subject.query.model.frame.worlds.val).Reach
          ⟨subject.query.world.val, binding.checked.query.subject.world⟩ target →
        Runtime.value emptyEnded.source target.val = false ∧
        ∃ receipt ∈ [emptyReceipt], receipt.source = emptyEnded.source ∧ receipt.action.source.val = target.val ∧
          receipt.action.next_slot.val = Runtime.length emptyEnded.source target.val ∧ receipt.observation = .End := by
  obtain ⟨result, afterClosure, afterScratch, prepared, _⟩ := complete_absence_actual
  obtain ⟨_, _, _, subject, binding, _, _, forced, coverage⟩ :=
    Protocol.complete_absent_from_history ⟨emptyEnded⟩ 1 [emptyReceipt] empty_end_history blocked
      emptySnapshot empty_snapshot_actual closure scratch afterClosure afterScratch round result prepared
  exact ⟨result, afterClosure, afterScratch, subject, binding, prepared, forced, coverage⟩

theorem selected_refusal_recovery :
    ∃ judgement afterClosure afterPreparation selected afterProbe,
      rows_prepare ⟨Runtime.initial emptySource⟩ openSnapshot closure scratch round =
        ok (.Ready (openPrepared judgement), afterClosure, afterPreparation) ∧
      rows_step (openPrepared judgement) afterPreparation = ok (.Selected (openPending judgement selected), afterProbe) ∧
      rows_observe (openPending judgement selected) output 0#usize =
        ok (.Failed (openPending judgement selected) (.Refused .Work), output) ∧
      rows_pending_recover (openPending judgement selected) =
        ok (⟨Runtime.initial emptySource⟩, Protocol.preparationUsage round 4#usize 1#usize true true, selected) ∧
      Runtime.History (Runtime.initial emptySource) 0 [] ∧
      Runtime.exhausted (Runtime.initial emptySource).«record» 0 = false ∧
      selected.usage.attempts.val = 1 ∧ selected.usage.reserved_work.val = 9 := by
  obtain ⟨judgement, afterClosure, afterPreparation, selected, afterProbe, history,
    prepared, stepped, _, pendingValid, _⟩ := optimistic_end_round
  have refusal := Runtime.refuse_work (openPending judgement selected).retained.owner
    (openPending judgement selected).action output pendingValid.eligible
  have observed : rows_observe (openPending judgement selected) output 0#usize =
      ok (.Failed (openPending judgement selected) (.Refused .Work), output) := by
    unfold rows_observe Pending.observe
    rw [show Owner.inspect (openPending judgement selected).retained.owner
      (openPending judgement selected).action output 0#usize =
      ok (.Failed (openPending judgement selected).retained.owner (.Refused .Work), output) from refusal]
    rfl
  have preparedValid := (Protocol.prepared_from_history ⟨Runtime.initial emptySource⟩ 0 [] empty_origin
    optimistic openSnapshot open_snapshot_actual closure scratch afterClosure afterPreparation round _ prepared).1
  have facts := Protocol.probe_checked _ preparedValid afterPreparation afterProbe _ stepped
  have paid := facts.2.2.2.2.2.2.2.charged
  refine ⟨judgement, afterClosure, afterPreparation, selected, afterProbe, prepared, stepped, observed, rfl,
    Runtime.History.failed empty_origin refusal, by decide, ?_, ?_⟩
  · exact paid.1
  · exact paid.2.1

end Minerva.Verification.Intuitif.RecordedRows.Examples

namespace Minerva.Verification.Intuitif.RecordedRows.Examples.Positive

open Aeneas Aeneas.Std Result ControlFlow WP intuitif_capture recorded_rows recorded_rows_runtime

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

private theorem owner_eq : Examples.reachedOwner =
    ⟨Examples.source, ⟨Array.make 3#usize [2#usize, 1#usize, 0#usize],
      Array.make 3#usize [true, false, false]⟩⟩ := rfl

private theorem add_eq (left right total : Std.Usize)
    (value : left.val + right.val = total.val) (bound : left.val + right.val ≤ Usize.max) :
    left + right = ok total := by
  obtain ⟨result, run, equal⟩ := spec_imp_exists
    (Usize.add_spec (x := left) (y := right) bound)
  have same : result = total := UScalar.eq_of_val_eq (equal.trans value)
  simpa only [same] using run

private theorem multiply_eq (left right total : Std.Usize)
    (value : left.val * right.val = total.val) (bound : left.val * right.val ≤ Usize.max) :
    left * right = ok total := by
  obtain ⟨result, run, equal⟩ := spec_imp_exists
    (Usize.mul_spec (x := left) (y := right) bound)
  have same : result = total := UScalar.eq_of_val_eq (equal.trans value)
  simpa only [same] using run

private theorem add00 : (0#usize + 0#usize) = ok 0#usize := add_eq _ _ _ (by decide) (by scalar_tac)
private theorem add01 : (0#usize + 1#usize) = ok 1#usize := add_eq _ _ _ (by decide) (by scalar_tac)
private theorem add11 : (1#usize + 1#usize) = ok 2#usize := add_eq _ _ _ (by decide) (by scalar_tac)
private theorem add21 : (2#usize + 1#usize) = ok 3#usize := add_eq _ _ _ (by decide) (by scalar_tac)
private theorem add20 : (2#usize + 0#usize) = ok 2#usize := add_eq _ _ _ (by decide) (by scalar_tac)
private theorem mul02 : (0#usize * 2#usize) = ok 0#usize := multiply_eq _ _ _ (by decide) (by scalar_tac)
private theorem mul12 : (1#usize * 2#usize) = ok 2#usize := multiply_eq _ _ _ (by decide) (by scalar_tac)

attribute [local simp] add00 add01 add11 add21 add20 mul02 mul12

private def firstTwo : Array Bool 3#usize := Array.make 3#usize [true, true, false]
private def allThree : Array Bool 3#usize := Array.repeat 3#usize true

private theorem relax0_first : recorded_rows.relax_row Examples.reachedOwner rootOnly 0#usize = ok firstTwo := by
  simp only [recorded_rows.relax_row, Owner.impl.source, Source.impl.slots, Owner.impl.record,
    Record.impl.cursors, bind_tc_ok, owner_eq]
  simp [rootOnly, Examples.source, Examples.slots, Array.make, Aeneas.Std.Array.index_usize]
  rw [recorded_rows.relax_row_loop, loop]
  simp [recorded_rows.relax_row_loop.body, recorded_rows.relax_entry, SLOTS_PER_ROW, Aeneas.Std.Array.index_usize]
  rw [loop]
  simp [Aeneas.Std.Array.update]
  rw [loop]
  simp [firstTwo, Array.make]

private theorem relax1_first : recorded_rows.relax_row Examples.reachedOwner firstTwo 1#usize = ok allThree := by
  simp only [recorded_rows.relax_row, Owner.impl.source, Source.impl.slots, Owner.impl.record,
    Record.impl.cursors, bind_tc_ok, owner_eq]
  simp [firstTwo, Examples.source, Examples.slots, Array.make, Aeneas.Std.Array.index_usize]
  rw [recorded_rows.relax_row_loop, loop]
  simp [recorded_rows.relax_row_loop.body, recorded_rows.relax_entry, SLOTS_PER_ROW, Aeneas.Std.Array.index_usize, Aeneas.Std.Array.update]
  rw [loop]
  simp [allThree, Array.repeat]

private theorem relax2 (reachable : Array Bool 3#usize) :
    recorded_rows.relax_row Examples.reachedOwner reachable 2#usize = ok reachable := by
  obtain ⟨entry, indexed, _⟩ := spec_imp_exists (Array.index_usize_spec reachable 2#usize (by simp))
  simp only [recorded_rows.relax_row, Owner.impl.source, Source.impl.slots, Owner.impl.record,
    Record.impl.cursors, bind_tc_ok, owner_eq, indexed]
  cases entry with
  | false => rfl
  | true =>
    rw [recorded_rows.relax_row_loop, loop]
    simp [recorded_rows.relax_row_loop.body, Array.make, Aeneas.Std.Array.index_usize]

private theorem relax0_all : recorded_rows.relax_row Examples.reachedOwner allThree 0#usize = ok allThree := by
  simp only [recorded_rows.relax_row, Owner.impl.source, Source.impl.slots, Owner.impl.record,
    Record.impl.cursors, bind_tc_ok, owner_eq]
  simp [allThree, Examples.source, Examples.slots, Array.make, Array.repeat, Aeneas.Std.Array.index_usize]
  rw [recorded_rows.relax_row_loop, loop]
  simp [recorded_rows.relax_row_loop.body, recorded_rows.relax_entry, SLOTS_PER_ROW, Aeneas.Std.Array.index_usize]
  rw [loop]
  simp [Aeneas.Std.Array.update]
  rw [loop]
  simp []

private theorem relax1_all : recorded_rows.relax_row Examples.reachedOwner allThree 1#usize = ok allThree := by
  simp only [recorded_rows.relax_row, Owner.impl.source, Source.impl.slots, Owner.impl.record,
    Record.impl.cursors, bind_tc_ok, owner_eq]
  simp [allThree, Examples.source, Examples.slots, Array.make, Array.repeat, Aeneas.Std.Array.index_usize]
  rw [recorded_rows.relax_row_loop, loop]
  simp [recorded_rows.relax_row_loop.body, recorded_rows.relax_entry, SLOTS_PER_ROW, Aeneas.Std.Array.index_usize, Aeneas.Std.Array.update]
  rw [loop]
  simp []

private theorem relax_first : recorded_rows.relax Examples.reachedOwner rootOnly = ok allThree := by
  rw [recorded_rows.relax, recorded_rows.relax_loop, loop]
  simp only [recorded_rows.relax_loop.body, WORLDS, show (0#usize < 3#usize) from by decide,
    ite_true, relax0_first, add01, bind_tc_ok]
  rw [loop]
  simp only [show (1#usize < 3#usize) from by decide, ite_true, relax1_first, add11, bind_tc_ok]
  rw [loop]
  simp only [show (2#usize < 3#usize) from by decide, ite_true, relax2, add21, bind_tc_ok]
  rw [loop]
  simp []

private theorem relax_all : recorded_rows.relax Examples.reachedOwner allThree = ok allThree := by
  rw [recorded_rows.relax, recorded_rows.relax_loop, loop]
  simp only [recorded_rows.relax_loop.body, WORLDS, show (0#usize < 3#usize) from by decide,
    ite_true, relax0_all, add01, bind_tc_ok]
  rw [loop]
  simp only [show (1#usize < 3#usize) from by decide, ite_true, relax1_all, add11, bind_tc_ok]
  rw [loop]
  simp only [show (2#usize < 3#usize) from by decide, ite_true, relax2, add21, bind_tc_ok]
  rw [loop]
  simp []

private theorem positive_reach : recorded_rows.recorded_reachable Examples.reachedOwner = ok allThree := by
  have start : Array.update (Array.repeat 3#usize false) 0#usize true = ok rootOnly := by
    simp [Aeneas.Std.Array.update, rootOnly, Array.repeat, Array.make]
  rw [recorded_rows.recorded_reachable, start]
  simp only [bind_tc_ok]
  rw [recorded_rows.recorded_reachable_loop, loop]
  simp only [recorded_rows.recorded_reachable_loop.body, WORLDS,
    show (0#usize < 3#usize) from by decide, ite_true, relax_first, add01, bind_tc_ok]
  rw [loop]
  simp only [show (1#usize < 3#usize) from by decide, ite_true, relax_all, add11, bind_tc_ok]
  rw [loop]
  simp only [show (2#usize < 3#usize) from by decide, ite_true, relax_all, add21, bind_tc_ok]
  rw [loop]
  simp []

private def positiveSnapshot : Snapshot :=
  ⟨Examples.source, Examples.reachedOwner.«record», blocked,
    Array.make 3#usize [⟨2#usize, true⟩, ⟨3#usize, false⟩, ⟨3#usize, false⟩],
    Examples.slots, 3#usize, Examples.values, Array.make 1#usize [.Atom 0#usize], allThree,
    Array.repeat 3#usize ⟨0#usize, 0#usize⟩, Array.repeat 3#usize ⟨0#usize, 0#usize⟩,
    Array.repeat 3#usize false, 0#usize⟩

private def snapshot0 : Snapshot :=
  { positiveSnapshot with
    prefixes := Array.repeat 3#usize ⟨0#usize, false⟩,
    entries := Array.repeat 6#usize none, entry_count := 0#usize }

private def snapshot1 : Snapshot :=
  { positiveSnapshot with
    prefixes := Array.make 3#usize [⟨2#usize, true⟩, ⟨0#usize, false⟩, ⟨0#usize, false⟩],
    entries := Array.make 6#usize [none, some 1#usize, none, none, none, none], entry_count := 2#usize }

private def snapshot2 : Snapshot :=
  { positiveSnapshot with
    prefixes := Array.make 3#usize [⟨2#usize, true⟩, ⟨3#usize, false⟩, ⟨0#usize, false⟩] }

private theorem append0 : Snapshot.append_row snapshot0 0#usize = ok snapshot1 := by
  unfold Snapshot.append_row
  simp only [Record.impl.cursors, Record.impl.exhausted, Source.impl.slots, bind_tc_ok]
  rw [Snapshot.append_row_loop, loop]
  simp [Snapshot.append_row_loop.body, snapshot0, positiveSnapshot, owner_eq,
    Examples.source, Examples.slots, blocked, SLOTS_PER_ROW, Array.repeat, Array.make,
    Aeneas.Std.Array.index_usize, Aeneas.Std.Array.update]
  rw [loop]
  simp
  rw [loop]
  simp [snapshot1, positiveSnapshot, owner_eq, Examples.source, blocked,
    Examples.slots, Array.repeat, Array.make, Aeneas.Std.Array.index_usize,
    Aeneas.Std.Array.index_mut_usize, Aeneas.Std.Array.set]

private theorem append1 : Snapshot.append_row snapshot1 1#usize = ok snapshot2 := by
  unfold Snapshot.append_row
  simp only [Record.impl.cursors, Record.impl.exhausted, Source.impl.slots, bind_tc_ok]
  rw [Snapshot.append_row_loop, loop]
  simp [Snapshot.append_row_loop.body, snapshot1, positiveSnapshot, owner_eq,
    Examples.source, Examples.slots, blocked, SLOTS_PER_ROW, Array.repeat, Array.make,
    Aeneas.Std.Array.index_usize, Aeneas.Std.Array.update]
  rw [loop]
  simp [snapshot2, positiveSnapshot, owner_eq, Examples.source, blocked,
    Examples.slots, Array.repeat, Array.make, Aeneas.Std.Array.index_usize,
    Aeneas.Std.Array.index_mut_usize, Aeneas.Std.Array.set]

private theorem append2 : Snapshot.append_row snapshot2 2#usize = ok positiveSnapshot := by
  unfold Snapshot.append_row
  simp only [Record.impl.cursors, Record.impl.exhausted, Source.impl.slots, bind_tc_ok]
  rw [Snapshot.append_row_loop, loop]
  simp [Snapshot.append_row_loop.body, snapshot2, positiveSnapshot, owner_eq,
    Examples.source, Examples.slots, blocked, Array.repeat, Array.make,
    Aeneas.Std.Array.index_usize, Aeneas.Std.Array.index_mut_usize, Aeneas.Std.Array.set]

theorem positive_snapshot_actual : rows_snapshot ⟨Examples.reachedOwner⟩ blocked = ok positiveSnapshot := by
  simp only [rows_snapshot, Continuation.snapshot, Snapshot.new, Owner.impl.source, Owner.impl.record,
    Source.impl.values, bind_tc_ok, positive_reach]
  change Snapshot.new_loop snapshot0 0#usize = ok positiveSnapshot
  rw [Snapshot.new_loop, loop]
  simp only [Snapshot.new_loop.body, WORLDS, show (0#usize < 3#usize) from by decide,
    ite_true, append0, add01, bind_tc_ok]
  rw [loop]
  simp only [show (1#usize < 3#usize) from by decide, ite_true, append1, add11, bind_tc_ok]
  rw [loop]
  simp only [show (2#usize < 3#usize) from by decide, ite_true, append2, add21, bind_tc_ok]
  rw [loop]
  simp

private def rows : intuit.rows.Rows := Presentation.rowsData positiveSnapshot
private def access : Slice Bool := ⟨[true, true, true, false, true, true, false, false, true], by scalar_tac⟩
private def reachability : intuit.reachability.Reachability := ⟨rows, ⟨3#usize, access⟩⟩
private def point : intuit.presentation.Presentation := ⟨reachability, 1#usize, Array.to_slice Examples.values⟩
private def subject : intuit.frontier.FrontierQuery :=
  ⟨point, ⟨Intuit.Presentation.rawModel point, atom, 0#usize, 3#usize⟩⟩
private def targetQuery : intuit.query.Query := ⟨subject.query.model, atom, 2#usize, 3#usize⟩

private theorem snapshot_valid : Presentation.SnapshotValid Examples.reachedOwner positiveSnapshot :=
  (Presentation.snapshot_history _ _ _ Examples.reached_history blocked positiveSnapshot positive_snapshot_actual).1

private theorem atom_run : intuit.formula.Formula.new 1#usize (Array.to_slice positiveSnapshot.nodes) limits = ok (.Ok atom) := by
  apply (Intuit.Formula.new_eq_ok_iff _ _ _ _).mpr
  exact ⟨rfl, by decide, by decide, by decide, atom_valid, by decide⟩

private theorem rows_valid : Intuit.Rows.Valid rows :=
  Presentation.rows_valid Examples.reachedOwner positiveSnapshot snapshot_valid

private theorem rows_run : intuit.rows.Rows.new (Array.to_slice positiveSnapshot.prefixes)
    rows.entries limits = ok (.Ok rows) := by
  apply (Intuit.Rows.new_eq_ok_iff _ _ _ _).mpr
  exact ⟨rfl, by decide, by decide, rows_valid, by decide⟩

private theorem built : Intuit.Reachability.Construction.Built rows rows_valid access reachability := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro source target
  fin_cases source <;> fin_cases target <;> decide

private theorem model_valid : Intuit.Model.Valid (Intuit.Presentation.rawModel point) := by
  refine ⟨built.frame_valid, rfl, ?_⟩
  intro source hs target ht atomIndex ha
  have a : atomIndex = 0 := by change atomIndex < 1 at ha; omega
  have s : source = 0 ∨ source = 1 ∨ source = 2 := by change source < 3 at hs; omega
  have t : target = 0 ∨ target = 1 ∨ target = 2 := by change target < 3 at ht; omega
  subst atomIndex
  rcases s with rfl | rfl | rfl <;> rcases t with rfl | rfl | rfl <;>
    simp [Intuit.Model.PersistentAt, point, reachability, access, Intuit.Frame.access,
      Intuit.Model.value, Examples.values, Array.to_slice, Array.make]

private theorem point_valid : Intuit.Presentation.Valid point := ⟨rows_valid, built, model_valid⟩

private theorem reachability_run :
    ∃ after, intuit.reachability.Rows.reachability rows closure limits = ok (.Ok reachability, after) ∧
      Intuit.Preserves closure after 0 9 ∧ after.val.take 9 = access.val := by
  have ready : Intuit.Reachability.Construction.Ready rows closure limits :=
    ⟨⟨by decide, by decide, by decide, by decide⟩, by decide⟩
  obtain ⟨⟨answer, after⟩, actual, checked⟩ :=
    Intuit.Reachability.Construction.construct rows rows_valid closure limits
  cases answer with
  | Err error => exact False.elim (checked.2.2.1 ready)
  | Ok returned =>
    have returnedBuilt := checked.2.2.2
    have sameAccess : returned.frame.access = access := by
      apply Subtype.ext
      apply List.ext_getElem
      · exact returnedBuilt.shape
      · intro index hi hj
        have bound : index < 9 := by rw [returnedBuilt.shape] at hi; exact hi
        let s : Fin rows.prefixes.val.length := ⟨index / 3, by change index / 3 < 3; omega⟩
        let t : Fin rows.prefixes.val.length := ⟨index % 3, by change index % 3 < 3; omega⟩
        have content := (returnedBuilt.content s t).trans (built.content s t).symm
        have address : index / 3 * 3 + index % 3 = index := by omega
        change returned.frame.access.val.getD (index / 3 * 3 + index % 3) false =
          access.val.getD (index / 3 * 3 + index % 3) false at content
        rw [address] at content
        simpa only [List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
          Option.getD_some] using content
    have same : returned = reachability := by
      cases returned with
      | mk actualRows frame =>
        cases frame with
        | mk worlds entries =>
          have rowsSame := returnedBuilt.rows
          have worldsSame := returnedBuilt.worlds
          simp only at rowsSame worldsSame sameAccess
          subst actualRows
          subst worlds
          cases sameAccess
          rfl
    subst returned
    exact ⟨after, actual, checked.1, returnedBuilt.storage.symm⟩

private theorem point_run : intuit.presentation.Reachability.with_valuation reachability
    1#usize (Array.to_slice positiveSnapshot.values) limits = ok (.Ok point) := by
  have ready : Intuit.Model.Ready reachability.frame 1#usize (Array.to_slice Examples.values) limits :=
    ⟨by decide, by decide, by decide, by decide, model_valid, by decide⟩
  obtain ⟨answer, actual, checked⟩ := Intuit.Presentation.construct reachability rows_valid
    built 1#usize (Array.to_slice Examples.values) limits
  cases answer with
  | Err error => exact False.elim (checked ready)
  | Ok returned => simpa only [checked.1, point, positiveSnapshot] using actual

private theorem subject_run : intuit.frontier.Presentation.frontier_query point atom 0#usize = ok (.Ok subject) := by
  have query : intuit.query.Model.query (Intuit.Presentation.rawModel point) atom 0#usize =
      ok (.Ok subject.query) := by
    apply (Intuit.Query.new_eq_ok_iff _ _ _ _).mpr
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, by decide, by change 3 ≤ core.num.Usize.MAX.val; scalar_tac⟩
  rw [intuit.frontier.Presentation.frontier_query, intuit.presentation.Presentation.model]
  simp only [intuit.reachability.Reachability.impl.frame, bind_tc_ok, query]
  rfl

private theorem subject_valid : Intuit.Frontier.Query.Valid subject :=
  (Intuit.Frontier.Query.valid_of_construction point point_valid atom atom_valid
    (by decide) 0#usize subject subject_run).2.2

private theorem target_query_run : intuit.query.Model.query subject.query.model subject.query.formula 2#usize =
    ok (.Ok targetQuery) := by
  apply (Intuit.Query.new_eq_ok_iff _ _ _ _).mpr
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, by decide, by change 3 ≤ core.num.Usize.MAX.val; scalar_tac⟩

private theorem target_valid : Intuit.Query.Valid targetQuery :=
  Intuit.Query.valid_of_query subject.query.model subject.query.formula 2#usize atom_valid
    (by decide) targetQuery target_query_run

private theorem positive_target_actual : recorded_rows.positive_target positiveSnapshot access = ok (.Ok (some 2#usize)) := by
  obtain ⟨answer, run, checked⟩ := Protocol.positive_target_run positiveSnapshot access (by decide)
  have agreement : Protocol.agreesThrough positiveSnapshot access 3 := by
    intro index inside
    have cases : index = 0 ∨ index = 1 ∨ index = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> rfl
  have onlyHit : ∀ index, index < 3 → (Protocol.positive positiveSnapshot access index ↔ index = 2) := by
    intro index inside
    have cases : index = 0 ∨ index = 1 ∨ index = 2 := by omega
    rcases cases with rfl | rfl | rfl <;>
      simp [Protocol.positive, Protocol.coordinate, positiveSnapshot, access, Examples.values, Array.make]
  cases answer with
  | Err error => exact False.elim (checked.2.choose_spec.2 (agreement _ checked.2.choose_spec.1))
  | Ok selected =>
    cases selected with
    | none => exact False.elim (checked.2 2 (by decide) ((onlyHit 2 (by decide)).mpr rfl))
    | some target =>
      have value : target.val = 2 := (onlyHit target.val checked.2.1).mp checked.2.2.1
      have same : target = 2#usize := UScalar.eq_of_val_eq (by simpa using value)
      simpa only [same] using run

private theorem target_evaluation :
    ∃ judgement after, intuit.evaluate.Query.evaluate targetQuery scratch limits = ok (.Ok judgement, after) ∧
      judgement.query = targetQuery ∧ judgement.truth = .Forced ∧
      Intuit.Preserves scratch after 0 3 := by
  have space : Intuit.Evaluation.Capacity targetQuery scratch limits :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have enough : Intuit.Evaluation.work targetQuery model_valid target_valid ≤ limits.work.val := by decide
  obtain ⟨⟨answer, after⟩, actual, frame, checked⟩ :=
    Intuit.Evaluation.run targetQuery model_valid target_valid scratch limits space
  cases answer with
  | Err error => exact False.elim (Nat.not_lt_of_ge enough checked.2)
  | Ok judgement =>
    have positive := (Intuit.Model.semantic _ model_valid).evaluate_iff_forces
      (Intuit.Evaluation.rootFormula target_valid.subject) ⟨2, by decide⟩
    have negative := (Intuit.Model.semantic _ model_valid).evaluate_iff_forces
      (Intuit.Evaluation.rootFormula target_valid.subject).neg ⟨2, by decide⟩
    have positiveValue : (Intuit.Model.semantic _ model_valid).evaluate
        (Intuit.Evaluation.rootFormula target_valid.subject) ⟨2, by decide⟩ = true := by decide
    have negativeValue : (Intuit.Model.semantic _ model_valid).evaluate
        (Intuit.Evaluation.rootFormula target_valid.subject).neg ⟨2, by decide⟩ = false := by decide
    have meaning := checked.2.2.2
    have truth : judgement.truth = .Forced := by
      cases classification : judgement.truth with
      | Forced => rfl
      | Neither =>
        simp only [classification, Intuit.ForcesTruth] at meaning
        exact False.elim (meaning.1 (positive.mp positiveValue))
      | NegationForced =>
        simp only [classification, Intuit.ForcesTruth] at meaning
        exact False.elim (Bool.false_ne_true (negativeValue.symm.trans (negative.mpr meaning)))
    exact ⟨judgement, after, actual, checked.1, truth, frame⟩

private theorem prepare_actual :
    ∃ result afterClosure afterScratch,
      rows_prepare ⟨Examples.reachedOwner⟩ positiveSnapshot closure scratch round =
        ok (.Reached result, afterClosure, afterScratch) ∧
      result.retained = ⟨Examples.reachedOwner⟩ ∧ result.snapshot = positiveSnapshot ∧
      result.target_judgement.query = targetQuery ∧ result.target_judgement.truth = .Forced ∧
      result.usage = Protocol.preparationUsage round 4#usize 1#usize false false ∧
      Intuit.Preserves closure afterClosure 0 9 ∧ Intuit.Preserves scratch afterScratch 0 3 := by
  obtain ⟨afterClosure, closureRun, closureFrame, _⟩ := reachability_run
  obtain ⟨judgement, afterScratch, evaluated, query, truth, scratchFrame⟩ := target_evaluation
  refine ⟨⟨⟨Examples.reachedOwner⟩, positiveSnapshot, judgement,
    Protocol.preparationUsage round 4#usize 1#usize false false⟩, afterClosure, afterScratch,
    ?_, rfl, rfl, query, truth, rfl, closureFrame, scratchFrame⟩
  have matching : Snapshot.matches positiveSnapshot Examples.reachedOwner = ok true :=
    snapshot_matches_self Examples.reachedOwner blocked positiveSnapshot positive_snapshot_actual rfl rfl
  have entries := Presentation.snapshot_entries Examples.reachedOwner positiveSnapshot snapshot_valid
  unfold rows_prepare Continuation.prepare
  rw [matching]
  simp only [bind_tc_ok, ite_true, lift, round]
  rw [show Snapshot.impl.entries positiveSnapshot = ok rows.entries from entries]
  simp only [bind_tc_ok]
  rw [rows_run]
  simp only [bind_tc_ok]
  rw [closureRun]
  simp only [bind_tc_ok, uncurry]
  rw [point_run]
  simp only [bind_tc_ok]
  rw [atom_run]
  simp only [bind_tc_ok]
  rw [subject_run]
  simp only [bind_tc_ok, intuit.frontier.FrontierQuery.impl.query, intuit.query.Query.impl.model,
    intuit.model.Model.impl.frame, intuit.frame.Frame.accessibility]
  rw [show recorded_rows.positive_target positiveSnapshot subject.query.model.frame.access =
    ok (.Ok (some 2#usize)) from positive_target_actual]
  simp only [bind_tc_ok]
  rw [show intuit.query.Model.query subject.query.model atom 2#usize = ok (.Ok targetQuery) from target_query_run]
  simp only [bind_tc_ok]
  rw [evaluated]
  simp only [bind_tc_ok, uncurry, intuit.evaluate.Judgement.is_forced, truth, ite_true]
  rfl

theorem reached_actual :
    ∃ result afterClosure afterScratch,
      rows_prepare ⟨Examples.reachedOwner⟩ positiveSnapshot closure scratch round =
        ok (.Reached result, afterClosure, afterScratch) ∧
      result.retained = ⟨Examples.reachedOwner⟩ ∧ result.snapshot = positiveSnapshot ∧
      result.target_judgement.query.world = 2#usize ∧ result.target_judgement.truth = .Forced ∧
      Runtime.value Examples.reachedOwner.source 0 = false ∧
      result.usage = Protocol.preparationUsage round 4#usize 1#usize false false ∧
      Intuit.Preserves closure afterClosure 0 9 ∧ Intuit.Preserves scratch afterScratch 0 3 ∧
      ∃ current, ∃ binding : Presentation.QueryBinding Examples.reachedOwner positiveSnapshot current,
      ∃ target : Fin current.query.model.frame.worlds.val,
        target.val = 2 ∧
        (Presentation.sourceSystem Examples.reachedOwner.source current.query.model.frame.worlds.val).Reach
          ⟨0, by simp only [binding.worlds, UScalar.ofNatCore_val_eq]; omega⟩ target ∧
        (Presentation.sourceCompletion 4 _ Examples.reached_history binding).model.Forces
          ⟨target⟩ (.atom (Presentation.atomZero binding)) := by
  obtain ⟨result, afterClosure, afterScratch, actual, retained, snapshot, query, truth, usage, frame⟩ := prepare_actual
  have world : result.target_judgement.query.world = 2#usize := by simp only [query]; rfl
  obtain ⟨_, _, _, current, binding, target, endpoint, reachable, forced⟩ :=
    Protocol.reached_from_history ⟨Examples.reachedOwner⟩ 4 _ Examples.reached_history blocked
      positiveSnapshot positive_snapshot_actual closure scratch afterClosure afterScratch round result actual
  refine ⟨result, afterClosure, afterScratch, actual, retained, snapshot,
    world, truth, by decide, usage, frame.1, frame.2, current, binding, target, ?_, reachable, forced⟩
  simpa only [world, UScalar.ofNatCore_val_eq] using endpoint

end Minerva.Verification.Intuitif.RecordedRows.Examples.Positive

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.Positive.positive_snapshot_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.Positive.positive_snapshot_actual
/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.Positive.reached_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.Positive.reached_actual

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.lengths

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.slots

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.values

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.source

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.source_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.source_valid

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.source_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.source_admitted

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.origin

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.output

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.disabled_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.disabled_read

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.disabled_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.disabled_exact

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.disabled_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.disabled_history

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.first_step_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.first_step_exact

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.first_step_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.first_step_history

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.root_end_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.root_end_exact

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.root_end_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.root_end_history

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.target_step_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.target_step_exact

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.target_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.target_history

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.positive_recorded_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.positive_recorded_prefix

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.reachedOwner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.reachedOwner

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.reached_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.reached_history

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.empty_source_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.empty_source_valid

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.empty_source_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.empty_source_admitted

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.empty_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.empty_origin

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.empty_root_end' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.empty_root_end

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.empty_end_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.empty_end_history

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.work_refusal_cannot_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.work_refusal_cannot_seal

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.only_reachable_end_needed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.only_reachable_end_needed

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.empty_snapshot_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.empty_snapshot_actual

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.complete_absence_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.complete_absence_actual

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.open_snapshot_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.open_snapshot_actual

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.open_preparation_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.open_preparation_actual

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.optimistic_end_round' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.optimistic_end_round

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.complete_absence_owned_end' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.complete_absence_owned_end

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Examples.selected_refusal_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Examples.selected_refusal_recovery
