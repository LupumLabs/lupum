import Minerva.Verification.Intuitif.RecordedRows.ClassificationTransport

/-! Actual selected Step and Disabled observations retain a historical classification. -/

namespace Minerva.Verification.Intuitif.RecordedRows.ClassificationTransportExamples

open Aeneas Aeneas.Std Result ControlFlow WP intuitif_capture recorded_rows recorded_rows_runtime
open Minerva.Verification.Intuit.ClassificationTransport

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

private def lengths : Array Std.Usize 3#usize := Array.make 3#usize [2#usize, 0#usize, 0#usize]
private def slots : Array (Option Std.Usize) 6#usize :=
  Array.make 6#usize [some 1#usize, none, none, none, none, none]
private def values : Array Bool 3#usize := Array.repeat 3#usize false
private def source : Source := ⟨lengths, slots, values⟩
private def ownerAt (count : Std.Usize) : Owner :=
  ⟨source, ⟨Array.make 3#usize [count, 0#usize, 0#usize], Array.repeat 3#usize false⟩⟩
private def optimistic : Plan := ⟨Array.repeat 3#usize true, Array.repeat 3#usize true⟩
private def rootOnly : Array Bool 3#usize := Array.make 3#usize [true, false, false]
private def rootAndTarget : Array Bool 3#usize := Array.make 3#usize [true, true, false]
private def snapshotAt (count : Std.Usize) : Snapshot :=
  ⟨source, (ownerAt count).«record», optimistic,
    Array.repeat 3#usize ⟨count, false⟩,
    if count = 0#usize then Array.repeat 6#usize none else slots,
    count, values, Array.make 1#usize [.Atom 0#usize],
    if count = 0#usize then rootOnly else rootAndTarget,
    if count = 0#usize then Array.repeat 3#usize ⟨0#usize, 0#usize⟩
      else Array.make 3#usize [⟨0#usize, 0#usize⟩, ⟨1#usize, 1#usize⟩, ⟨0#usize, 0#usize⟩],
    if count = 0#usize then Array.repeat 3#usize ⟨0#usize, 0#usize⟩
      else Array.make 3#usize [⟨0#usize, count⟩, ⟨1#usize, 0#usize⟩, ⟨0#usize, 0#usize⟩],
    if count = 0#usize then Array.make 3#usize [true, false, false]
      else Array.make 3#usize [true, true, false],
    if count = 0#usize then 1#usize else 2#usize⟩

private def limits : intuit.error.Limits := ⟨3#usize, 1#usize, 1#usize, 9#usize, 128#usize⟩
private def round : RoundLimits :=
  ⟨limits, limits, limits, ⟨3#usize, 3#usize⟩, { limits with work := 8#usize }, 27#usize⟩
private def closure : Slice Bool := ⟨List.replicate 10 false, by scalar_tac⟩
private def scratch : Slice Bool := ⟨List.replicate 4 true, by scalar_tac⟩
private def output : Slice Observation := ⟨[.End, .End], by scalar_tac⟩
private def stepOutput : Slice Observation := ⟨[.Step 1#usize, .End], by scalar_tac⟩
private def disabledOutput : Slice Observation := ⟨[.Disabled, .End], by scalar_tac⟩
private def stepReceipt : Receipt :=
  ⟨source, ⟨0#usize, 0#usize⟩, .Step 1#usize, (ownerAt 0#usize).«record», (ownerAt 1#usize).«record»⟩
private def disabledReceipt : Receipt :=
  ⟨source, ⟨0#usize, 1#usize⟩, .Disabled, (ownerAt 1#usize).«record», (ownerAt 2#usize).«record»⟩

private theorem source_valid : Runtime.SourceValid source := by
  intro world inside
  have worlds : world = 0 ∨ world = 1 ∨ world = 2 := by omega
  rcases worlds with rfl | rfl | rfl
  · change 2 ≤ 2 ∧ ∀ index, index < 2 → Runtime.SlotValid source 0 index
    refine ⟨by omega, ?_⟩
    intro index bound
    have positions : index = 0 ∨ index = 1 := by omega
    rcases positions with rfl | rfl <;>
      simp [Runtime.SlotValid, Runtime.slot, Runtime.value, source, slots, values, Array.repeat, Array.make]
  · change 0 ≤ 2 ∧ ∀ index, index < 0 → Runtime.SlotValid source 1 index
    simp
  · change 0 ≤ 2 ∧ ∀ index, index < 0 → Runtime.SlotValid source 2 index
    simp

private theorem source_admitted : rows_source lengths slots values = ok (.Ok source) := by
  obtain ⟨answer, run, checked⟩ := Runtime.source_new lengths slots values
  cases answer with
  | Err error => exact False.elim (checked source_valid)
  | Ok admitted => simpa only [checked.1, source] using run

private theorem initial_history : Runtime.History (ownerAt 0#usize) 0 [] := by
  have started := Runtime.History.start lengths slots values source (Runtime.initial source)
    source_admitted (Runtime.owner_new source)
  simpa [ownerAt, Runtime.initial, Array.make, Array.repeat] using started

private theorem step_exact : rows_owner_inspect (ownerAt 0#usize) ⟨0#usize, 0#usize⟩ output 1#usize =
    ok (.Observed (ownerAt 1#usize) stepReceipt, stepOutput) := by
  have eligible : Runtime.Eligible (ownerAt 0#usize) ⟨0#usize, 0#usize⟩ := by
    simp [Runtime.Eligible, ownerAt, Runtime.exhausted, Array.make, Array.repeat]
  obtain ⟨next, increment, run⟩ := Runtime.inspect_slot (ownerAt 0#usize)
    (Runtime.history_valid _ _ _ initial_history) ⟨0#usize, 0#usize⟩ output 1#usize
    eligible (by decide) (by decide) (by decide)
  have same : next = 1#usize := UScalar.eq_of_val_eq (by simpa using increment)
  subst next
  simpa [ownerAt, stepReceipt, stepOutput, Runtime.advance, Runtime.slot, Runtime.slotObservation,
    source, slots, output, Array.repeat, Array.make, Aeneas.Std.Array.set, Slice.setAtNat] using run

private theorem step_history : Runtime.History (ownerAt 1#usize) 1 [stepReceipt] :=
  .observed initial_history step_exact

private theorem disabled_exact : rows_owner_inspect (ownerAt 1#usize) ⟨0#usize, 1#usize⟩ stepOutput 1#usize =
    ok (.Observed (ownerAt 2#usize) disabledReceipt, disabledOutput) := by
  have eligible : Runtime.Eligible (ownerAt 1#usize) ⟨0#usize, 1#usize⟩ := by
    simp [Runtime.Eligible, ownerAt, Runtime.exhausted, Array.make, Array.repeat]
  obtain ⟨next, increment, run⟩ := Runtime.inspect_slot (ownerAt 1#usize)
    (Runtime.history_valid _ _ _ step_history) ⟨0#usize, 1#usize⟩ stepOutput 1#usize
    eligible (by decide) (by decide) (by decide)
  have same : next = 2#usize := UScalar.eq_of_val_eq (by simpa using increment)
  subst next
  simpa [ownerAt, disabledReceipt, disabledOutput, stepOutput, Runtime.advance, Runtime.slot,
    Runtime.slotObservation, source, slots, Array.repeat, Array.make, Aeneas.Std.Array.set,
    Slice.setAtNat] using run

private theorem disabled_history : Runtime.History (ownerAt 2#usize) 2 [disabledReceipt, stepReceipt] :=
  .observed step_history disabled_exact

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

private theorem usize_add_zero (value : Std.Usize) : (value + 0#usize) = ok value := by
  obtain ⟨next, run, equation⟩ := spec_imp_exists
    (Usize.add_spec (x := value) (y := 0#usize) (by scalar_tac))
  have same : next = value := UScalar.eq_of_val_eq (by simpa using equation)
  simpa only [same] using run

private theorem usize_zero_add (value : Std.Usize) : (0#usize + value) = ok value := by
  obtain ⟨next, run, equation⟩ := spec_imp_exists
    (Usize.add_spec (x := 0#usize) (y := value) (by scalar_tac))
  have same : next = value := UScalar.eq_of_val_eq (by simpa using equation)
  simpa only [same] using run

private theorem twice0 : (0#usize * 2#usize) = ok 0#usize := by
  obtain ⟨next, run, equation⟩ := spec_imp_exists
    (Usize.mul_spec (x := 0#usize) (y := 2#usize) (by scalar_tac))
  have same : next = 0#usize := UScalar.eq_of_val_eq (by simpa using equation)
  simpa only [same] using run

private theorem twice1 : (1#usize * 2#usize) = ok 2#usize := by
  obtain ⟨next, run, equation⟩ := spec_imp_exists
    (Usize.mul_spec (x := 1#usize) (y := 2#usize) (by scalar_tac))
  have same : next = 2#usize := UScalar.eq_of_val_eq (by simpa using equation)
  simpa only [same] using run

private theorem twice2 : (2#usize * 2#usize) = ok 4#usize := by
  obtain ⟨next, run, equation⟩ := spec_imp_exists
    (Usize.mul_spec (x := 2#usize) (y := 2#usize) (by scalar_tac))
  have same : next = 4#usize := UScalar.eq_of_val_eq (by simpa using equation)
  simpa only [same] using run
attribute [local simp] usize_add_zero usize_zero_add twice0 twice1 twice2

private theorem snapshot_actual (count : Std.Usize)
    (bounded : count = 0#usize ∨ count = 1#usize ∨ count = 2#usize) :
    rows_snapshot ⟨ownerAt count⟩ optimistic = ok (snapshotAt count) := by
  rcases bounded with rfl | rfl | rfl
  all_goals
    simp [rows_snapshot, Continuation.snapshot, Snapshot.new, Snapshot.new_loop,
        Snapshot.new_loop.body, Snapshot.append_row, Snapshot.append_row_loop,
        Snapshot.append_row_loop.body, recorded_rows.recorded_reachable,
        recorded_rows.recorded_reachable_loop, recorded_rows.recorded_reachable_loop.body,
        recorded_rows.relax, recorded_rows.relax_loop, recorded_rows.relax_loop.body,
        recorded_rows.relax_row, recorded_rows.relax_row_loop, recorded_rows.relax_row_loop.body,
        recorded_rows.relax_entry, Owner.impl.source, Owner.impl.record, Source.impl.values,
        Source.impl.slots, Record.impl.cursors, Record.impl.exhausted,
        WORLDS, SLOTS_PER_ROW, ownerAt, source, lengths, slots, values, optimistic,
        snapshotAt, rootOnly, rootAndTarget, Array.make, Array.repeat, Aeneas.Std.Array.index_usize,
        Aeneas.Std.Array.index_mut_usize, Aeneas.Std.Array.update, Aeneas.Std.Array.set]
    repeat' (rw [loop]; simp)

private theorem owner_valid (count : Std.Usize)
    (bounded : count = 0#usize ∨ count = 1#usize ∨ count = 2#usize) : Runtime.OwnerValid (ownerAt count) := by
  rcases bounded with rfl | rfl | rfl
  · exact Runtime.history_valid _ _ _ initial_history
  · exact Runtime.history_valid _ _ _ step_history
  · exact Runtime.history_valid _ _ _ disabled_history

private theorem snapshot_valid (count : Std.Usize)
    (bounded : count = 0#usize ∨ count = 1#usize ∨ count = 2#usize) :
    Presentation.SnapshotValid (ownerAt count) (snapshotAt count) :=
  (Presentation.snapshot_valid_of_new _ (owner_valid count bounded) optimistic _
    (snapshot_actual count bounded)).1

private def atom : intuit.formula.Formula := ⟨1#usize, ⟨[.Atom 0#usize], by scalar_tac⟩⟩
private def rowsAt (count : Std.Usize) : intuit.rows.Rows := Presentation.rowsData (snapshotAt count)
private def identityAccess : Slice Bool :=
  ⟨[true, false, false, false, true, false, false, false, true], by scalar_tac⟩
private def stepAccess : Slice Bool :=
  ⟨[true, true, false, false, true, false, false, false, true], by scalar_tac⟩
private def accessAt (count : Std.Usize) : Slice Bool :=
  if count = 0#usize then identityAccess else stepAccess
private def reachabilityAt (count : Std.Usize) : intuit.reachability.Reachability :=
  ⟨rowsAt count, ⟨3#usize, accessAt count⟩⟩
private def pointAt (count : Std.Usize) : intuit.presentation.Presentation :=
  ⟨reachabilityAt count, 1#usize, Array.to_slice values⟩
private def subjectAt (count : Std.Usize) : intuit.frontier.FrontierQuery :=
  ⟨pointAt count, ⟨Intuit.Presentation.rawModel (pointAt count), atom, 0#usize, 3#usize⟩⟩
private def catalogAt (count : Std.Usize) : intuitif.catalog.Catalog :=
  ⟨subjectAt count, Presentation.prefixSlice (snapshotAt count).probes (snapshotAt count).offer_count,
    Presentation.prefixSlice (snapshotAt count).profiles (snapshotAt count).offer_count⟩
private def preparedAt (count : Std.Usize) (judgement : intuit.evaluate.Judgement) : Prepared :=
  ⟨⟨ownerAt count⟩, snapshotAt count, judgement,
    Protocol.preparationUsage round 4#usize 1#usize true true,
    ⟨catalogAt count, round.checker, round.search_work, ⟨0#usize, 0#usize⟩⟩⟩
private def pendingAt (count : Std.Usize) (judgement : intuit.evaluate.Judgement)
    (selected : intuitif.select.Selection) : Pending :=
  ⟨⟨ownerAt count⟩, snapshotAt count, judgement,
    Protocol.preparationUsage round 4#usize 1#usize true true, selected, ⟨0#usize, count⟩⟩

private theorem atom_valid : Intuit.Formula.Valid atom.atoms.val atom.nodes := by
  intro index
  fin_cases index
  simp [atom, Intuit.Formula.NodeValid]

private theorem atom_run (count : Std.Usize) :
    intuit.formula.Formula.new 1#usize (Array.to_slice (snapshotAt count).nodes) limits = ok (.Ok atom) := by
  apply (Intuit.Formula.new_eq_ok_iff _ _ _ _).mpr
  exact ⟨rfl, by decide, by change 1 ≤ limits.nodes.val; decide,
    by change 1 ≠ 0; decide, atom_valid, by change 1 ≤ limits.work.val; decide⟩

private theorem rows_valid (count : Std.Usize)
    (bounded : count = 0#usize ∨ count = 1#usize ∨ count = 2#usize) : Intuit.Rows.Valid (rowsAt count) :=
  Presentation.rows_valid _ _ (snapshot_valid count bounded)

private theorem rows_run (count : Std.Usize)
    (bounded : count = 0#usize ∨ count = 1#usize ∨ count = 2#usize) :
    intuit.rows.Rows.new (Array.to_slice (snapshotAt count).prefixes) (rowsAt count).entries limits =
      ok (.Ok (rowsAt count)) := by
  apply (Intuit.Rows.new_eq_ok_iff _ _ _ _).mpr
  refine ⟨rfl, by change 3 ≤ limits.worlds.val; decide, ?_, rows_valid count bounded, ?_⟩
  · rcases bounded with rfl | rfl | rfl <;> decide
  · rcases bounded with rfl | rfl | rfl <;> decide

private theorem built (count : Std.Usize)
    (bounded : count = 0#usize ∨ count = 1#usize ∨ count = 2#usize) :
    Intuit.Reachability.Construction.Built (rowsAt count) (rows_valid count bounded)
      (accessAt count) (reachabilityAt count) := by
  refine ⟨rfl, rfl, by rcases bounded with rfl | rfl | rfl <;> rfl,
    by rcases bounded with rfl | rfl | rfl <;> rfl, ?_⟩
  intro source target
  rcases bounded with rfl | rfl | rfl <;>
    fin_cases source <;> fin_cases target <;> decide

private theorem model_valid (count : Std.Usize)
    (bounded : count = 0#usize ∨ count = 1#usize ∨ count = 2#usize) :
    Intuit.Model.Valid (subjectAt count).query.model := by
  refine ⟨(built count bounded).frame_valid, rfl, ?_⟩
  intro source sourceBound target targetBound atomIndex atomBound
  have atomZero : atomIndex = 0 := by change atomIndex < 1 at atomBound; omega
  have sourceCases : source = 0 ∨ source = 1 ∨ source = 2 := by change source < 3 at sourceBound; omega
  have targetCases : target = 0 ∨ target = 1 ∨ target = 2 := by change target < 3 at targetBound; omega
  subst atomIndex
  rcases sourceCases with rfl | rfl | rfl <;> rcases targetCases with rfl | rfl | rfl <;>
    simp [Intuit.Model.PersistentAt, subjectAt, pointAt, Intuit.Presentation.rawModel,
      Intuit.Model.value, values, Array.to_slice, Array.repeat]

private theorem point_valid (count : Std.Usize)
    (bounded : count = 0#usize ∨ count = 1#usize ∨ count = 2#usize) :
    Intuit.Presentation.Valid (pointAt count) :=
  ⟨rows_valid count bounded, built count bounded, model_valid count bounded⟩

private theorem reachability_run (count : Std.Usize)
    (bounded : count = 0#usize ∨ count = 1#usize ∨ count = 2#usize) :
    ∃ after, intuit.reachability.Rows.reachability (rowsAt count) closure limits =
      ok (.Ok (reachabilityAt count), after) ∧ Intuit.Preserves closure after 0 9 := by
  have ready : Intuit.Reachability.Construction.Ready (rowsAt count) closure limits := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      rcases bounded with rfl | rfl | rfl <;> decide
  obtain ⟨⟨answer, after⟩, actual, checked⟩ :=
    Intuit.Reachability.Construction.construct (rowsAt count) (rows_valid count bounded) closure limits
  cases answer with
  | Err error => exact False.elim (checked.2.2.1 ready)
  | Ok returned =>
    have returnedBuilt := checked.2.2.2
    have shape : returned.frame.access.val.length = 9 := by
      simpa [rowsAt, Presentation.rowsData, snapshotAt, Array.to_slice, Array.repeat] using returnedBuilt.shape
    have access : returned.frame.access = accessAt count := by
      apply Subtype.ext
      apply List.ext_getElem
      · rcases bounded with rfl | rfl | rfl <;>
          simpa [accessAt, identityAccess, stepAccess] using shape
      · intro index inside expectedInside
        have indexBound : index < 9 := by rw [shape] at inside; exact inside
        let source : Fin (rowsAt count).prefixes.val.length := ⟨index / 3, by change index / 3 < 3; omega⟩
        let target : Fin (rowsAt count).prefixes.val.length := ⟨index % 3, by change index % 3 < 3; omega⟩
        have content := (returnedBuilt.content source target).trans ((built count bounded).content source target).symm
        have address : index / 3 * 3 + index % 3 = index := by omega
        change returned.frame.access.val.getD (index / 3 * 3 + index % 3) false =
          (accessAt count).val.getD (index / 3 * 3 + index % 3) false at content
        rw [address] at content
        simpa only [List.getD, List.getElem?_eq_getElem inside, List.getElem?_eq_getElem expectedInside,
          Option.getD_some] using content
    have same : returned = reachabilityAt count := by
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

private theorem point_run (count : Std.Usize)
    (bounded : count = 0#usize ∨ count = 1#usize ∨ count = 2#usize) :
    intuit.presentation.Reachability.with_valuation (reachabilityAt count) 1#usize
      (Array.to_slice (snapshotAt count).values) limits = ok (.Ok (pointAt count)) := by
  have ready : Intuit.Model.Ready (reachabilityAt count).frame 1#usize (Array.to_slice values) limits :=
    ⟨by change 3 ≤ limits.worlds.val; decide, by rcases bounded with rfl | rfl | rfl <;> decide,
      by decide, by change 3 * 1 ≤ limits.cells.val; decide, model_valid count bounded,
      by change 21 ≤ limits.work.val; decide⟩
  obtain ⟨answer, actual, checked⟩ := Intuit.Presentation.construct (reachabilityAt count)
    (rows_valid count bounded) (built count bounded) 1#usize (Array.to_slice values) limits
  cases answer with
  | Err error => exact False.elim (checked ready)
  | Ok returned => simpa only [checked.1, pointAt, snapshotAt] using actual

private theorem subject_run (count : Std.Usize) :
    intuit.frontier.Presentation.frontier_query (pointAt count) atom 0#usize = ok (.Ok (subjectAt count)) := by
  have query : intuit.query.Model.query (Intuit.Presentation.rawModel (pointAt count)) atom 0#usize =
      ok (.Ok (subjectAt count).query) := by
    apply (Intuit.Query.new_eq_ok_iff _ _ _ _).mpr
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, by change 0 < 3; decide,
      by change 3 ≤ core.num.Usize.MAX.val; scalar_tac⟩
  rw [intuit.frontier.Presentation.frontier_query, intuit.presentation.Presentation.model]
  simp only [intuit.reachability.Reachability.impl.frame, bind_tc_ok, query]
  rfl

private theorem subject_valid (count : Std.Usize)
    (bounded : count = 0#usize ∨ count = 1#usize ∨ count = 2#usize) :
    Intuit.Frontier.Query.Valid (subjectAt count) :=
  (Intuit.Frontier.Query.valid_of_construction (pointAt count) (point_valid count bounded)
    atom atom_valid (by decide) 0#usize (subjectAt count) (subject_run count)).2.2

private theorem positive_none (count : Std.Usize)
    (bounded : count = 0#usize ∨ count = 1#usize ∨ count = 2#usize) :
    recorded_rows.positive_target (snapshotAt count) (accessAt count) = ok (.Ok none) := by
  have capacity : 3 ≤ (accessAt count).val.length := by rcases bounded with rfl | rfl | rfl <;> decide
  obtain ⟨answer, run, checked⟩ := Protocol.positive_target_run (snapshotAt count) (accessAt count) capacity
  have agreement : Protocol.agreesThrough (snapshotAt count) (accessAt count) 3 := by
    intro index inside
    have cases : index = 0 ∨ index = 1 ∨ index = 2 := by omega
    rcases bounded with rfl | rfl | rfl <;> rcases cases with rfl | rfl | rfl <;> rfl
  have noPositive : ∀ index, index < 3 → ¬Protocol.positive (snapshotAt count) (accessAt count) index := by
    intro index inside
    have cases : index = 0 ∨ index = 1 ∨ index = 2 := by omega
    rcases cases with rfl | rfl | rfl <;>
      simp [Protocol.positive, snapshotAt, values, Array.repeat]
  cases answer with
  | Err error => exact False.elim (checked.2.choose_spec.2 (agreement _ checked.2.choose_spec.1))
  | Ok selected =>
    cases selected with
    | none => exact run
    | some target => exact False.elim (noPositive target.val checked.2.1 checked.2.2.1)

private theorem evaluation (count : Std.Usize)
    (bounded : count = 0#usize ∨ count = 1#usize ∨ count = 2#usize)
    (before : Slice Bool) (space : 3 ≤ before.val.length) :
    ∃ judgement after, intuit.evaluate.Query.evaluate (subjectAt count).query before limits =
      ok (.Ok judgement, after) ∧ judgement.query = (subjectAt count).query ∧
      judgement.truth = .NegationForced ∧ judgement.work = 7#usize ∧ Intuit.Preserves before after 0 3 := by
  have capacity : Intuit.Evaluation.Capacity (subjectAt count).query before limits :=
    ⟨by change 3 ≤ limits.worlds.val; decide, by change 1 ≤ limits.atoms.val; decide,
      by change 1 ≤ limits.nodes.val; decide, by rcases bounded with rfl | rfl | rfl <;> decide,
      by change 3 ≤ limits.cells.val; decide, by change 3 ≤ limits.cells.val; decide, space⟩
  have cost : Intuit.Evaluation.work (subjectAt count).query (model_valid count bounded)
      (subject_valid count bounded).query = 7 := by rcases bounded with rfl | rfl | rfl <;> decide
  have enough : Intuit.Evaluation.work (subjectAt count).query (model_valid count bounded)
      (subject_valid count bounded).query ≤ limits.work.val := by rw [cost]; decide
  obtain ⟨⟨answer, after⟩, actual, frame, checked⟩ := Intuit.Evaluation.run (subjectAt count).query
    (model_valid count bounded) (subject_valid count bounded).query before limits capacity
  cases answer with
  | Err error => exact False.elim (Nat.not_lt_of_ge enough checked.2)
  | Ok judgement =>
    have negative := (Intuit.Model.semantic _ (model_valid count bounded)).evaluate_iff_forces
      (Intuit.Evaluation.rootFormula (subject_valid count bounded).query.subject).neg ⟨0, by change 0 < 3; decide⟩
    have positive := (Intuit.Model.semantic _ (model_valid count bounded)).evaluate_iff_forces
      (Intuit.Evaluation.rootFormula (subject_valid count bounded).query.subject) ⟨0, by change 0 < 3; decide⟩
    have negativeValue : (Intuit.Model.semantic _ (model_valid count bounded)).evaluate
        (Intuit.Evaluation.rootFormula (subject_valid count bounded).query.subject).neg ⟨0, by change 0 < 3; decide⟩ = true := by
      rcases bounded with rfl | rfl | rfl <;> decide
    have positiveValue : (Intuit.Model.semantic _ (model_valid count bounded)).evaluate
        (Intuit.Evaluation.rootFormula (subject_valid count bounded).query.subject) ⟨0, by change 0 < 3; decide⟩ = false := by
      rcases bounded with rfl | rfl | rfl <;> decide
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
    have work : judgement.work = 7#usize := UScalar.eq_of_val_eq (by simpa [cost] using checked.2.1)
    exact ⟨judgement, after, actual, checked.1, truth, work, frame⟩

private theorem cone_none (count : Std.Usize)
    (bounded : count = 0#usize ∨ count = 1#usize ∨ count = 2#usize) :
    intuit.reachability.Reachability.closed_cone (reachabilityAt count) 0#usize limits = ok (.Ok none) := by
  have ready : Intuit.Reachability.Ready (reachabilityAt count) 0#usize limits :=
    ⟨by change 0 < 3; decide, by change 3 ≤ limits.worlds.val; decide,
      by rcases bounded with rfl | rfl | rfl <;> decide,
      by rcases bounded with rfl | rfl | rfl <;> decide,
      by change 3 ≤ limits.work.val; decide⟩
  have notClosed : ¬Intuit.Reachability.Closed (reachabilityAt count) 0 := by
    intro closed
    have self := closed 0 (by change 0 < 3; decide) (by rcases bounded with rfl | rfl | rfl <;> rfl)
    cases self
  obtain ⟨answer, run, checked⟩ := Intuit.Reachability.closed_cone (reachabilityAt count)
    ⟨rfl, by rcases bounded with rfl | rfl | rfl <;> rfl⟩ 0#usize limits
  cases answer with
  | Err error => exact False.elim (checked ready)
  | Ok cone =>
    cases cone with
    | none => exact run
    | some current => exact False.elim (notClosed checked.2.2.2)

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

private theorem matches_self (count : Std.Usize)
    (bounded : count = 0#usize ∨ count = 1#usize ∨ count = 2#usize) :
    Snapshot.matches (snapshotAt count) (ownerAt count) = ok true := by
  obtain ⟨sameSource, sourceRun, checked⟩ := Presentation.source_agrees source source
  have accepted : sameSource = true := checked.mpr rfl
  have expected : Snapshot.new (ownerAt count) (snapshotAt count).plan = ok (snapshotAt count) :=
    snapshot_actual count bounded
  rw [Snapshot.matches, expected]
  simp only [show (snapshotAt count).source = source from rfl, sourceRun, accepted, record_self,
    bind_tc_ok, ite_true, bne_self_eq_false, Bool.false_eq_true, ite_false,
    show (snapshotAt count).nodes = Array.make 1#usize [.Atom 0#usize] from rfl,
    Array.make, headers_self, entries_self]
  rfl

private theorem catalog_valid (count : Std.Usize) (bounded : count = 0#usize ∨ count = 1#usize) :
    Admission.Valid (catalogAt count) := by
  intro index
  rcases bounded with rfl | rfl <;> fin_cases index <;>
    simp [Admission.HeaderValid, catalogAt, subjectAt, pointAt, reachabilityAt, atom,
      Presentation.prefixSlice, snapshotAt, Array.repeat, Array.make, Slice.len]

private theorem catalog_run (count : Std.Usize) (bounded : count = 0#usize ∨ count = 1#usize) :
    intuitif.catalog.Catalog.new (subjectAt count)
      (Presentation.prefixSlice (snapshotAt count).probes (snapshotAt count).offer_count)
      (Presentation.prefixSlice (snapshotAt count).profiles (snapshotAt count).offer_count)
      round.admission = ok (.Ok (catalogAt count)) := by
  obtain ⟨answer, run, checked⟩ := Admission.run (subjectAt count)
    (Presentation.prefixSlice (snapshotAt count).probes (snapshotAt count).offer_count)
    (Presentation.prefixSlice (snapshotAt count).profiles (snapshotAt count).offer_count) round.admission
  change intuitif.catalog.Catalog.new _ _ _ _ = _ at run
  cases answer with
  | Err error =>
    exact False.elim (checked ⟨by rcases bounded with rfl | rfl <;> decide,
      by rcases bounded with rfl | rfl <;> decide, catalog_valid count bounded⟩)
  | Ok admitted => simpa only [checked.1, catalogAt] using run

private theorem preparation_actual (count : Std.Usize) (bounded : count = 0#usize ∨ count = 1#usize)
    (before : Slice Bool) (space : 3 ≤ before.val.length) :
    ∃ judgement afterClosure afterScratch,
      rows_prepare ⟨ownerAt count⟩ (snapshotAt count) closure before round =
        ok (.Ready (preparedAt count judgement), afterClosure, afterScratch) ∧
      judgement.query = (subjectAt count).query ∧ judgement.truth = .NegationForced ∧
      judgement.work = 7#usize ∧ Protocol.PreparedValid (preparedAt count judgement) ∧
      Protocol.EvaluationContact (ownerAt count) (snapshotAt count) afterClosure before afterScratch
        limits judgement ∧ Intuit.Preserves before afterScratch 0 3 := by
  have full : count = 0#usize ∨ count = 1#usize ∨ count = 2#usize := by tauto
  obtain ⟨afterClosure, closureRun, _⟩ := reachability_run count full
  obtain ⟨judgement, afterScratch, evaluated, query, truth, work, scratchFrame⟩ := evaluation count full before space
  have entries := Presentation.snapshot_entries _ _ (snapshot_valid count full)
  have probes := Presentation.snapshot_probes _ _ (snapshot_valid count full)
  have profiles := Presentation.snapshot_profiles _ _ (snapshot_valid count full)
  have executed : rows_prepare ⟨ownerAt count⟩ (snapshotAt count) closure before round =
      ok (.Ready (preparedAt count judgement), afterClosure, afterScratch) := by
    unfold rows_prepare Continuation.prepare
    rw [matches_self count full]
    simp only [bind_tc_ok, ite_true, lift, round]
    rw [show Snapshot.impl.entries (snapshotAt count) = ok (rowsAt count).entries from entries]
    simp only [bind_tc_ok]
    rw [rows_run count full]
    simp only [bind_tc_ok]
    rw [closureRun]
    simp only [bind_tc_ok, uncurry]
    rw [point_run count full]
    simp only [bind_tc_ok]
    rw [atom_run count]
    simp only [bind_tc_ok]
    rw [subject_run count]
    simp only [bind_tc_ok, intuit.frontier.FrontierQuery.impl.query, intuit.query.Query.impl.model,
      intuit.model.Model.impl.frame, intuit.frame.Frame.accessibility]
    rw [show recorded_rows.positive_target (snapshotAt count) (subjectAt count).query.model.frame.access =
      ok (.Ok none) from positive_none count full]
    simp only [bind_tc_ok]
    rw [evaluated]
    simp only [bind_tc_ok, uncurry, intuit.frontier.FrontierQuery.impl.observation,
      intuit.presentation.Presentation.impl.reachability]
    rw [show intuit.reachability.Reachability.closed_cone (subjectAt count).observation.reachability 0#usize limits =
      ok (.Ok none) from cone_none count full]
    simp only [bind_tc_ok, show (snapshotAt count).offer_count ≠ 0#usize from
      by rcases bounded with rfl | rfl <;> decide, ite_false]
    rw [show Snapshot.impl.probes (snapshotAt count) =
      ok (Presentation.prefixSlice (snapshotAt count).probes (snapshotAt count).offer_count) from probes,
      show Snapshot.impl.profiles (snapshotAt count) =
      ok (Presentation.prefixSlice (snapshotAt count).profiles (snapshotAt count).offer_count) from profiles]
    simp only [bind_tc_ok]
    rw [show intuitif.catalog.Catalog.new (subjectAt count)
      (Presentation.prefixSlice (snapshotAt count).probes (snapshotAt count).offer_count)
      (Presentation.prefixSlice (snapshotAt count).profiles (snapshotAt count).offer_count)
      ⟨3#usize, 3#usize⟩ = ok (.Ok (catalogAt count)) from catalog_run count bounded]
    rfl
  have derived := Protocol.prepare_checked ⟨ownerAt count⟩ (owner_valid count full) (ownerAt count)
    (snapshotAt count) (snapshot_valid count full) closure before afterClosure afterScratch round _ executed
  exact ⟨judgement, afterClosure, afterScratch, executed, query, truth, work, derived.2.2.2.2.1,
    derived.2.2.2.2.2.1, scratchFrame⟩

private def proposedTrue : Slice Bool := ⟨[true], by scalar_tac⟩

private theorem profile_first (count : Std.Usize) (bounded : count = 0#usize ∨ count = 1#usize) :
    Selection.ProfileAt (catalogAt count) 0 proposedTrue := by
  rcases bounded with rfl | rfl <;> rfl

private theorem checker_ready (count : Std.Usize) (bounded : count = 0#usize ∨ count = 1#usize)
    (before : Slice Bool) (space : 1 ≤ before.val.length) :
    Intuit.Frontier.Check.Ready (subjectAt count) 0#usize proposedTrue before round.checker := by
  let input : Intuit.Frontier.Classical.Input atom proposedTrue := ⟨atom_valid, by decide, rfl⟩
  refine ⟨⟨by change 3 ≤ round.checker.worlds.val; decide,
      by change 1 ≤ round.checker.atoms.val; decide, by change 1 ≤ round.checker.nodes.val; decide,
      by rcases bounded with rfl | rfl <;> decide, by change 3 ≤ round.checker.cells.val; decide,
      by rcases bounded with rfl | rfl <;> decide, by change 1 ≤ round.checker.cells.val; decide,
      by change 1 ≤ before.val.length; exact space⟩,
    input, by change 0 < 3; decide, ?_,
    by rcases bounded with rfl | rfl <;> decide,
    by rcases bounded with rfl | rfl <;> decide⟩
  refine ⟨by rcases bounded with rfl | rfl <;> rfl, ?_, ?_⟩
  · intro atomIndex inside
    have zero : atomIndex = 0 := by change atomIndex < 1 at inside; omega
    subst atomIndex
    rcases bounded with rfl | rfl <;>
      simp [Intuit.Frontier.Scan.AtomAt, Intuit.Frontier.CheckedProfile.pending, subjectAt,
        pointAt, reachabilityAt, rowsAt, Presentation.rowsData, snapshotAt, Array.repeat,
        Array.to_slice, Intuit.Rows.header, Intuit.Model.value, values, Array.make]
  · intro impossible
    cases impossible

private theorem candidate_first (count : Std.Usize) (bounded : count = 0#usize ∨ count = 1#usize) :
    Selection.CandidateAt (catalogAt count) 0 := by
  have ready := checker_ready count bounded scratch (by decide)
  have first : (Selection.entry (catalogAt count) 0).source = 0#usize := by
    rcases bounded with rfl | rfl <;> rfl
  refine ⟨proposedTrue, profile_first count bounded, ?_⟩
  rw [first]
  exact ⟨ready.2.choose, ready.2.choose_spec.1,
    ready.2.choose_spec.2.1, ready.2.choose_spec.2.2.1⟩

private theorem contact_success (count : Std.Usize) (bounded : count = 0#usize ∨ count = 1#usize)
    (judgement : intuit.evaluate.Judgement) (before after : Slice Bool) (space : 1 ≤ before.val.length)
    (answer : core.result.Result (Option intuit.frontier.FrontierWitness) intuit.error.Error)
    (contact : Selection.Contact (preparedAt count judgement).search before after answer) :
    ∃ witness, answer = .Ok (some witness) := by
  obtain ⟨offered, profile, checked⟩ := contact
  have same : offered = proposedTrue := Subtype.ext (profile.trans (profile_first count bounded).symm)
  subst offered
  have first : (Selection.entry (catalogAt count) 0).source = 0#usize := by
    rcases bounded with rfl | rfl <;> rfl
  change intuit.frontier.FrontierQuery.check (subjectAt count)
    (Selection.entry (catalogAt count) 0).source proposedTrue before round.checker = ok (answer, after) at checked
  rw [first] at checked
  have full : count = 0#usize ∨ count = 1#usize ∨ count = 2#usize := by tauto
  obtain ⟨witness, updated, success⟩ :=
    (Intuit.Frontier.Check.accepts_iff (subjectAt count) (subject_valid count full) 0#usize
      proposedTrue before round.checker).mpr (checker_ready count bounded before space)
  have equal := Result.ok.inj (checked.symm.trans success)
  exact ⟨witness, congrArg Prod.fst equal⟩

private theorem search_selected (count : Std.Usize) (bounded : count = 0#usize ∨ count = 1#usize)
    (judgement : intuit.evaluate.Judgement) (valid : Protocol.PreparedValid (preparedAt count judgement))
    (before : Slice Bool) (space : 1 ≤ before.val.length) :
    ∃ selected after, intuitif_capture.step (preparedAt count judgement).search before =
      ok (.Ok (.Selected selected), after) ∧ selected.index = 0#usize := by
  obtain ⟨⟨answer, after⟩, run, frame, checked⟩ := Selection.step_run (preparedAt count judgement).search valid.search before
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
      obtain ⟨witness, same⟩ := contact_success count bounded judgement before after space (.Err error) checked.2.2
      cases same
  | Ok outcome =>
    cases outcome with
    | Continue next =>
      obtain ⟨witness, same⟩ := contact_success count bounded judgement before after space (.Ok none)
        checked.2.2.2.2.2.2
      cases same
    | NoMatch usage =>
      have impossible := checked.2.2.1 0 (by
        change 0 < (catalogAt count).probes.val.length
        rcases bounded with rfl | rfl <;> decide)
      exact False.elim (impossible (candidate_first count bounded))
    | Selected selected => exact ⟨selected, after, run, checked.2.1⟩

private theorem selected_step (count : Std.Usize) (bounded : count = 0#usize ∨ count = 1#usize)
    (judgement : intuit.evaluate.Judgement) (valid : Protocol.PreparedValid (preparedAt count judgement))
    (before : Slice Bool) (space : 1 ≤ before.val.length) :
    ∃ selected after, rows_step (preparedAt count judgement) before =
      ok (.Selected (pendingAt count judgement selected), after) ∧
      Protocol.PendingValid (pendingAt count judgement selected) ∧ Intuit.Preserves before after 0 1 := by
  obtain ⟨selected, after, selectedCall, index⟩ := search_selected count bounded judgement valid before space
  have actual : rows_step (preparedAt count judgement) before =
      ok (.Selected (pendingAt count judgement selected), after) := by
    unfold rows_step Prepared.step
    rw [show intuitif.select.Search.step (preparedAt count judgement).search before =
      ok (.Ok (.Selected selected), after) from selectedCall]
    simp only [bind_tc_ok, uncurry, intuitif.select.Selection.impl.index, index]
    rcases bounded with rfl | rfl <;>
      simp [preparedAt, pendingAt, snapshotAt, Array.make, Array.repeat, Aeneas.Std.Array.index_usize]
  have facts := Protocol.probe_checked (preparedAt count judgement) valid before after _ actual
  exact ⟨selected, after, actual, facts.2.2.2.2.2.1, facts.1⟩

private def historyAt (count : Std.Usize) (judgement : intuit.evaluate.Judgement)
    (selected : intuitif.select.Selection) (receipt : Receipt) : recorded_rows.History :=
  ⟨snapshotAt count, judgement, Protocol.preparationUsage round 4#usize 1#usize true true, selected, receipt⟩

private theorem step_observed (judgement : intuit.evaluate.Judgement) (selected : intuitif.select.Selection) :
    rows_observe (pendingAt 0#usize judgement selected) output 1#usize =
      ok (.Observed ⟨ownerAt 1#usize⟩ stepReceipt (historyAt 0#usize judgement selected stepReceipt), stepOutput) := by
  unfold rows_observe Pending.observe
  rw [show Owner.inspect (pendingAt 0#usize judgement selected).retained.owner
    (pendingAt 0#usize judgement selected).action output 1#usize =
    ok (.Observed (ownerAt 1#usize) stepReceipt, stepOutput) from step_exact]
  rfl

private theorem disabled_observed (judgement : intuit.evaluate.Judgement) (selected : intuitif.select.Selection) :
    rows_observe (pendingAt 1#usize judgement selected) stepOutput 1#usize =
      ok (.Observed ⟨ownerAt 2#usize⟩ disabledReceipt
        (historyAt 1#usize judgement selected disabledReceipt), disabledOutput) := by
  unfold rows_observe Pending.observe
  rw [show Owner.inspect (pendingAt 1#usize judgement selected).retained.owner
    (pendingAt 1#usize judgement selected).action stepOutput 1#usize =
    ok (.Observed (ownerAt 2#usize) disabledReceipt, disabledOutput) from disabled_exact]
  rfl

private theorem executed :
    ∃ first firstClosure firstScratch firstSelected firstAfter judgement afterClosure afterScratch selected after,
      rows_prepare ⟨ownerAt 0#usize⟩ (snapshotAt 0#usize) closure scratch round =
        ok (.Ready (preparedAt 0#usize first), firstClosure, firstScratch) ∧
      rows_step (preparedAt 0#usize first) firstScratch =
        ok (.Selected (pendingAt 0#usize first firstSelected), firstAfter) ∧
      rows_observe (pendingAt 0#usize first firstSelected) output 1#usize =
        ok (.Observed ⟨ownerAt 1#usize⟩ stepReceipt (historyAt 0#usize first firstSelected stepReceipt), stepOutput) ∧
      rows_prepare ⟨ownerAt 1#usize⟩ (snapshotAt 1#usize) closure firstAfter round =
        ok (.Ready (preparedAt 1#usize judgement), afterClosure, afterScratch) ∧
      rows_step (preparedAt 1#usize judgement) afterScratch =
        ok (.Selected (pendingAt 1#usize judgement selected), after) ∧
      rows_observe (pendingAt 1#usize judgement selected) stepOutput 1#usize =
        ok (.Observed ⟨ownerAt 2#usize⟩ disabledReceipt
          (historyAt 1#usize judgement selected disabledReceipt), disabledOutput) ∧
      Protocol.EvaluationContact (ownerAt 1#usize) (snapshotAt 1#usize) afterClosure firstAfter afterScratch
        limits judgement ∧ judgement.query = (subjectAt 1#usize).query ∧
      judgement.truth = .NegationForced ∧ judgement.work = 7#usize := by
  obtain ⟨first, firstClosure, firstScratch, prepared0, _, _, _, valid0, _, frame0⟩ :=
    preparation_actual 0#usize (Or.inl rfl) scratch (by decide)
  obtain ⟨firstSelected, firstAfter, stepped0, _, frame1⟩ :=
    selected_step 0#usize (Or.inl rfl) first valid0 firstScratch (by rw [frame0.1]; decide)
  have space : 3 ≤ firstAfter.val.length := by rw [frame1.1, frame0.1]; decide
  obtain ⟨judgement, afterClosure, afterScratch, prepared1, query, truth, work, valid1, contact, frame2⟩ :=
    preparation_actual 1#usize (Or.inr rfl) firstAfter space
  obtain ⟨selected, after, stepped1, _, _⟩ :=
    selected_step 1#usize (Or.inr rfl) judgement valid1 afterScratch (by rw [frame2.1]; omega)
  exact ⟨first, firstClosure, firstScratch, firstSelected, firstAfter, judgement, afterClosure,
    afterScratch, selected, after, prepared0, stepped0, step_observed first firstSelected,
    prepared1, stepped1, disabled_observed judgement selected, contact, query, truth, work⟩

private def targetPrefixes : Slice intuit.rows.RowPrefix :=
  ⟨[⟨1#usize, false⟩, ⟨1#usize, false⟩], by scalar_tac⟩
private def targetEntries : Slice (Option Std.Usize) := ⟨[some 1#usize], by scalar_tac⟩
private def targetRows : intuit.rows.Rows := ⟨targetPrefixes, targetEntries⟩
private def targetAccess : Slice Bool := ⟨[true, true, false, true], by scalar_tac⟩
private def targetReachability : intuit.reachability.Reachability := ⟨targetRows, ⟨2#usize, targetAccess⟩⟩
private def targetValues : Slice Bool := ⟨[false, false], by scalar_tac⟩
private def targetPoint : intuit.presentation.Presentation := ⟨targetReachability, 1#usize, targetValues⟩
private def target : intuit.model.Model := Intuit.Presentation.rawModel targetPoint
private def targetQuery : intuit.query.Query := ⟨target, atom, 0#usize, 2#usize⟩
private def targetClosure : Slice Bool := ⟨List.replicate 4 false, by scalar_tac⟩
private def goodMapping : Slice Std.Usize := ⟨[0#usize, 1#usize, 1#usize], by scalar_tac⟩
private def badMapping : Slice Std.Usize := ⟨[0#usize, 0#usize, 1#usize], by scalar_tac⟩
private def retryClosure : Slice Bool := ⟨List.replicate 10 true, by scalar_tac⟩

private theorem target_rows_valid : Intuit.Rows.Valid targetRows := by
  refine ⟨?_, rfl, ?_⟩
  · intro index inside
    have cases : index = 0 ∨ index = 1 := by change index < 2 at inside; omega
    rcases cases with rfl | rfl <;> unfold Intuit.Rows.PrefixAt <;> decide
  · intro index inside destination entry
    have zero : index = 0 := by change index < 1 at inside; omega
    subst index
    change some 1#usize = some destination at entry
    cases entry
    decide

private theorem target_rows_run : intuit.rows.Rows.new targetPrefixes targetEntries limits = ok (.Ok targetRows) := by
  apply (Intuit.Rows.new_eq_ok_iff _ _ _ _).mpr
  exact ⟨rfl, by decide, by decide, target_rows_valid, by decide⟩

private theorem target_built : Intuit.Reachability.Construction.Built targetRows target_rows_valid
    targetAccess targetReachability := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro source destination
  fin_cases source <;> fin_cases destination <;> decide

private theorem target_valid : Intuit.Model.Valid target := by
  refine ⟨target_built.frame_valid, rfl, ?_⟩
  intro source sourceBound destination destinationBound atomIndex atomBound
  have atomZero : atomIndex = 0 := by change atomIndex < 1 at atomBound; omega
  have sources : source = 0 ∨ source = 1 := by change source < 2 at sourceBound; omega
  have destinations : destination = 0 ∨ destination = 1 := by change destination < 2 at destinationBound; omega
  subst atomIndex
  rcases sources with rfl | rfl <;> rcases destinations with rfl | rfl <;>
    simp [Intuit.Model.PersistentAt, Intuit.Model.value, target, targetPoint, targetValues,
      Intuit.Presentation.rawModel]

private theorem target_reachability_run :
    ∃ after, intuit.reachability.Rows.reachability targetRows targetClosure limits =
      ok (.Ok targetReachability, after) := by
  have ready : Intuit.Reachability.Construction.Ready targetRows targetClosure limits :=
    ⟨⟨by decide, by decide, by decide, by decide⟩, by decide⟩
  obtain ⟨⟨answer, after⟩, actual, checked⟩ :=
    Intuit.Reachability.Construction.construct targetRows target_rows_valid targetClosure limits
  cases answer with
  | Err error => exact False.elim (checked.2.2.1 ready)
  | Ok returned =>
    have returnedBuilt := checked.2.2.2
    have access : returned.frame.access = targetAccess := by
      apply Subtype.ext
      apply List.ext_getElem
      · exact returnedBuilt.shape
      · intro index inside expectedInside
        have bound : index < 4 := by rw [returnedBuilt.shape] at inside; exact inside
        let source : Fin targetRows.prefixes.val.length := ⟨index / 2, by change index / 2 < 2; omega⟩
        let destination : Fin targetRows.prefixes.val.length := ⟨index % 2, by change index % 2 < 2; omega⟩
        have content := (returnedBuilt.content source destination).trans (target_built.content source destination).symm
        have address : index / 2 * 2 + index % 2 = index := by omega
        change returned.frame.access.val.getD (index / 2 * 2 + index % 2) false =
          targetAccess.val.getD (index / 2 * 2 + index % 2) false at content
        rw [address] at content
        simpa only [List.getD, List.getElem?_eq_getElem inside, List.getElem?_eq_getElem expectedInside,
          Option.getD_some] using content
    have same : returned = targetReachability := by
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
    exact ⟨after, actual⟩

private theorem target_point_run : intuit.presentation.Reachability.with_valuation targetReachability
    1#usize targetValues limits = ok (.Ok targetPoint) := by
  have ready : Intuit.Model.Ready targetReachability.frame 1#usize targetValues limits :=
    ⟨by decide, by decide, by decide, by decide, target_valid, by decide⟩
  obtain ⟨answer, actual, checked⟩ := Intuit.Presentation.construct targetReachability target_rows_valid
    target_built 1#usize targetValues limits
  cases answer with
  | Err error => exact False.elim (checked ready)
  | Ok point => simpa only [checked.1, targetPoint] using actual

private theorem target_query_run : intuit.query.Model.query target atom 0#usize = ok (.Ok targetQuery) := by
  apply (Intuit.Query.new_eq_ok_iff _ _ _ _).mpr
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, by decide, by change 2 ≤ core.num.Usize.MAX.val; scalar_tac⟩

private theorem good_accepted : Accepted
    (subjectAt 1#usize).query.model target goodMapping 0#usize 0#usize := by
  refine ⟨rfl, rfl, ?_, rfl, ?_⟩
  · intro world inside
    have cases : world = 0 ∨ world = 1 ∨ world = 2 := by change world < 3 at inside; omega
    rcases cases with rfl | rfl | rfl <;> decide
  · intro world inside
    have worlds : world = 0 ∨ world = 1 ∨ world = 2 := by change world < 3 at inside; omega
    rcases worlds with rfl | rfl | rfl
    all_goals
      refine ⟨?_, ?_, ?_⟩
      · intro atomIndex inside
        have zero : atomIndex = 0 := by change atomIndex < 1 at inside; omega
        subst atomIndex
        unfold Atoms
        rfl
      · intro future inside
        have futures : future = 0 ∨ future = 1 ∨ future = 2 := by change future < 3 at inside; omega
        rcases futures with rfl | rfl | rfl <;> unfold Order <;> decide
      · intro future inside
        have futures : future = 0 ∨ future = 1 := by change future < 2 at inside; omega
        rcases futures with rfl | rfl
        all_goals first
          | (intro _; exact ⟨0, by decide, by decide, by decide⟩)
          | (intro _; exact ⟨1, by decide, by decide, by decide⟩)
          | (intro _; exact ⟨2, by decide, by decide, by decide⟩)
          | (simp [Future, image, goodMapping,
              target, targetPoint, targetReachability, targetAccess, Intuit.Presentation.rawModel,
              Intuit.Frame.access])

private theorem good_ready : Ready
    (subjectAt 1#usize).query target 0#usize goodMapping limits := by
  refine ⟨⟨rfl, by decide, by change 2 ≤ core.num.Usize.MAX.val; scalar_tac⟩,
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩, good_accepted, by decide⟩

private theorem stale_matches : Snapshot.matches (snapshotAt 1#usize) (ownerAt 2#usize) = ok false := by
  obtain ⟨result, called, _⟩ := Presentation.matches_total (ownerAt 1#usize) (ownerAt 2#usize)
    (snapshotAt 1#usize) (snapshot_valid _ (Or.inr (Or.inl rfl)))
    (owner_valid _ (Or.inr (Or.inr rfl)))
  have different : result ≠ true := by
    intro same
    have matched := Presentation.matches_owner (ownerAt 2#usize)
      (owner_valid _ (Or.inr (Or.inr rfl))) (snapshotAt 1#usize) (by simpa only [same] using called)
    have cursor := congrArg (fun record : Record => record.cursors.val.getD 0 0#usize) matched.2
    have impossible : (1 : ℕ) = 2 := by
      simpa [snapshotAt, ownerAt, Array.make] using congrArg (fun cursor : Std.Usize => cursor.val) cursor
    omega
  cases result with
  | false => exact called
  | true => exact False.elim (different rfl)

private def badMap : intuit.transport.ModelMap := ⟨(subjectAt 1#usize).query.model, target, badMapping⟩

private theorem bad_ranges : Ranges badMap.source badMap.target badMap.mapping := by
  intro world inside
  have cases : world = 0 ∨ world = 1 ∨ world = 2 := by change world < 3 at inside; omega
  rcases cases with rfl | rfl | rfl <;> decide

private theorem bad_valid : MapValid badMap :=
  ⟨model_valid _ (Or.inr (Or.inl rfl)), target_valid, rfl, rfl, bad_ranges⟩

private theorem bad_atoms : ∀ atom, atom < badMap.source.atoms.val →
    Atoms badMap.source badMap.target badMap.mapping 0 atom := by
  intro atomIndex inside
  have zero : atomIndex = 0 := by change atomIndex < 1 at inside; omega
  subst atomIndex
  rfl

private theorem bad_order : ∀ future, future < badMap.source.frame.worlds.val →
    Order badMap.source badMap.target badMap.mapping 0 future := by
  intro future inside
  have cases : future = 0 ∨ future = 1 ∨ future = 2 := by change future < 3 at inside; omega
  rcases cases with rfl | rfl | rfl <;> unfold Order <;> decide

private theorem bad_lift0 : Lift badMap.source badMap.mapping 0 0 :=
  ⟨0, by decide, by decide, by decide⟩

private theorem bad_lift1 : ¬Lift badMap.source badMap.mapping 0 1 := by
  rintro ⟨future, inside, accessible, mapped⟩
  have cases : future = 0 ∨ future = 1 ∨ future = 2 := by change future < 3 at inside; omega
  rcases cases with rfl | rfl | rfl
  · simp [badMap, badMapping, image] at mapped
  · simp [badMap, badMapping, image] at mapped
  · cases accessible

private theorem spend_success (budget : intuit.error.Budget) (enough : 1 ≤ budget.remaining.val) :
    ∃ rest, intuit.error.Budget.spend budget = ok (.Ok rest) ∧
      rest.remaining.val + 1 = budget.remaining.val := by
  obtain ⟨answer, actual, paid⟩ := Intuit.spend budget
  cases answer with
  | Err error => exact False.elim (by omega)
  | Ok rest => exact ⟨rest, actual, paid⟩

private theorem bad_ranges_run (budget : intuit.error.Budget) (enough : 3 ≤ budget.remaining.val) :
    ∃ rest, intuit.transport.ModelMap.check_ranges badMap budget = ok (.Ok rest) ∧
      rest.remaining.val + 3 = budget.remaining.val := by
  obtain ⟨answer, actual, checked⟩ := ranges_checked badMap bad_valid.length budget
  cases answer with
  | Err error =>
    rcases checked with ⟨_, short⟩ | ⟨_, invalid⟩
    · exact False.elim (by change budget.remaining.val < 3 at short; omega)
    · exact False.elim (invalid bad_ranges)
  | Ok rest =>
    obtain ⟨remaining, same, paid, _⟩ := checked
    change rest = remaining at same
    subst remaining
    exact ⟨rest, actual, paid⟩

private theorem bad_atoms_run (budget : intuit.error.Budget) (enough : 1 ≤ budget.remaining.val) :
    ∃ rest, intuit.transport.ModelMap.check_atoms badMap 0#usize budget = ok (.Ok rest) ∧
      rest.remaining.val + 1 = budget.remaining.val := by
  obtain ⟨answer, actual, checked⟩ := atoms_checked badMap bad_valid 0#usize (by decide) budget
  cases answer with
  | Err error =>
    rcases checked with ⟨_, short⟩ | ⟨_, invalid⟩
    · exact False.elim (by change budget.remaining.val < 1 at short; omega)
    · exact False.elim (invalid bad_atoms)
  | Ok rest =>
    obtain ⟨remaining, same, paid, _⟩ := checked
    change rest = remaining at same
    subst remaining
    exact ⟨rest, actual, paid⟩

private theorem bad_order_run (budget : intuit.error.Budget) (enough : 3 ≤ budget.remaining.val) :
    ∃ rest, intuit.transport.ModelMap.check_order badMap 0#usize budget = ok (.Ok rest) ∧
      rest.remaining.val + 3 = budget.remaining.val := by
  obtain ⟨answer, actual, checked⟩ := order_checked badMap bad_valid 0#usize (by decide) budget
  cases answer with
  | Err error =>
    rcases checked with ⟨_, short⟩ | ⟨_, invalid⟩
    · exact False.elim (by change budget.remaining.val < 3 at short; omega)
    · exact False.elim (invalid bad_order)
  | Ok rest =>
    obtain ⟨remaining, same, paid, _⟩ := checked
    change rest = remaining at same
    subst remaining
    exact ⟨rest, actual, paid⟩

private theorem bad_lift_run (destination : Std.Usize) (found : Bool)
    (meaning : found = true ↔ Lift badMap.source badMap.mapping 0 destination.val)
    (budget : intuit.error.Budget) (enough : 3 ≤ budget.remaining.val) :
    ∃ rest, intuit.transport.ModelMap.find_lift badMap 0#usize destination budget = ok (.Ok (found, rest)) ∧
      rest.remaining.val + 3 = budget.remaining.val := by
  obtain ⟨answer, actual, checked⟩ := find_lift badMap bad_valid 0#usize destination (by decide) budget
  cases answer with
  | Err error =>
    have short := checked.2
    exact False.elim (by change budget.remaining.val < 3 at short; omega)
  | Ok pair =>
    rcases pair with ⟨observed, rest⟩
    have same : observed = found := by
      cases observed <;> cases found <;> simp_all
    subst observed
    exact ⟨rest, actual, checked.1⟩

private theorem bad_futures_run (budget : intuit.error.Budget) (enough : 8 ≤ budget.remaining.val) :
    intuit.transport.ModelMap.check_futures badMap 0#usize budget =
      ok (.Err (.Rejected (.FutureLift 0#usize 1#usize))) := by
  obtain ⟨spent0, spend0, paid0⟩ := spend_success budget (by omega)
  obtain ⟨rest0, lift0, liftPaid0⟩ := bad_lift_run 0#usize true (by simp [bad_lift0]) spent0 (by omega)
  obtain ⟨spent1, spend1, paid1⟩ := spend_success rest0 (by omega)
  obtain ⟨rest1, lift1, _⟩ := bad_lift_run 1#usize false (by simp [bad_lift1]) spent1 (by omega)
  have edge0 : intuit.frame.Frame.relates badMap.target.frame 0#usize 0#usize = ok true :=
    Intuit.relates _ _ _ bad_valid.target.1.1 (by decide) (by decide)
  have edge1 : intuit.frame.Frame.relates badMap.target.frame 0#usize 1#usize = ok true :=
    Intuit.relates _ _ _ bad_valid.target.1.1 (by decide) (by decide)
  have rootIndex : Slice.index_usize badMap.mapping 0#usize = ok 0#usize := by
    simpa [badMap, badMapping] using Intuit.slice_index badMap.mapping 0#usize 0#usize (by decide)
  unfold intuit.transport.ModelMap.check_futures intuit.transport.ModelMap.check_futures_loop
  rw [loop]
  simp only [intuit.transport.ModelMap.check_futures_loop.body, show (0#usize < badMap.target.frame.worlds) from by decide,
    ite_true, spend0, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, lift0]
  rw [rootIndex]
  simp only [bind_tc_ok, edge0, ite_true, increment0]
  change intuit.transport.ModelMap.check_futures_loop badMap.source.frame.worlds badMap.source.frame.access
    badMap.source.atoms badMap.source.values badMap.target.frame.worlds badMap.target.frame.access
    badMap.target.atoms badMap.target.values badMap.mapping 0#usize rest0 1#usize =
      ok (.Err (.Rejected (.FutureLift 0#usize 1#usize)))
  unfold intuit.transport.ModelMap.check_futures_loop
  rw [loop]
  simp only [intuit.transport.ModelMap.check_futures_loop.body, show (1#usize < badMap.target.frame.worlds) from by decide,
    ite_true, spend1, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, lift1]
  rw [rootIndex]
  simp only [bind_tc_ok, edge1, ite_true]
  rfl

private theorem bad_properties_run (budget : intuit.error.Budget) (enough : 13 ≤ budget.remaining.val) :
    intuit.transport.ModelMap.check badMap budget = ok (.Err (.Rejected (.FutureLift 0#usize 1#usize))) := by
  obtain ⟨spent, spentCall, spentPaid⟩ := spend_success budget (by omega)
  obtain ⟨atomRest, atomCall, atomPaid⟩ := bad_atoms_run spent (by omega)
  obtain ⟨orderRest, orderCall, orderPaid⟩ := bad_order_run atomRest (by omega)
  have futureCall := bad_futures_run orderRest (by omega)
  unfold intuit.transport.ModelMap.check intuit.transport.ModelMap.check_loop
  rw [loop]
  simp only [intuit.transport.ModelMap.check_loop.body, show (0#usize < badMap.source.frame.worlds) from by decide,
    ite_true, spentCall, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, atomCall, orderCall, futureCall,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]

private theorem bad_call (history : recorded_rows.History)
    (query : history.judgement.query = (subjectAt 1#usize).query) :
    rows_transport history target 0#usize badMapping limits =
      ok (.Err (.Rejected (.FutureLift 0#usize 1#usize))) := by
  obtain ⟨rangeRest, rangeCall, paid⟩ := bad_ranges_run ⟨limits.work⟩ (by decide)
  have propertyCall := bad_properties_run rangeRest (by change rangeRest.remaining.val + 3 = 128 at paid; omega)
  have capacity : Capacity (subjectAt 1#usize).query target badMapping limits :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩
  have admitted := (preflightFailure_none_iff _ _ _ _).mpr capacity
  have rootIndex : Slice.index_usize badMapping 0#usize = ok 0#usize := by
    simpa [badMapping] using Intuit.slice_index badMapping 0#usize 0#usize (by decide)
  unfold rows_transport recorded_rows.History.check_transport intuit.transport.Judgement.check_transport
  simp only [intuit.evaluate.Judgement.impl.query, intuit.query.Query.impl.formula, bind_tc_ok]
  rw [query]
  rw [show intuit.query.Model.query target (subjectAt 1#usize).query.formula 0#usize =
    ok (.Ok targetQuery) from target_query_run, preflight, admitted]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, intuit.query.Query.impl.model]
  rw [show intuit.transport.ModelMap.check_ranges
    ⟨(subjectAt 1#usize).query.model, target, badMapping⟩ ⟨limits.work⟩ = ok (.Ok rangeRest) from rangeCall]
  simp only [bind_tc_ok, intuit.query.Query.impl.world]
  simp only [show (subjectAt 1#usize).query.world = 0#usize from rfl]
  rw [rootIndex]
  simp only [bind_tc_ok, bne_self_eq_false, Bool.false_eq_true, ite_false]
  rw [show intuit.transport.ModelMap.check ⟨(subjectAt 1#usize).query.model, target, badMapping⟩ rangeRest =
    ok (.Err (.Rejected (.FutureLift 0#usize 1#usize))) from propertyCall]
  simp only [bind_tc_ok,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]

private theorem good_call (judgement : intuit.evaluate.Judgement) (selected : intuitif.select.Selection)
    (afterClosure before afterScratch : Slice Bool)
    (contact : Protocol.EvaluationContact (ownerAt 1#usize) (snapshotAt 1#usize) afterClosure before afterScratch
      limits judgement) (query : judgement.query = (subjectAt 1#usize).query) (work : judgement.work = 7#usize) :
    ∃ result, rows_transport (historyAt 1#usize judgement selected disabledReceipt) target 0#usize goodMapping limits =
      ok (.Ok result) ∧ Classifies result.target judgement.truth ∧
      result.origin.query = (subjectAt 1#usize).query ∧ result.origin.work = 7#usize ∧ result.work = 42#usize ∧
      result.origin.query.model.frame.worlds = 3#usize ∧ result.target.model.frame.worlds = 2#usize := by
  have sourceValid : Intuit.Model.Valid judgement.query.model := by
    rw [query]
    exact model_valid _ (Or.inr (Or.inl rfl))
  have sourceChecked : Intuit.Query.Valid judgement.query := by
    rw [query]
    exact (subject_valid _ (Or.inr (Or.inl rfl))).query
  have ready : Ready judgement.query target 0#usize goodMapping limits := by
    rw [query]
    exact good_ready
  obtain ⟨result, checker⟩ := (accepts_iff judgement target 0#usize goodMapping limits sourceValid sourceChecked target_valid).mpr ready
  have actual : rows_transport (historyAt 1#usize judgement selected disabledReceipt) target 0#usize goodMapping limits =
      ok (.Ok result) := by
    rw [ClassificationTransport.checker_call]
    exact checker
  obtain ⟨success, classified, originQuery, originWork, currentModel, _, _⟩ :=
    ClassificationTransport.historical_call (ownerAt 1#usize) (historyAt 1#usize judgement selected disabledReceipt)
      afterClosure before afterScratch limits contact target target_valid 0#usize goodMapping limits result actual
  have historicalQuery : result.origin.query = (subjectAt 1#usize).query := originQuery.trans query
  have paid : result.work.val = 42 := by
    rw [success.work]
    change Minerva.Verification.Intuit.ClassificationTransport.work judgement.query.model target = 42
    rw [query]
    decide
  exact ⟨result, actual, classified, historicalQuery, originWork.trans work,
    UScalar.eq_of_val_eq (by simpa using paid),
    by rw [historicalQuery]; rfl, by rw [currentModel]; rfl⟩

theorem selected_disabled_trace :
    ∃ first firstClosure firstScratch firstSelected firstAfter judgement afterClosure afterScratch selected after,
      rows_source lengths slots values = ok (.Ok source) ∧
      rows_owner_new source = ok (ownerAt 0#usize) ∧
      rows_snapshot ⟨ownerAt 0#usize⟩ optimistic = ok (snapshotAt 0#usize) ∧
      rows_prepare ⟨ownerAt 0#usize⟩ (snapshotAt 0#usize) closure scratch round =
        ok (.Ready (preparedAt 0#usize first), firstClosure, firstScratch) ∧
      rows_step (preparedAt 0#usize first) firstScratch =
        ok (.Selected (pendingAt 0#usize first firstSelected), firstAfter) ∧
      rows_observe (pendingAt 0#usize first firstSelected) output 1#usize =
        ok (.Observed ⟨ownerAt 1#usize⟩ stepReceipt (historyAt 0#usize first firstSelected stepReceipt), stepOutput) ∧
      rows_snapshot ⟨ownerAt 1#usize⟩ optimistic = ok (snapshotAt 1#usize) ∧
      rows_prepare ⟨ownerAt 1#usize⟩ (snapshotAt 1#usize) closure firstAfter round =
        ok (.Ready (preparedAt 1#usize judgement), afterClosure, afterScratch) ∧
      rows_step (preparedAt 1#usize judgement) afterScratch =
        ok (.Selected (pendingAt 1#usize judgement selected), after) ∧
      rows_observe (pendingAt 1#usize judgement selected) stepOutput 1#usize =
        ok (.Observed ⟨ownerAt 2#usize⟩ disabledReceipt
          (historyAt 1#usize judgement selected disabledReceipt), disabledOutput) ∧
      Runtime.History (ownerAt 2#usize) 2 [disabledReceipt, stepReceipt] ∧
      judgement.query = (subjectAt 1#usize).query ∧ judgement.truth = .NegationForced ∧ judgement.work = 7#usize ∧
      (ownerAt 2#usize).«record».cursors.val = [2#usize, 0#usize, 0#usize] ∧
      (ownerAt 2#usize).«record».exhausted.val = [false, false, false] := by
  obtain ⟨first, firstClosure, firstScratch, firstSelected, firstAfter, judgement, afterClosure, afterScratch,
    selected, after, prepared0, stepped0, observed0, prepared1, stepped1, observed1, _, query, truth, work⟩ := executed
  refine ⟨first, firstClosure, firstScratch, firstSelected, firstAfter, judgement, afterClosure, afterScratch,
    selected, after, source_admitted, ?_, snapshot_actual _ (Or.inl rfl), prepared0, stepped0, observed0,
    snapshot_actual _ (Or.inr (Or.inl rfl)), prepared1, stepped1, observed1, disabled_history, query, truth, work, rfl, ?_⟩
  · simpa [Runtime.initial, ownerAt, Array.make, Array.repeat] using Runtime.owner_new source
  · rfl

theorem historical_transport :
    ∃ before judgement afterClosure afterScratch selected after targetAfter result,
      rows_prepare ⟨ownerAt 1#usize⟩ (snapshotAt 1#usize) closure before round =
        ok (.Ready (preparedAt 1#usize judgement), afterClosure, afterScratch) ∧
      rows_step (preparedAt 1#usize judgement) afterScratch =
        ok (.Selected (pendingAt 1#usize judgement selected), after) ∧
      rows_observe (pendingAt 1#usize judgement selected) stepOutput 1#usize =
        ok (.Observed ⟨ownerAt 2#usize⟩ disabledReceipt
          (historyAt 1#usize judgement selected disabledReceipt), disabledOutput) ∧
      intuit.rows.Rows.new targetPrefixes targetEntries limits = ok (.Ok targetRows) ∧
      intuit.reachability.Rows.reachability targetRows targetClosure limits = ok (.Ok targetReachability, targetAfter) ∧
      intuit.presentation.Reachability.with_valuation targetReachability 1#usize targetValues limits = ok (.Ok targetPoint) ∧
      rows_transport (historyAt 1#usize judgement selected disabledReceipt) target 0#usize goodMapping limits =
        ok (.Ok result) ∧ Classifies result.target .NegationForced ∧
      result.origin.query = (subjectAt 1#usize).query ∧ result.origin.work = 7#usize ∧ result.work = 42#usize ∧
      result.origin.query.model.frame.worlds = 3#usize ∧ result.target.model.frame.worlds = 2#usize := by
  obtain ⟨_, _, _, _, before, judgement, afterClosure, afterScratch, selected, after, _, _, _, prepared,
    stepped, observed, contact, query, truth, work⟩ := executed
  obtain ⟨targetAfter, targetConstructed⟩ := target_reachability_run
  obtain ⟨result, actual, classified, retained, historicalWork, transportWork, sourceWorlds, targetWorlds⟩ :=
    good_call judgement selected afterClosure before afterScratch contact query work
  exact ⟨before, judgement, afterClosure, afterScratch, selected, after, targetAfter, result,
    prepared, stepped, observed, target_rows_run, targetConstructed, target_point_run, actual,
    by simpa only [truth] using classified, retained, historicalWork, transportWork, sourceWorlds, targetWorlds⟩

theorem future_lift_refused :
    ∃ before judgement afterClosure afterScratch selected after,
      rows_prepare ⟨ownerAt 1#usize⟩ (snapshotAt 1#usize) closure before round =
        ok (.Ready (preparedAt 1#usize judgement), afterClosure, afterScratch) ∧
      rows_step (preparedAt 1#usize judgement) afterScratch =
        ok (.Selected (pendingAt 1#usize judgement selected), after) ∧
      rows_observe (pendingAt 1#usize judgement selected) stepOutput 1#usize =
        ok (.Observed ⟨ownerAt 2#usize⟩ disabledReceipt
          (historyAt 1#usize judgement selected disabledReceipt), disabledOutput) ∧
      rows_transport (historyAt 1#usize judgement selected disabledReceipt) target 0#usize badMapping limits =
        ok (.Err (.Rejected (.FutureLift 0#usize 1#usize))) ∧
      judgement.truth = .NegationForced ∧ judgement.work = 7#usize := by
  obtain ⟨_, _, _, _, before, judgement, afterClosure, afterScratch, selected, after, _, _, _, prepared,
    stepped, observed, _, query, truth, work⟩ := executed
  exact ⟨before, judgement, afterClosure, afterScratch, selected, after, prepared, stepped, observed,
    bad_call _ query, truth, work⟩

theorem stale_saved_snapshot_refused :
    ∃ before judgement afterClosure afterScratch selected after,
      rows_prepare ⟨ownerAt 1#usize⟩ (snapshotAt 1#usize) closure before round =
        ok (.Ready (preparedAt 1#usize judgement), afterClosure, afterScratch) ∧
      rows_step (preparedAt 1#usize judgement) afterScratch =
        ok (.Selected (pendingAt 1#usize judgement selected), after) ∧
      rows_observe (pendingAt 1#usize judgement selected) stepOutput 1#usize =
        ok (.Observed ⟨ownerAt 2#usize⟩ disabledReceipt
          (historyAt 1#usize judgement selected disabledReceipt), disabledOutput) ∧
      rows_snapshot ⟨ownerAt 2#usize⟩ optimistic = ok (snapshotAt 2#usize) ∧
      (snapshotAt 1#usize).values = (snapshotAt 2#usize).values ∧
      (snapshotAt 1#usize).reachable = (snapshotAt 2#usize).reachable ∧
      (snapshotAt 1#usize).«record» ≠ (snapshotAt 2#usize).«record» ∧
      rows_prepare ⟨ownerAt 2#usize⟩ (snapshotAt 1#usize) retryClosure after round =
        ok (.Failed ⟨ownerAt 2#usize⟩ .StaleSnapshot (Protocol.preparationUsage round 0#usize 0#usize false false),
          retryClosure, after) ∧
      (Protocol.preparationUsage round 0#usize 0#usize false false).construction_calls = 0#usize := by
  obtain ⟨_, _, _, _, before, judgement, afterClosure, afterScratch, selected, after, _, _, _, prepared,
    stepped, observed, _, _, _, _⟩ := executed
  refine ⟨before, judgement, afterClosure, afterScratch, selected, after, prepared, stepped, observed,
    snapshot_actual _ (Or.inr (Or.inr rfl)), rfl, rfl, ?_,
    ClassificationTransport.stale_snapshot_refused _ _ retryClosure after round stale_matches, rfl⟩
  intro same
  have cursor := congrArg (fun record : Record => record.cursors.val.getD 0 0#usize) same
  have impossible : (1 : ℕ) = 2 := by
    simpa [snapshotAt, ownerAt, Array.make] using congrArg (fun cursor : Std.Usize => cursor.val) cursor
  omega

end Minerva.Verification.Intuitif.RecordedRows.ClassificationTransportExamples

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.ClassificationTransportExamples.selected_disabled_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.ClassificationTransportExamples.selected_disabled_trace
/-- info: 'Minerva.Verification.Intuitif.RecordedRows.ClassificationTransportExamples.historical_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.ClassificationTransportExamples.historical_transport
/-- info: 'Minerva.Verification.Intuitif.RecordedRows.ClassificationTransportExamples.future_lift_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.ClassificationTransportExamples.future_lift_refused
/-- info: 'Minerva.Verification.Intuitif.RecordedRows.ClassificationTransportExamples.stale_saved_snapshot_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.ClassificationTransportExamples.stale_saved_snapshot_refused
