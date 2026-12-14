import Intuit.Frontier.Materialize.Copy
import Intuit.Frontier.Materialize.Layout

/-! Slot insertion preserves disabled entries and duplicate targets. -/

namespace Intuit.Frontier.Materialize

open Aeneas Aeneas.Std Result ControlFlow WP intuit

def EntryAt (recorded : rows.Rows) (source : Std.Usize) (i : ℕ)
    (value : Option Std.Usize) : Prop :=
  let row := Rows.header recorded source.val
  value = if row.exhausted then recorded.entries.val.getD i none
    else if i < row.«end».val then recorded.entries.val.getD i none
    else if i = row.«end».val then some (Slice.len recorded.prefixes)
    else recorded.entries.val.getD (i - 1) none

theorem write_entries (witness : frontier.FrontierWitness)
    (layout : frontier.materialize.FrontierLayout) (before : Slice (Option Std.Usize))
    (capacity : layout.entries.val ≤ before.val.length)
    (source : witness.source.val < witness.subject.observation.reachability.rows.prefixes.val.length)
    (rowsValid : Rows.Valid witness.subject.observation.reachability.rows)
    (size : layout.entries.val = witness.subject.observation.reachability.rows.entries.val.length +
      if (Rows.header witness.subject.observation.reachability.rows witness.source.val).exhausted then 0 else 1) :
    ∃ after, frontier.materialize.write_entries witness layout before = ok after ∧
      Written none before after layout.entries.val
        (EntryAt witness.subject.observation.reachability.rows witness.source) := by
  let recorded := witness.subject.observation.reachability.rows
  let row := Rows.header recorded witness.source.val
  have endBound : row.«end».val ≤ recorded.entries.val.length := (rowsValid.1 _ source).2
  simp only [frontier.materialize.write_entries, presentation.Presentation.impl.reachability,
    reachability.Reachability.impl.rows, rows.Rows.impl.prefixes, bind_tc_ok,
    slice_index _ witness.source ⟨0#usize, false⟩ source]
  unfold frontier.materialize.write_entries_loop
  apply copy_loop (index := fun state => state.2.2) (output := Prod.fst)
    (stable := fun state => state.2.1 = row)
  · exact capacity
  · rfl
  · rfl
  · rfl
  · rintro ⟨current, currentPrefix, slot⟩ retained more inside
    change currentPrefix = row at retained
    subst currentPrefix
    change slot.val < layout.entries.val at more
    change slot.val < current.val.length at inside
    have more' : slot < layout.entries := more
    obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := slot) (y := 1#usize) (by scalar_tac))
    have emit (value : Option Std.Usize)
        (read : (if row.exhausted then do
            let o ← Slice.index_usize recorded.entries slot
            ok (true, o)
          else do
            let o ← if slot < row.«end» then Slice.index_usize recorded.entries slot
              else if slot = row.«end» then ok (some (Slice.len recorded.prefixes))
              else do
                let offset ← slot - 1#usize
                Slice.index_usize recorded.entries offset
            ok (false, o)) = ok (row.exhausted, value))
        (correct : EntryAt recorded witness.source slot.val value) :
        ∃ next cell,
          frontier.materialize.write_entries_loop.body layout recorded.prefixes recorded.entries
            current row slot = ok (cont next) ∧ next.2.1 = row ∧
          next.2.2.val = slot.val + 1 ∧ next.1 = current.setAtNat slot.val cell ∧
          EntryAt recorded witness.source slot.val cell := by
      refine ⟨(current.setAtNat slot.val value, row, next), value, ?_, rfl, ?_, rfl, correct⟩
      · simp only [frontier.materialize.write_entries_loop.body, more', ite_true,
          rows.Rows.impl.entries, rows.Rows.worlds, bind_tc_ok]
        rw [read]
        simp only [bind_tc_ok]
        change (do
          let updated ← Slice.update current slot value
          let next ← slot + 1#usize
          ok (cont (updated, row, next))) = _
        rw [slice_update current slot value inside]
        simp only [bind_tc_ok, nextRun]
      · simpa using nextValue
    cases exhausted : row.exhausted with
    | true =>
      have bound : slot.val < recorded.entries.val.length := by
        change layout.entries.val = recorded.entries.val.length + if row.exhausted then 0 else 1 at size
        simp only [exhausted, ite_true, Nat.add_zero] at size
        omega
      apply emit (recorded.entries.val.getD slot.val none)
      · simp only [exhausted, ite_true, slice_index _ slot none bound, bind_tc_ok]
      · simp only [EntryAt, ←show row = Rows.header recorded witness.source.val from rfl, exhausted, ite_true]
    | false =>
      by_cases earlier : slot < row.«end»
      · have bound : slot.val < recorded.entries.val.length := lt_of_lt_of_le earlier endBound
        apply emit (recorded.entries.val.getD slot.val none)
        · simp only [exhausted, Bool.false_eq_true, ite_false, earlier, ite_true,
            slice_index _ slot none bound, bind_tc_ok]
        · have earlierVal : slot.val < row.«end».val := earlier
          simp only [EntryAt, ←show row = Rows.header recorded witness.source.val from rfl, exhausted, Bool.false_eq_true, ite_false, earlierVal, ite_true]
      · by_cases equal : slot = row.«end»
        · apply emit (some (Slice.len recorded.prefixes))
          · simp only [exhausted, Bool.false_eq_true, ite_false, equal, lt_irrefl, ite_true, bind_tc_ok]
          · have equalVal := congrArg UScalar.val equal
            simp only [EntryAt, ←show row = Rows.header recorded witness.source.val from rfl, exhausted, Bool.false_eq_true, ite_false, equalVal, Nat.lt_irrefl, ite_true]
        · have afterEnd : row.«end».val < slot.val := by
            have unequal : slot.val ≠ row.«end».val := fun h => equal (UScalar.eq_of_val_eq h)
            change ¬slot.val < row.«end».val at earlier
            omega
          obtain ⟨offset, offsetRun, offsetValue⟩ := spec_imp_exists
            (Std.Usize.sub_spec (x := slot) (y := 1#usize) (by scalar_tac))
          have offsetVal : offset.val = slot.val - 1 := by simpa using offsetValue.1
          have bound : offset.val < recorded.entries.val.length := by
            change layout.entries.val = recorded.entries.val.length + if row.exhausted then 0 else 1 at size
            simp only [exhausted, Bool.false_eq_true, ite_false] at size
            omega
          apply emit (recorded.entries.val.getD offset.val none)
          · simp only [exhausted, Bool.false_eq_true, ite_false, earlier, equal, offsetRun,
              bind_tc_ok, slice_index _ offset none bound]
          · have unequal : slot.val ≠ row.«end».val := by omega
            have earlierVal : ¬slot.val < row.«end».val := earlier
            simp only [EntryAt, ←show row = Rows.header recorded witness.source.val from rfl, exhausted, Bool.false_eq_true, ite_false, earlierVal, unequal, offsetVal]
  · rintro ⟨current, currentPrefix, slot⟩ _ last
    change slot.val = layout.entries.val at last
    have stop : ¬slot < layout.entries := by change ¬slot.val < layout.entries.val; omega
    simp only [frontier.materialize.write_entries_loop.body, stop, ite_false]

end Intuit.Frontier.Materialize

/-- info: 'Intuit.Frontier.Materialize.EntryAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.EntryAt

/-- info: 'Intuit.Frontier.Materialize.write_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.write_entries
