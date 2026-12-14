import Intuit.Frontier.Materialize.Copy
import Intuit.Frontier.Materialize.Layout

/-! Generated headers close the candidate and shift only the affected row ends. -/

namespace Intuit.Frontier.Materialize

open Aeneas Aeneas.Std Result ControlFlow WP intuit

def PrefixAt (recorded : rows.Rows) (source : Std.Usize)
    (layout : frontier.materialize.FrontierLayout) (i : ℕ) (value : rows.RowPrefix) : Prop :=
  value.exhausted = true ∧ value.«end».val =
    if i < recorded.prefixes.val.length then
      (Rows.header recorded i).«end».val +
        if (Rows.header recorded source.val).exhausted = false ∧ source.val ≤ i then 1 else 0
    else layout.entries.val

private theorem extra_value (closed : Bool) (source world : Std.Usize) :
    (core.convert.num.FromUsizeBool.from
      (if decide (¬closed = true) then decide (world ≥ source) else false)).val =
      if closed = false ∧ source.val ≤ world.val then 1 else 0 := by
  have orderU : (world ≥ source) ↔ source.val ≤ world.val := Iff.rfl
  cases closed <;> by_cases order : source.val ≤ world.val <;>
    simp [core.convert.num.FromUsizeBool.from, orderU, order]

theorem write_prefixes (witness : frontier.FrontierWitness)
    (layout : frontier.materialize.FrontierLayout) (before : Slice rows.RowPrefix)
    (capacity : layout.worlds.val ≤ before.val.length)
    (source : witness.source.val < witness.subject.observation.reachability.rows.prefixes.val.length)
    (rowsValid : Rows.Valid witness.subject.observation.reachability.rows)
    (size : layout.entries.val = witness.subject.observation.reachability.rows.entries.val.length +
      if (Rows.header witness.subject.observation.reachability.rows witness.source.val).exhausted then 0 else 1) :
    ∃ after, frontier.materialize.write_prefixes witness layout before = ok after ∧
      Written ⟨0#usize, false⟩ before after layout.worlds.val
        (PrefixAt witness.subject.observation.reachability.rows witness.source layout) := by
  let recorded := witness.subject.observation.reachability.rows
  let pending := decide (¬(Rows.header recorded witness.source.val).exhausted = true)
  simp only [frontier.materialize.write_prefixes, presentation.Presentation.impl.reachability,
    reachability.Reachability.impl.rows, rows.Rows.impl.prefixes, bind_tc_ok,
    slice_index _ witness.source ⟨0#usize, false⟩ source]
  unfold frontier.materialize.write_prefixes_loop
  apply copy_loop (index := fun state => state.2.2) (output := Prod.fst)
    (stable := fun state => state.2.1 = pending)
  · exact capacity
  · rfl
  · rfl
  · rfl
  · rintro ⟨current, currentPending, world⟩ retained more inside
    change currentPending = pending at retained
    subst currentPending
    change world.val < layout.worlds.val at more
    change world.val < current.val.length at inside
    have more' : world < layout.worlds := more
    obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := world) (y := 1#usize) (by scalar_tac))
    by_cases known : world.val < recorded.prefixes.val.length
    · have known' : world < Slice.len recorded.prefixes := known
      let row := Rows.header recorded world.val
      let extra := core.convert.num.FromUsizeBool.from
        (if pending then decide (world ≥ witness.source) else false)
      have extraValue : extra.val =
          if (Rows.header recorded witness.source.val).exhausted = false ∧ witness.source.val ≤ world.val then 1 else 0 :=
        extra_value _ _ _
      have safe : row.«end».val + extra.val ≤ Usize.max := by
        have endBound : row.«end».val ≤ recorded.entries.val.length := (rowsValid.1 _ known).2
        have layoutBound : layout.entries.val ≤ Usize.max := by scalar_tac
        change layout.entries.val = recorded.entries.val.length +
          if (Rows.header recorded witness.source.val).exhausted then 0 else 1 at size
        rw [extraValue]
        by_cases affected : (Rows.header recorded witness.source.val).exhausted = false ∧ witness.source.val ≤ world.val
        · rw [if_pos affected]
          simp only [affected.1, Bool.false_eq_true, ite_false] at size
          omega
        · rw [if_neg affected]
          have extraNonnegative : recorded.entries.val.length ≤ layout.entries.val := by omega
          omega
      obtain ⟨ending, endRun, endValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := row.«end») (y := extra) safe)
      let value : rows.RowPrefix := ⟨ending, true⟩
      refine ⟨(current.setAtNat world.val value, pending, next), value, ?_, rfl, ?_, rfl, ?_⟩
      · change frontier.materialize.write_prefixes_loop.body witness.source layout recorded.prefixes
          recorded.entries current pending world = _
        simp only [frontier.materialize.write_prefixes_loop.body, more', ite_true,
          rows.Rows.worlds, rows.Rows.impl.prefixes, bind_tc_ok, known',
          slice_index _ world ⟨0#usize, false⟩ known]
        have branch : (do
            let b ← if pending then ok (decide (world ≥ witness.source)) else ok false
            let i ← lift (core.convert.num.FromUsizeBool.from b)
            let ending ← (Rows.header recorded world.val).«end» + i
            ok (pending, ending)) = ok (pending, ending) := by
          have er := endRun
          dsimp only [extra] at er
          by_cases p : pending = true
          · simp only [p, ite_true, bind_tc_ok, lift, row] at er ⊢
            rw [er]
            rfl
          · have closed : pending = false := Bool.eq_false_iff.mpr p
            simp only [closed, Bool.false_eq_true, ite_false, bind_tc_ok, lift, row] at er ⊢
            rw [er]
            rfl
        rw [branch]
        simp only [bind_tc_ok]
        change (do
          let updated ← Slice.update current world value
          let next ← world + 1#usize
          ok (cont (updated, pending, next))) = _
        rw [slice_update current world value inside]
        simp only [bind_tc_ok, nextRun]
      · simpa using nextValue
      · refine ⟨rfl, ?_⟩
        change ending.val = _
        rw [if_pos known]
        have endVal : ending.val = row.«end».val + extra.val := by simpa using endValue
        rw [endVal, extraValue]
    · have known' : ¬world < Slice.len recorded.prefixes := known
      let value : rows.RowPrefix := ⟨layout.entries, true⟩
      refine ⟨(current.setAtNat world.val value, pending, next), value, ?_, rfl, ?_, rfl, ?_⟩
      · change frontier.materialize.write_prefixes_loop.body witness.source layout recorded.prefixes
          recorded.entries current pending world = _
        simp only [frontier.materialize.write_prefixes_loop.body, more', ite_true,
          rows.Rows.worlds, bind_tc_ok, known', ite_false]
        change (do
          let updated ← Slice.update current world value
          let next ← world + 1#usize
          ok (cont (updated, pending, next))) = _
        rw [slice_update current world value inside]
        simp only [bind_tc_ok, nextRun]
      · simpa using nextValue
      · exact ⟨rfl, (if_neg known).symm⟩
  · rintro ⟨current, currentPending, world⟩ _ last
    change world.val = layout.worlds.val at last
    have stop : ¬world < layout.worlds := by change ¬world.val < layout.worlds.val; omega
    simp only [frontier.materialize.write_prefixes_loop.body, stop, ite_false]

end Intuit.Frontier.Materialize

/-- info: 'Intuit.Frontier.Materialize.PrefixAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.PrefixAt

/-- info: 'Intuit.Frontier.Materialize.write_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.write_prefixes
