import Intuit.Frontier.Materialize.Entries
import Intuit.Frontier.Materialize.Prefixes

/-! The returned table satisfies the structural invariant of the Rust Rows type. -/

namespace Intuit.Frontier.Materialize

open Aeneas Aeneas.Std intuit

structure RowsMatch (recorded : rows.Rows) (source : Std.Usize)
    (layout : frontier.materialize.FrontierLayout) (candidate : rows.Rows) : Prop where
  worlds : candidate.prefixes.val.length = layout.worlds.val
  slots : candidate.entries.val.length = layout.entries.val
  headers : ∀ i, i < candidate.prefixes.val.length →
    PrefixAt recorded source layout i (Rows.header candidate i)
  entries : ∀ i, i < candidate.entries.val.length →
    EntryAt recorded source i (candidate.entries.val.getD i none)

private def shift (closed : Bool) (source i : ℕ) : ℕ :=
  if closed = false ∧ source ≤ i then 1 else 0

private theorem shift_le (closed : Bool) (source i : ℕ) :
    shift closed source i ≤ if closed then 0 else 1 := by
  cases closed <;> simp [shift]
  split <;> omega

private theorem shift_mono (closed : Bool) (source i j : ℕ) (order : i ≤ j) :
    shift closed source i ≤ shift closed source j := by
  unfold shift
  by_cases first : closed = false ∧ source ≤ i
  · rw [if_pos first, if_pos ⟨first.1, first.2.trans order⟩]
  · rw [if_neg first]
    exact Nat.zero_le _

theorem rows_valid (recorded : rows.Rows) (source : Std.Usize)
    (valid : Rows.Valid recorded) (inside : source.val < recorded.prefixes.val.length)
    (layout : frontier.materialize.FrontierLayout) (candidate : rows.Rows)
    (matched : RowsMatch recorded source layout candidate)
    (worlds : layout.worlds.val = recorded.prefixes.val.length +
      if (Rows.header recorded source.val).exhausted then 0 else 1)
    (slots : layout.entries.val = recorded.entries.val.length +
      if (Rows.header recorded source.val).exhausted then 0 else 1) : Rows.Valid candidate := by
  let closed := (Rows.header recorded source.val).exhausted
  have worldCount : candidate.prefixes.val.length = recorded.prefixes.val.length + if closed then 0 else 1 :=
    matched.worlds.trans worlds
  have slotCount : candidate.entries.val.length = recorded.entries.val.length + if closed then 0 else 1 :=
    matched.slots.trans slots
  have endEq (i : ℕ) (hi : i < candidate.prefixes.val.length) :
      (Rows.header candidate i).«end».val = if i < recorded.prefixes.val.length then
        (Rows.header recorded i).«end».val + shift closed source.val i else layout.entries.val :=
    (matched.headers i hi).2
  have endBound (i : ℕ) (hi : i < candidate.prefixes.val.length) :
      (Rows.header candidate i).«end».val ≤ candidate.entries.val.length := by
    rw [endEq i hi]
    by_cases known : i < recorded.prefixes.val.length
    · rw [if_pos known]
      have upper := (valid.1 i known).2
      have extra := shift_le closed source.val i
      omega
    · rw [if_neg known, matched.slots]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    refine ⟨?_, endBound i hi⟩
    by_cases zero : i = 0
    · simp only [Rows.boundary, zero, ite_true]
      exact Nat.zero_le _
    · have previous : i - 1 < candidate.prefixes.val.length := by omega
      simp only [Rows.boundary, zero, ite_false]
      by_cases known : i < recorded.prefixes.val.length
      · have previousKnown : i - 1 < recorded.prefixes.val.length := by omega
        rw [endEq i hi, if_pos known, endEq (i - 1) previous, if_pos previousKnown]
        have original := (valid.1 i known).1
        simp only [Rows.boundary, zero, ite_false] at original
        have shifted := shift_mono closed source.val (i - 1) i (by omega)
        omega
      · rw [endEq i hi, if_neg known, ← matched.slots]
        exact endBound (i - 1) previous
  · have nonempty : 0 < candidate.prefixes.val.length := by omega
    simp only [Rows.boundary, Nat.ne_of_gt nonempty, ite_false]
    have previous : candidate.prefixes.val.length - 1 < candidate.prefixes.val.length := by omega
    rw [endEq _ previous]
    by_cases sealed : closed = true
    · have sameWorlds : candidate.prefixes.val.length = recorded.prefixes.val.length := by
        simpa only [sealed, ite_true, Nat.add_zero] using worldCount
      have known : candidate.prefixes.val.length - 1 < recorded.prefixes.val.length := by omega
      rw [if_pos known]
      have original := valid.2.1
      simp only [Rows.boundary, Nat.ne_of_gt (show 0 < recorded.prefixes.val.length by omega), ite_false] at original
      simp only [shift, sealed, Bool.true_eq_false, false_and, ite_false, Nat.add_zero]
      simp only [sameWorlds, original, slotCount, sealed, ite_true, Nat.add_zero]
    · have pending : closed = false := Bool.eq_false_iff.mpr sealed
      have fresh : ¬candidate.prefixes.val.length - 1 < recorded.prefixes.val.length := by
        simp only [pending, Bool.false_eq_true, ite_false] at worldCount
        omega
      rw [if_neg fresh, matched.slots]
  · intro i hi target found
    have entry := matched.entries i hi
    change candidate.entries.val.getD i none = if closed then _ else _ at entry
    by_cases sealed : closed = true
    · simp only [sealed, ite_true] at entry
      have originalBound : i < recorded.entries.val.length := by
        simp only [sealed, ite_true, Nat.add_zero] at slotCount
        omega
      have targetBound := valid.2.2 i originalBound target (entry.symm.trans found)
      omega
    · have pending : closed = false := Bool.eq_false_iff.mpr sealed
      simp only [pending, Bool.false_eq_true, ite_false] at entry worldCount slotCount
      by_cases earlier : i < (Rows.header recorded source.val).«end».val
      · rw [if_pos earlier] at entry
        have bound := (valid.1 source.val inside).2
        have targetBound := valid.2.2 i (by omega) target (entry.symm.trans found)
        omega
      · rw [if_neg earlier] at entry
        by_cases equal : i = (Rows.header recorded source.val).«end».val
        · rw [if_pos equal] at entry
          have same := Option.some.inj (entry.symm.trans found)
          subst target
          change recorded.prefixes.val.length < candidate.prefixes.val.length
          omega
        · rw [if_neg equal] at entry
          have targetBound := valid.2.2 (i - 1) (by omega) target (entry.symm.trans found)
          omega

end Intuit.Frontier.Materialize

/-- info: 'Intuit.Frontier.Materialize.RowsMatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.RowsMatch

/-- info: 'Intuit.Frontier.Materialize.rows_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.rows_valid
