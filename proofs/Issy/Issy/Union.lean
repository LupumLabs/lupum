import Issy.Contexts

namespace Issy

open Aeneas Aeneas.Std Result issy_core

/-- Keep the left context, then append each unseen right hypothesis on its first visit. -/
def stableUnion (left : List formula.Formula) : List formula.Formula → List formula.Formula
  | [] => left
  | entry :: rest => stableUnion (if entry ∈ left then left else left ++ [entry]) rest

namespace stableUnion

theorem length_left (left right : List formula.Formula) :
    left.length ≤ (stableUnion left right).length := by
  induction right generalizing left with
  | nil => exact Nat.le_refl _
  | cons entry rest ih =>
    rw [stableUnion]
    split
    · exact ih left
    · have := ih (left ++ [entry])
      simp only [List.length_append, List.length_singleton] at this
      omega

theorem member (left right : List formula.Formula) (proposition : formula.Formula) :
    proposition ∈ stableUnion left right ↔ proposition ∈ left ∨ proposition ∈ right := by
  induction right generalizing left with
  | nil => simp [stableUnion]
  | cons entry rest ih =>
    simp only [stableUnion]
    split
    · rw [ih]
      by_cases proposition = entry <;> simp_all
    · rw [ih]
      simp only [List.mem_append, List.mem_cons]
      tauto

theorem nodup {left right : List formula.Formula} (unique : left.Nodup) :
    (stableUnion left right).Nodup := by
  induction right generalizing left with
  | nil => exact unique
  | cons entry rest ih =>
    rw [stableUnion]
    split
    · exact ih unique
    · apply ih
      simpa using unique.concat (by assumption)

theorem of_nodup_right (left right : List formula.Formula) (unique : right.Nodup) :
    stableUnion left right = left ++ right.filter (fun entry => decide (entry ∉ left)) := by
  induction right generalizing left with
  | nil => simp [stableUnion]
  | cons entry rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    by_cases present : entry ∈ left
    · simp [stableUnion, present, ih left tail]
    · have filtered : rest.filter (fun item => decide (item ∉ left ++ [entry])) =
          rest.filter (fun item => decide (item ∉ left)) := by
        apply List.filter_congr
        intro item member
        have different : item ≠ entry := fun same => fresh (same ▸ member)
        simp [different]
      rw [stableUnion, if_neg present, ih (left ++ [entry]) tail, filtered]
      simp [present, List.append_assoc]

end stableUnion

private theorem merge_loop_exact (acc : alloc.vec.Vec formula.Formula)
    (additions : Slice formula.Formula) (index : Usize) (bounded : acc.val.length ≤ 32) :
    ∃ outcome, kernel.merge_loop acc additions index = ok outcome ∧
      match outcome with
      | .Ok output => output.val = stableUnion acc.val (additions.val.drop index.val) ∧
          output.val.length ≤ 32
      | .Err error => error = .HypothesisLimit ∧
          32 < (stableUnion acc.val (additions.val.drop index.val)).length := by
  by_cases within : index.val < additions.val.length
  · obtain ⟨entry, indexed, entryValue⟩ := WP.spec_imp_exists
      (Slice.index_usize_spec additions index within)
    obtain ⟨next, advanced, nextValue⟩ := WP.spec_imp_exists
      (Usize.add_spec (x := index) (y := 1#usize) (by
        have := additions.property
        scalar_tac))
    have nextNat : next.val = index.val + 1 := by simpa using nextValue
    have suffix : additions.val.drop index.val = entry :: additions.val.drop next.val := by
      rw [List.drop_eq_getElem_cons within, ← entryValue, nextNat]
    by_cases present : entry ∈ acc.val
    · have step : kernel.merge_loop.body additions acc index = ok (.cont (acc, next)) := by
        simp [kernel.merge_loop.body, Slice.len, within, indexed, contains_exact,
          alloc.vec.Vec.deref, present, advanced]
      obtain ⟨outcome, tail, exactOutput⟩ := merge_loop_exact acc additions next bounded
      refine ⟨outcome, ?_, ?_⟩
      · rw [kernel.merge_loop, loop.eq_1]
        simp only [step]
        exact tail
      · simpa [suffix, stableUnion, present] using exactOutput
    · by_cases full : acc.val.length = 32
      · have step : kernel.merge_loop.body additions acc index =
            ok (.done (.Err .HypothesisLimit)) := by
          simp [kernel.merge_loop.body, Slice.len, within, indexed, contains_exact,
            alloc.vec.Vec.deref, present, alloc.vec.Vec.len, kernel.MAX_HYPOTHESES, full]
        refine ⟨.Err .HypothesisLimit, ?_, rfl, ?_⟩
        · rw [kernel.merge_loop, loop.eq_1]
          simp only [step]
        · rw [suffix, stableUnion, if_neg present]
          have := stableUnion.length_left (acc.val ++ [entry]) (additions.val.drop next.val)
          simp only [List.length_append, List.length_singleton, full] at this
          omega
      · obtain ⟨extended, appended, extendedValue⟩ := WP.spec_imp_exists
          (alloc.vec.Vec.push_spec acc entry (by scalar_tac))
        have step : kernel.merge_loop.body additions acc index = ok (.cont (extended, next)) := by
          simp [kernel.merge_loop.body, Slice.len, within, indexed, contains_exact,
            alloc.vec.Vec.deref, present, alloc.vec.Vec.len, kernel.MAX_HYPOTHESES, full,
            formula.Formula.Insts.CoreCloneClone.clone, copy_tree_exact, appended, advanced]
        obtain ⟨outcome, tail, exactOutput⟩ := merge_loop_exact extended additions next (by
          simp only [extendedValue, List.length_append, List.length_singleton]
          omega)
        refine ⟨outcome, ?_, ?_⟩
        · rw [kernel.merge_loop, loop.eq_1]
          simp only [step]
          exact tail
        · simpa [suffix, stableUnion, present, extendedValue] using exactOutput
  · have empty : additions.val.drop index.val = [] := List.drop_eq_nil_of_le (by omega)
    have step : kernel.merge_loop.body additions acc index = ok (.done (.Ok acc)) := by
      simp [kernel.merge_loop.body, Slice.len, within]
    refine ⟨.Ok acc, ?_, by simp [empty, stableUnion], bounded⟩
    rw [kernel.merge_loop, loop.eq_1]
    simp only [step]
termination_by additions.val.length - index.val
decreasing_by all_goals omega

theorem merge_exact (left : alloc.vec.Vec formula.Formula) (right : Slice formula.Formula)
    (bounded : left.val.length ≤ 32) :
    ∃ outcome, kernel.merge left right = ok outcome ∧
      match outcome with
      | .Ok output => output.val = stableUnion left.val right.val ∧ output.val.length ≤ 32
      | .Err error => error = .HypothesisLimit ∧ 32 < (stableUnion left.val right.val).length := by
  simpa [kernel.merge] using merge_loop_exact left right 0#usize bounded

end Issy

/-- info: 'Issy.stableUnion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.stableUnion

/-- info: 'Issy.stableUnion.length_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.stableUnion.length_left

/-- info: 'Issy.stableUnion.member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.stableUnion.member

/-- info: 'Issy.stableUnion.nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.stableUnion.nodup

/-- info: 'Issy.stableUnion.of_nodup_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.stableUnion.of_nodup_right

/-- info: 'Issy.merge_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.merge_exact
