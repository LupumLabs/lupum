import Issy.Formula

namespace Issy

open Aeneas Aeneas.Std Result issy_core

private theorem contains_loop_exact (hypotheses : Slice formula.Formula)
    (proposition : formula.Formula) (index : Usize) :
    kernel.contains_loop hypotheses proposition index =
      ok (decide (proposition ∈ hypotheses.val.drop index.val)) := by
  by_cases within : index.val < hypotheses.val.length
  · obtain ⟨entry, indexed, entryValue⟩ := WP.spec_imp_exists
      (Slice.index_usize_spec hypotheses index within)
    obtain ⟨next, advanced, nextValue⟩ := WP.spec_imp_exists
      (Usize.add_spec (x := index) (y := 1#usize) (by
        have := hypotheses.property
        scalar_tac))
    have nextNat : next.val = index.val + 1 := by simpa using nextValue
    have step : kernel.contains_loop.body hypotheses proposition index =
        if entry = proposition then ok (.done true) else ok (.cont next) := by
      simp [kernel.contains_loop.body, Slice.len, within, indexed,
        formula.Formula.Insts.CoreCmpPartialEqFormula.eq, same_tree_exact, advanced]
    rw [kernel.contains_loop, loop.eq_1, step]
    rw [List.drop_eq_getElem_cons within, ← entryValue]
    by_cases same : entry = proposition
    · simp [same]
    · simp only [same, ↓reduceIte]
      change kernel.contains_loop hypotheses proposition next = _
      rw [contains_loop_exact hypotheses proposition next]
      simp [nextNat, Ne.symm same]
  · have empty : hypotheses.val.drop index.val = [] := List.drop_eq_nil_of_le (by omega)
    have step : kernel.contains_loop.body hypotheses proposition index = ok (.done false) := by
      simp [kernel.contains_loop.body, Slice.len, within]
    rw [kernel.contains_loop, loop.eq_1, step]
    simp [empty]
termination_by hypotheses.val.length - index.val
decreasing_by all_goals omega

theorem contains_exact (hypotheses : Slice formula.Formula) (proposition : formula.Formula) :
    kernel.contains hypotheses proposition = ok (decide (proposition ∈ hypotheses.val)) := by
  simpa [kernel.contains] using contains_loop_exact hypotheses proposition 0#usize

private theorem introduce_loop_exact (source : alloc.vec.Vec formula.Formula)
    (premise : formula.Formula) (acc : alloc.vec.Vec formula.Formula) (index : Usize)
    (room : acc.val.length + (source.val.length - index.val) ≤ 32) :
    ∃ output, kernel.Theorem.introduce_loop source premise acc index = ok output ∧
      output.val = acc.val ++ (source.val.drop index.val).filter (· != premise) := by
  by_cases within : index.val < source.val.length
  · obtain ⟨entry, indexed, entryValue⟩ := WP.spec_imp_exists
      (alloc.vec.Vec.index_usize_spec source index within)
    obtain ⟨next, advanced, nextValue⟩ := WP.spec_imp_exists
      (Usize.add_spec (x := index) (y := 1#usize) (by
        have := source.property
        scalar_tac))
    have nextNat : next.val = index.val + 1 := by simpa using nextValue
    have different : core.cmp.PartialEq.ne.default
        formula.Formula.Insts.CoreCmpPartialEqFormula.eq entry premise =
        ok (decide (entry ≠ premise)) := by
      simp [core.cmp.PartialEq.ne.default,
        formula.Formula.Insts.CoreCmpPartialEqFormula.eq, same_tree_exact]
    by_cases same : entry = premise
    · simp only [same] at different
      have step : kernel.Theorem.introduce_loop.body source premise acc index =
          ok (.cont (acc, next)) := by
        simp [kernel.Theorem.introduce_loop.body, alloc.vec.Vec.len, within,
          indexed, different, same, advanced]
      obtain ⟨output, tail, outputValue⟩ := introduce_loop_exact source premise acc next (by omega)
      refine ⟨output, ?_, ?_⟩
      · rw [kernel.Theorem.introduce_loop, loop.eq_1]
        simp only [step]
        exact tail
      · rw [outputValue, List.drop_eq_getElem_cons within, ← entryValue]
        simp [same, nextNat]
    · obtain ⟨extended, appended, extendedValue⟩ := WP.spec_imp_exists
        (alloc.vec.Vec.push_spec acc entry (by scalar_tac))
      have step : kernel.Theorem.introduce_loop.body source premise acc index =
          ok (.cont (extended, next)) := by
        simp [kernel.Theorem.introduce_loop.body, alloc.vec.Vec.len, within,
          indexed, different, same, formula.Formula.Insts.CoreCloneClone.clone,
          copy_tree_exact, appended, advanced]
      obtain ⟨output, tail, outputValue⟩ := introduce_loop_exact source premise extended next (by
        simp only [extendedValue, List.length_append, List.length_singleton]
        omega)
      refine ⟨output, ?_, ?_⟩
      · rw [kernel.Theorem.introduce_loop, loop.eq_1]
        simp only [step]
        exact tail
      · rw [outputValue, extendedValue, List.drop_eq_getElem_cons within, ← entryValue]
        simp [same, nextNat, List.append_assoc]
  · have empty : source.val.drop index.val = [] := List.drop_eq_nil_of_le (by omega)
    have step : kernel.Theorem.introduce_loop.body source premise acc index = ok (.done acc) := by
      simp [kernel.Theorem.introduce_loop.body, alloc.vec.Vec.len, within]
    refine ⟨acc, ?_, by simp [empty]⟩
    rw [kernel.Theorem.introduce_loop, loop.eq_1]
    simp only [step]
termination_by source.val.length - index.val
decreasing_by all_goals omega

theorem filter_exact (source : alloc.vec.Vec formula.Formula) (premise : formula.Formula)
    (bounded : source.val.length ≤ 32) :
    ∃ output, kernel.Theorem.introduce_loop source premise
        (alloc.vec.Vec.new formula.Formula) 0#usize = ok output ∧
      output.val = source.val.filter (· != premise) := by
  simpa [alloc.vec.Vec.new] using introduce_loop_exact source premise
    (alloc.vec.Vec.new formula.Formula) 0#usize (by simpa [alloc.vec.Vec.new] using bounded)

end Issy

/-- info: 'Issy.contains_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.contains_exact

/-- info: 'Issy.filter_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.filter_exact
