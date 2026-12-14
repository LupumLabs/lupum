import ScopedProbe.Representation

namespace ScopedProbe

open Aeneas Aeneas.Std Result ControlFlow issy_scoped_probe

private theorem copy_scope_loop_exact (scope : Slice formula.Formula)
    (acc : alloc.vec.Vec formula.Formula) (index : Usize)
    (room : acc.val.length + (scope.val.length - index.val) ≤ 32) :
    ∃ output, scoped.copy_scope_loop scope acc index = ok output ∧
      output.val = acc.val ++ scope.val.drop index.val := by
  by_cases within : index.val < scope.val.length
  · obtain ⟨entry, indexed, entryValue⟩ := WP.spec_imp_exists
      (Slice.index_usize_spec scope index within)
    obtain ⟨extended, appended, extendedValue⟩ := WP.spec_imp_exists
      (alloc.vec.Vec.push_spec acc entry (by scalar_tac))
    obtain ⟨next, advanced, nextValue⟩ := WP.spec_imp_exists
      (Usize.add_spec (x := index) (y := 1#usize) (by
        have := scope.property
        scalar_tac))
    have nextNat : next.val = index.val + 1 := by simpa using nextValue
    have step : scoped.copy_scope_loop.body scope acc index = ok (.cont (extended, next)) := by
      simp [scoped.copy_scope_loop.body, Slice.len, within, indexed,
        formula.Formula.Insts.CoreCloneClone.clone, copy_tree_exact, appended, advanced]
    obtain ⟨output, tail, outputValue⟩ := copy_scope_loop_exact scope extended next (by
      simp only [extendedValue, List.length_append, List.length_singleton]
      omega)
    refine ⟨output, ?_, ?_⟩
    · rw [scoped.copy_scope_loop, loop.eq_1]
      simp only [step]
      exact tail
    · rw [outputValue, extendedValue, List.drop_eq_getElem_cons within, ← entryValue]
      simp [nextNat, List.append_assoc]
  · have empty : scope.val.drop index.val = [] := List.drop_eq_nil_of_le (by omega)
    have step : scoped.copy_scope_loop.body scope acc index = ok (.done acc) := by
      simp [scoped.copy_scope_loop.body, Slice.len, within]
    refine ⟨acc, ?_, by simp [empty]⟩
    rw [scoped.copy_scope_loop, loop.eq_1]
    simp only [step]
termination_by scope.val.length - index.val
decreasing_by all_goals omega

theorem copy_scope_exact (scope : Slice formula.Formula) (bounded : scope.val.length ≤ 32) :
    ∃ output, scoped.copy_scope scope = ok output ∧ output.val = scope.val := by
  simpa [scoped.copy_scope, alloc.vec.Vec.new] using copy_scope_loop_exact scope
    (alloc.vec.Vec.new formula.Formula) 0#usize (by simpa [alloc.vec.Vec.new] using bounded)

private theorem same_scope_loop_exact (left right : Slice formula.Formula) (index : Usize)
    (lengths : left.val.length = right.val.length) :
    scoped.same_scope_loop left right index =
      ok (decide (left.val.drop index.val = right.val.drop index.val)) := by
  by_cases within : index.val < left.val.length
  · obtain ⟨l, indexedLeft, leftValue⟩ := WP.spec_imp_exists
      (Slice.index_usize_spec left index within)
    obtain ⟨r, indexedRight, rightValue⟩ := WP.spec_imp_exists
      (Slice.index_usize_spec right index (by change index.val < right.val.length; omega))
    obtain ⟨next, advanced, nextValue⟩ := WP.spec_imp_exists
      (Usize.add_spec (x := index) (y := 1#usize) (by
        have := left.property
        scalar_tac))
    have nextNat : next.val = index.val + 1 := by simpa using nextValue
    have step : scoped.same_scope_loop.body left right index =
        if l = r then ok (.cont next) else ok (.done false) := by
      simp [scoped.same_scope_loop.body, Slice.len, within, indexedLeft, indexedRight,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        formula.Formula.Insts.CoreCmpPartialEqFormula.eq, same_tree_exact, advanced]
    rw [scoped.same_scope_loop, loop.eq_1, step]
    rw [List.drop_eq_getElem_cons within,
      List.drop_eq_getElem_cons (show index.val < right.val.length by omega),
      ← leftValue, ← rightValue]
    by_cases same : l = r
    · simp only [same, ↓reduceIte]
      change scoped.same_scope_loop left right next = _
      rw [same_scope_loop_exact left right next lengths]
      simp [nextNat]
    · simp [same]
  · have l : left.val.drop index.val = [] := List.drop_eq_nil_of_le (by omega)
    have r : right.val.drop index.val = [] := List.drop_eq_nil_of_le (by omega)
    have step : scoped.same_scope_loop.body left right index = ok (.done true) := by
      simp [scoped.same_scope_loop.body, Slice.len, within]
    rw [scoped.same_scope_loop, loop.eq_1, step]
    simp [l, r]
termination_by left.val.length - index.val
decreasing_by all_goals omega

theorem same_scope_exact (left right : Slice formula.Formula) :
    scoped.same_scope left right = ok (decide (left.val = right.val)) := by
  by_cases lengths : left.val.length = right.val.length
  · have same : left.len = right.len := UScalar.val_eq_imp _ _ lengths
    simpa [scoped.same_scope, same] using same_scope_loop_exact left right 0#usize lengths
  · have different : left.len ≠ right.len := by
      intro same
      exact lengths (congrArg UScalar.val same)
    have values : left.val ≠ right.val := fun same => lengths (congrArg List.length same)
    simp [scoped.same_scope, different, values]

theorem copy_exact (tree : scoped.Tree) : tree.copy = ok tree := by
  match tree with
  | .mk (.Variable slot) conclusion nodes depth =>
    rw [scoped.Tree.copy]
    simp [scoped.Tree.node, scoped.Tree.conclusion, scoped.Tree.nodes, scoped.Tree.depth,
      formula.Formula.Insts.CoreCloneClone.clone, copy_tree_exact]
  | .mk (.Introduce domain body) conclusion nodes depth =>
    rw [scoped.Tree.copy]
    simp only [scoped.Tree.node, scoped.Tree.conclusion, scoped.Tree.nodes, scoped.Tree.depth,
      formula.Formula.Insts.CoreCloneClone.clone, copy_tree_exact, copy_exact body, bind_tc_ok]
  | .mk (.Eliminate function argument) conclusion nodes depth =>
    rw [scoped.Tree.copy]
    simp only [scoped.Tree.node, scoped.Tree.conclusion, scoped.Tree.nodes, scoped.Tree.depth,
      formula.Formula.Insts.CoreCloneClone.clone, copy_tree_exact,
      copy_exact function, copy_exact argument, bind_tc_ok]
termination_by sizeOf tree

end ScopedProbe

/-- info: 'ScopedProbe.copy_scope_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.copy_scope_exact

/-- info: 'ScopedProbe.same_scope_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.same_scope_exact

/-- info: 'ScopedProbe.copy_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.copy_exact
