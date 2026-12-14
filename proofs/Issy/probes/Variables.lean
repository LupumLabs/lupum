import ScopedProbe.Operations

namespace ScopedProbe

open Aeneas Aeneas.Std Result issy_scoped_probe Minerva.Issy

theorem variable_total (scope : Slice formula.Formula) (index : Usize) :
    ∃ outcome, select_variable scope index = ok outcome ∧
      match outcome with
      | .Err .ScopeLimit => 32 < scope.val.length
      | .Err .Unbound => scope.val.length ≤ 32 ∧ scope.val.length ≤ index.val
      | .Err _ => False
      | .Ok term => scope.val.length ≤ 32 ∧ term.scope.val = scope.val ∧
          ∃ conclusion, scope.val[index.val]? = some conclusion ∧
            term.tree = .mk (.Variable index) conclusion 1#usize 1#usize := by
  by_cases oversized : 32 < scope.val.length
  · exact ⟨.Err .ScopeLimit, by simp [select_variable, scoped.Term.variable,
      scoped.MAX_SCOPE, Slice.len, oversized], oversized⟩
  · by_cases outside : scope.val.length ≤ index.val
    · exact ⟨.Err .Unbound, by simp [select_variable, scoped.Term.variable,
        scoped.MAX_SCOPE, Slice.len, oversized, outside], by omega, outside⟩
    · obtain ⟨copied, copyRun, same⟩ := copy_scope_exact scope (by omega)
      obtain ⟨conclusion, indexed, selected⟩ := WP.spec_imp_exists
        (Slice.index_usize_spec scope index (by change index.val < scope.val.length; omega))
      refine ⟨.Ok ⟨copied, .mk (.Variable index) conclusion 1#usize 1#usize⟩, ?_,
        by omega, same, conclusion, ?_, rfl⟩
      · simp [select_variable, scoped.Term.variable, scoped.MAX_SCOPE, Slice.len,
          oversized, outside, copyRun, indexed, formula.Formula.Insts.CoreCloneClone.clone,
          copy_tree_exact, scoped.Tree.variable]
      · rw [List.getElem?_eq_getElem (by omega), selected]

theorem variable_scope_limit_iff (scope : Slice formula.Formula) (index : Usize) :
    select_variable scope index = ok (.Err .ScopeLimit) ↔ 32 < scope.val.length := by
  constructor
  · intro returned
    obtain ⟨outcome, run, contract⟩ := variable_total scope index
    rw [returned] at run
    cases run
    exact contract
  · intro oversized
    simp [select_variable, scoped.Term.variable, scoped.MAX_SCOPE, Slice.len, oversized]

theorem variable_unbound_iff (scope : Slice formula.Formula) (index : Usize) :
    select_variable scope index = ok (.Err .Unbound) ↔
      scope.val.length ≤ 32 ∧ scope.val.length ≤ index.val := by
  constructor
  · intro returned
    obtain ⟨outcome, run, contract⟩ := variable_total scope index
    rw [returned] at run
    cases run
    exact contract
  · rintro ⟨bounded, outside⟩
    have oversized : ¬32 < scope.val.length := by omega
    simp [select_variable, scoped.Term.variable, scoped.MAX_SCOPE, Slice.len, oversized, outside]

theorem variable_rep (scope : Slice formula.Formula) (index : Usize)
    (valid : ∀ proposition ∈ scope.val, ResourceValid proposition)
    (bounded : scope.val.length ≤ 32) {p : Minerva.Issy.Formula String}
    (slot : Variable (scope.val.map decode) p) (offset : index.val = position slot) :
    ∃ term, select_variable scope index = ok (.Ok term) ∧ ScopedRep term (.hypothesis slot) := by
  have within : index.val < scope.val.length := by
    have bound := position_bound slot
    simpa [List.length_map, ← offset] using bound
  obtain ⟨outcome, returned, contract⟩ := variable_total scope index
  cases outcome with
  | Err error => cases error <;> simp_all <;> omega
  | Ok term =>
    obtain ⟨_, context, conclusion, selected, tree⟩ := contract
    have typed := position_lookup slot
    rw [← offset, List.getElem?_map, selected] at typed
    simp only [Option.map_some, Option.some.injEq] at typed
    refine ⟨term, returned, ?_⟩
    exact {
      scope := by rw [context]
      formulas := by simpa only [context] using valid
      bounded := context ▸ bounded
      tree := by
        rw [tree]
        exact .hypothesis (valid conclusion (List.mem_of_getElem? selected)) typed offset
    }

end ScopedProbe

/-- info: 'ScopedProbe.variable_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.variable_total

/-- info: 'ScopedProbe.variable_scope_limit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.variable_scope_limit_iff

/-- info: 'ScopedProbe.variable_unbound_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.variable_unbound_iff

/-- info: 'ScopedProbe.variable_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.variable_rep
