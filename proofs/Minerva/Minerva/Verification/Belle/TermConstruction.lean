import Minerva.Verification.Belle.TermErasure

/-! Actual scoped constructor successes preserve slot association and formula caches.
Scope admission includes unused entries, which can become introduction domains. -/

namespace Minerva.Verification.Belle.NamedFormula.TermConstruction

open Aeneas Aeneas.Std Result ControlFlow
open belle_named_formula
open TermErasure

noncomputable section

local instance : DecidableEq belle.formula.Formula := Classical.decEq _

/-- Formula admission for every scope entry, including currently unused slots. -/
def ScopeAdmitted (scope : List belle.formula.Formula) : Prop :=
  ∀ proposition ∈ scope, Admitted proposition

/-- Structural typing and scope admission; no erasure or support bound is included. -/
structure Typed (source : belle.term.Term) : Prop where
  scope : ScopeAdmitted source.scope.val
  tree : TreeTyping source.scope.val source.tree

theorem same_tree_exact (left right : belle.formula.Formula) :
    belle.formula.Formula.same_tree left right = ok (decide (left = right)) := by
  rw [KernelTransport.same_tree_result, Issy.same_tree_exact]
  simp only [KernelTransport.formula_eq_iff]

private theorem copy_scope_loop_exact (scope : Slice belle.formula.Formula)
    (acc : alloc.vec.Vec belle.formula.Formula) (index : Usize)
    (room : acc.val.length + (scope.val.length - index.val) ≤ Usize.max) :
    ∃ output, belle.term.copy_scope_loop scope acc index = ok output ∧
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
    have step : belle.term.copy_scope_loop.body scope acc index = ok (.cont (extended, next)) := by
      simp [belle.term.copy_scope_loop.body, Slice.len, within, indexed,
        KernelTransport.formula_clone_exact, appended, advanced]
    obtain ⟨output, tail, outputValue⟩ := copy_scope_loop_exact scope extended next (by
      simp only [extendedValue, List.length_append, List.length_singleton]
      omega)
    refine ⟨output, ?_, ?_⟩
    · rw [belle.term.copy_scope_loop, loop.eq_1]
      simp only [step]
      exact tail
    · rw [outputValue, extendedValue, List.drop_eq_getElem_cons within, ← entryValue]
      simp [nextNat, List.append_assoc]
  · have empty : scope.val.drop index.val = [] := List.drop_eq_nil_of_le (by omega)
    have step : belle.term.copy_scope_loop.body scope acc index = ok (.done acc) := by
      simp [belle.term.copy_scope_loop.body, Slice.len, within]
    refine ⟨acc, ?_, by simp [empty]⟩
    rw [belle.term.copy_scope_loop, loop.eq_1]
    simp only [step]
termination_by scope.val.length - index.val
decreasing_by all_goals omega

theorem copy_scope_exact (scope : Slice belle.formula.Formula) :
    ∃ output, belle.term.copy_scope scope = ok output ∧ output.val = scope.val := by
  simpa [belle.term.copy_scope, alloc.vec.Vec.new] using copy_scope_loop_exact scope
    (alloc.vec.Vec.new belle.formula.Formula) 0#usize (by simpa [alloc.vec.Vec.new] using scope.property)

theorem copy_scope_run (scope : Slice belle.formula.Formula) :
    belle.term.copy_scope scope = ok scope := by
  obtain ⟨output, run, value⟩ := copy_scope_exact scope
  have same : output = scope := Subtype.ext value
  exact run.trans (congrArg Result.ok same)

private theorem same_scope_loop_exact (left right : Slice belle.formula.Formula) (index : Usize)
    (lengths : left.val.length = right.val.length) :
    belle.term.same_scope_loop left right index =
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
    have step : belle.term.same_scope_loop.body left right index =
        if l = r then ok (.cont next) else ok (.done false) := by
      simp [belle.term.same_scope_loop.body, Slice.len, within, indexedLeft, indexedRight,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        belle.formula.Formula.Insts.CoreCmpPartialEqFormula.eq, same_tree_exact, advanced]
    rw [belle.term.same_scope_loop, loop.eq_1, step]
    rw [List.drop_eq_getElem_cons within,
      List.drop_eq_getElem_cons (show index.val < right.val.length by omega),
      ← leftValue, ← rightValue]
    by_cases same : l = r
    · simp only [same, ↓reduceIte]
      change belle.term.same_scope_loop left right next = _
      rw [same_scope_loop_exact left right next lengths]
      simp [nextNat]
    · simp [same]
  · have l : left.val.drop index.val = [] := List.drop_eq_nil_of_le (by omega)
    have r : right.val.drop index.val = [] := List.drop_eq_nil_of_le (by omega)
    have step : belle.term.same_scope_loop.body left right index = ok (.done true) := by
      simp [belle.term.same_scope_loop.body, Slice.len, within]
    rw [belle.term.same_scope_loop, loop.eq_1, step]
    simp [l, r]
termination_by left.val.length - index.val
decreasing_by all_goals omega

theorem same_scope_exact (left right : Slice belle.formula.Formula) :
    belle.term.same_scope left right = ok (decide (left.val = right.val)) := by
  by_cases lengths : left.val.length = right.val.length
  · have same : left.len = right.len := UScalar.val_eq_imp _ _ lengths
    simpa [belle.term.same_scope, same] using same_scope_loop_exact left right 0#usize lengths
  · have different : left.len ≠ right.len := by
      intro same
      exact lengths (congrArg UScalar.val same)
    have values : left.val ≠ right.val := fun same => lengths (congrArg List.length same)
    simp [belle.term.same_scope, different, values]

theorem copy_exact (tree : belle.term.Tree) : tree.copy = ok tree := by
  match tree with
  | .mk (.Variable slot) conclusion nodes depth =>
    rw [belle.term.Tree.copy]
    simp [belle.term.Tree.node, belle.term.Tree.conclusion, belle.term.Tree.nodes, belle.term.Tree.depth,
      KernelTransport.formula_clone_exact]
  | .mk (.Introduce domain body) conclusion nodes depth =>
    rw [belle.term.Tree.copy]
    simp only [belle.term.Tree.node, belle.term.Tree.conclusion, belle.term.Tree.nodes, belle.term.Tree.depth,
      KernelTransport.formula_clone_exact, copy_exact body, bind_tc_ok]
  | .mk (.Eliminate function argument) conclusion nodes depth =>
    rw [belle.term.Tree.copy]
    simp only [belle.term.Tree.node, belle.term.Tree.conclusion, belle.term.Tree.nodes, belle.term.Tree.depth,
      KernelTransport.formula_clone_exact,
      copy_exact function, copy_exact argument, bind_tc_ok]
termination_by sizeOf tree


/-- Successful scalar addition retains its natural-number value. -/
theorem add_returned (left right output : Usize) (returned : left + right = ok output) :
    output.val = left.val + right.val := by
  have exact := UScalar.add_equiv left right
  rw [returned] at exact
  exact exact.2.1

private theorem check_size_returned (nodes depth : Usize)
    (returned : belle.term.check_size nodes depth = ok (.Ok ())) :
    nodes.val ≤ 255 ∧ depth.val ≤ 32 := by
  simp only [belle.term.check_size, belle.term.MAX_NODES, belle.term.MAX_DEPTH] at returned
  split at returned
  · simp at returned
  · split at returned
    · simp at returned
    · constructor <;> scalar_tac

/-- Fields and rule equation recovered from the actual successful construction. -/
structure Introduced (domain : belle.formula.Formula) (body output : belle.term.Tree) : Prop where
  node : output.node = .Introduce domain body
  cached : domain.implies body.conclusion = ok (.Ok output.conclusion)
  nodes : output.nodes.val = body.nodes.val + 1
  depth : output.depth.val = body.depth.val + 1
  bounded : output.nodes.val ≤ 255 ∧ output.depth.val ≤ 32

theorem tree_introduce_returned (domain : belle.formula.Formula) (body output : belle.term.Tree)
    (returned : belle.term.Tree.introduce domain body = ok (.Ok output)) :
    Introduced domain body output := by
  rw [belle.term.Tree.introduce] at returned
  cases nodeRun : body.nodes + 1#usize with
  | fail error => simp [nodeRun] at returned
  | div => simp [nodeRun] at returned
  | ok nodes =>
    cases depthRun : body.depth + 1#usize with
    | fail error => simp [nodeRun, depthRun] at returned
    | div => simp [nodeRun, depthRun] at returned
    | ok depth =>
      cases checked : belle.term.check_size nodes depth with
      | fail error => simp [nodeRun, depthRun, checked] at returned
      | div => simp [nodeRun, depthRun, checked] at returned
      | ok result => cases result with
        | Err error => simp [nodeRun, depthRun, checked,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
        | Ok accepted =>
          cases accepted
          cases implied : domain.implies body.conclusion with
          | fail error => simp [nodeRun, depthRun, checked, implied,
              core.result.Result.Insts.CoreOpsTry.branch] at returned
          | div => simp [nodeRun, depthRun, checked, implied,
              core.result.Result.Insts.CoreOpsTry.branch] at returned
          | ok result => cases result with
            | Err error => simp [nodeRun, depthRun, checked, implied,
                core.result.Result.Insts.CoreOpsTry.branch] at returned
            | Ok conclusion =>
              simp only [nodeRun, depthRun, checked, implied, bind_tc_ok,
                core.result.Result.Insts.CoreOpsTry.branch,
                KernelTransport.formula_clone_exact, Result.ok.injEq,
                core.result.Result.Ok.injEq] at returned
              cases returned
              exact ⟨rfl, implied, by simpa using add_returned _ _ _ nodeRun,
                by simpa using add_returned _ _ _ depthRun, check_size_returned _ _ checked⟩

/-- Actual application caches and size fields, without input resource assumptions. -/
structure Eliminated (function argument output : belle.term.Tree) : Prop where
  node : output.node = .Eliminate function argument
  cached : function.conclusion.apply argument.conclusion = ok (.Ok output.conclusion)
  nodes : output.nodes.val = function.nodes.val + argument.nodes.val + 1
  depth : output.depth.val = 1 + max function.depth.val argument.depth.val
  bounded : output.nodes.val ≤ 255 ∧ output.depth.val ≤ 32

theorem tree_eliminate_returned (function argument output : belle.term.Tree)
    (returned : belle.term.Tree.eliminate function argument = ok (.Ok output)) :
    Eliminated function argument output := by
  rw [belle.term.Tree.eliminate] at returned
  cases applied : function.conclusion.apply argument.conclusion with
  | fail error => simp [applied] at returned
  | div => simp [applied] at returned
  | ok result => cases result with
    | Err error => cases error <;> simp [applied] at returned
    | Ok conclusion =>
      cases sumRun : function.nodes + argument.nodes with
      | fail error => simp [applied, sumRun] at returned
      | div => simp [applied, sumRun] at returned
      | ok sum =>
        cases nodeRun : sum + 1#usize with
        | fail error => simp [applied, sumRun, nodeRun] at returned
        | div => simp [applied, sumRun, nodeRun] at returned
        | ok nodes =>
          let deepest := if function.depth >= argument.depth then function.depth else argument.depth
          have deepestRun : (if function.depth >= argument.depth then ok function.depth
              else ok argument.depth : Result Usize) = ok deepest := by
            dsimp [deepest]
            split <;> rfl
          have deepestValue : deepest.val = max function.depth.val argument.depth.val := by
            dsimp [deepest]
            split <;> scalar_tac
          simp only [applied, sumRun, nodeRun, bind_tc_ok] at returned
          rw [deepestRun] at returned
          simp only [bind_tc_ok] at returned
          cases depthRun : 1#usize + deepest with
          | fail error => simp [depthRun] at returned
          | div => simp [depthRun] at returned
          | ok depth =>
            cases checked : belle.term.check_size nodes depth with
            | fail error => simp [depthRun, checked] at returned
            | div => simp [depthRun, checked] at returned
            | ok result => cases result with
              | Err error => simp [depthRun, checked,
                  core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
              | Ok accepted =>
                cases accepted
                simp only [depthRun, checked, bind_tc_ok,
                  core.result.Result.Insts.CoreOpsTry.branch, Result.ok.injEq,
                  core.result.Result.Ok.injEq] at returned
                cases returned
                refine ⟨rfl, applied, ?_, ?_, check_size_returned _ _ checked⟩
                · have hs := add_returned _ _ _ sumRun
                  have hn := add_returned _ _ _ nodeRun
                  simpa [hs] using hn
                · simpa [deepestValue] using add_returned _ _ _ depthRun

theorem tree_introduce_typed {scope domain body output} (typed : TreeTyping (domain :: scope) body)
    (admitted : Admitted domain)
    (returned : belle.term.Tree.introduce domain body = ok (.Ok output)) : TreeTyping scope output := by
  have fields := tree_introduce_returned domain body output returned
  cases output with
  | mk node conclusion nodes depth =>
    have shape : node = .Introduce domain body := fields.node
    cases shape
    exact .introduce typed admitted fields.cached

theorem tree_eliminate_typed {scope function argument output}
    (typedFunction : TreeTyping scope function) (typedArgument : TreeTyping scope argument)
    (returned : belle.term.Tree.eliminate function argument = ok (.Ok output)) : TreeTyping scope output := by
  have fields := tree_eliminate_returned function argument output returned
  cases output with
  | mk node conclusion nodes depth =>
    have shape : node = .Eliminate function argument := fields.node
    cases shape
    exact .eliminate typedFunction typedArgument fields.cached

theorem variable_returned (scope : Slice belle.formula.Formula) (slot : Usize)
    (output : belle.term.Term)
    (returned : belle.term.Term.variable scope slot = ok (.Ok output)) :
    output.scope.val = scope.val ∧ scope.val.length ≤ 32 ∧
      output.tree = .mk (.Variable slot) output.tree.conclusion 1#usize 1#usize ∧
      scope.val[slot.val]? = some output.tree.conclusion := by
  by_cases large : 32 < scope.val.length
  · simp [belle.term.Term.variable, Slice.len, belle.term.MAX_SCOPE, large] at returned
  · by_cases outside : scope.val.length ≤ slot.val
    · simp [belle.term.Term.variable, Slice.len, belle.term.MAX_SCOPE, large, outside] at returned
    · have within : slot.val < scope.val.length := by omega
      obtain ⟨entry, indexed, value⟩ := WP.spec_imp_exists (Slice.index_usize_spec scope slot within)
      simp only [belle.term.Term.variable, Slice.len, belle.term.MAX_SCOPE,
        show ¬scope.len > 32#usize from by scalar_tac,
        show ¬slot ≥ scope.len from by scalar_tac,
        ite_false, copy_scope_run, indexed, KernelTransport.formula_clone_exact,
        belle.term.Tree.variable, bind_tc_ok] at returned
      cases returned
      refine ⟨rfl, by omega, rfl, ?_⟩
      rw [List.getElem?_eq_getElem within]
      exact congrArg some value.symm

theorem variable_typed (scope : Slice belle.formula.Formula) (slot : Usize)
    (output : belle.term.Term) (admitted : ScopeAdmitted scope.val)
    (returned : belle.term.Term.variable scope slot = ok (.Ok output)) : Typed output := by
  obtain ⟨scopeEq, _, treeEq, lookup⟩ := variable_returned scope slot output returned
  refine ⟨by simpa only [scopeEq] using admitted, ?_⟩
  rw [treeEq]
  exact .hypothesis (by simpa only [scopeEq] using lookup)
    (admitted _ (List.mem_of_getElem? lookup))

/-- The tail view keeps exactly the remaining ordered positions. -/
theorem range_tail_run (values : alloc.vec.Vec belle.formula.Formula)
    (tail : Slice belle.formula.Formula) (nonempty : 1 ≤ values.val.length)
    (contents : values.val.drop 1 = tail.val) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice belle.formula.Formula)
      values ⟨1#usize⟩ = ok tail := by
  obtain ⟨actual, run, actualValue, _⟩ := WP.spec_imp_exists
    (alloc.vec.Vec.index_RangeFrom_spec values ⟨1#usize⟩ nonempty)
  have same : actual = tail := Subtype.ext (actualValue.trans contents)
  simpa only [same] using run

/-- Inversion recovers the bound head and the exact inner constructor call. -/
theorem introduce_returned (source output : belle.term.Term)
    (returned : belle.term.Term.introduce source = ok (.Ok output)) :
    ∃ domain, source.scope.val = domain :: output.scope.val ∧
      belle.term.Tree.introduce domain source.tree = ok (.Ok output.tree) := by
  cases context : source.scope.val with
  | nil =>
    simp [belle.term.Term.introduce, core.slice.Slice.is_empty, alloc.vec.Vec.deref, context] at returned
  | cons domain rest =>
    let tail : Slice belle.formula.Formula := ⟨rest, by
      have := source.scope.property
      simp only [context, List.length_cons] at this
      omega⟩
    have nonempty : core.slice.Slice.is_empty (alloc.vec.Vec.deref source.scope) = ok false := by
      simp [core.slice.Slice.is_empty, alloc.vec.Vec.deref, context]
    obtain ⟨head, indexed, value⟩ := WP.spec_imp_exists
      (alloc.vec.Vec.index_usize_spec source.scope 0#usize (by simp [context]))
    have selected : head = domain := by simpa [context] using value
    have tailRun := range_tail_run source.scope tail (by simp [context]) (by simp [context, tail])
    simp only [belle.term.Term.introduce, nonempty, Bool.false_eq_true, ite_false,
      alloc.vec.Vec.index_slice_index, indexed, selected, copy_exact, bind_tc_ok] at returned
    cases built : belle.term.Tree.introduce domain source.tree with
    | fail error => simp [built] at returned
    | div => simp [built] at returned
    | ok result => cases result with
      | Err error => simp [built, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
      | Ok tree =>
        simp only [built, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          tailRun, copy_scope_run] at returned
        cases returned
        exact ⟨domain, rfl, built⟩

theorem introduce_typed (source output : belle.term.Term) (typed : Typed source)
    (returned : belle.term.Term.introduce source = ok (.Ok output)) : Typed output := by
  obtain ⟨domain, context, built⟩ := introduce_returned source output returned
  refine ⟨?_, tree_introduce_typed (by simpa only [context] using typed.tree)
    (typed.scope domain (by simp [context])) built⟩
  intro proposition member
  exact typed.scope proposition (by simp [context, member])

theorem eliminate_returned (function argument output : belle.term.Term)
    (returned : belle.term.Term.eliminate function argument = ok (.Ok output)) :
    function.scope.val = argument.scope.val ∧ output.scope.val = function.scope.val ∧
      belle.term.Tree.eliminate function.tree argument.tree = ok (.Ok output.tree) := by
  rw [belle.term.Term.eliminate, same_scope_exact] at returned
  by_cases same : function.scope.val = argument.scope.val
  · simp only [alloc.vec.Vec.deref, same, decide_true, ite_true, bind_tc_ok, copy_exact] at returned
    cases built : belle.term.Tree.eliminate function.tree argument.tree with
    | fail error => simp [built] at returned
    | div => simp [built] at returned
    | ok result => cases result with
      | Err error => simp [built, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
      | Ok tree =>
        simp only [built, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, copy_scope_run] at returned
        cases returned
        exact ⟨same, same.symm, rfl⟩
  · simp [alloc.vec.Vec.deref, same] at returned

theorem eliminate_typed (function argument output : belle.term.Term)
    (typedFunction : Typed function) (typedArgument : Typed argument)
    (returned : belle.term.Term.eliminate function argument = ok (.Ok output)) : Typed output := by
  obtain ⟨same, scopeEq, built⟩ := eliminate_returned function argument output returned
  exact ⟨by simpa only [scopeEq] using typedFunction.scope,
    tree_eliminate_typed (by simpa only [scopeEq] using typedFunction.tree)
      (by simpa only [scopeEq, same] using typedArgument.tree) built⟩

theorem erased_returned (source : belle.term.Term) (output : belle.kernel.Theorem)
    (typed : Typed source) (returned : belle.term.Term.erase source = ok output) :
    Erased source.scope.val source.tree output :=
  term_returned source output typed.tree returned

end
end Minerva.Verification.Belle.NamedFormula.TermConstruction

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermConstruction.same_tree_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermConstruction.same_tree_exact

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermConstruction.copy_scope_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermConstruction.copy_scope_exact

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermConstruction.copy_scope_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermConstruction.copy_scope_run

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermConstruction.same_scope_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermConstruction.same_scope_exact

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermConstruction.copy_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermConstruction.copy_exact

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermConstruction.add_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermConstruction.add_returned

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermConstruction.tree_introduce_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermConstruction.tree_introduce_returned

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermConstruction.tree_eliminate_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermConstruction.tree_eliminate_returned

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermConstruction.tree_introduce_typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermConstruction.tree_introduce_typed

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermConstruction.tree_eliminate_typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermConstruction.tree_eliminate_typed

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermConstruction.variable_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermConstruction.variable_returned

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermConstruction.variable_typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermConstruction.variable_typed

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermConstruction.range_tail_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermConstruction.range_tail_run

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermConstruction.introduce_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermConstruction.introduce_returned

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermConstruction.introduce_typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermConstruction.introduce_typed

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermConstruction.eliminate_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermConstruction.eliminate_returned

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermConstruction.eliminate_typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermConstruction.eliminate_typed

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermConstruction.erased_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermConstruction.erased_returned
