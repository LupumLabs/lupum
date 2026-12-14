import Minerva.Verification.Belle.TermConstruction

/-! Successful actual shifting and replacement preserve typing beneath arbitrary
binder prefixes. Recursive success supplies scalar equations, not support bounds. -/

namespace Minerva.Verification.Belle.NamedFormula.TermInstantiation

open Aeneas Aeneas.Std Result
open belle_named_formula
open TermErasure TermConstruction

universe u

set_option maxRecDepth 2048

noncomputable section

local instance : DecidableEq belle.formula.Formula := Classical.decEq _

private theorem lookup_insert (boundScope inserted suffix : List belle.formula.Formula)
    (index : Nat) :
    (boundScope ++ inserted ++ suffix)[if index < boundScope.length then index else index + inserted.length]? =
      (boundScope ++ suffix)[index]? := by
  by_cases below : index < boundScope.length
  · simp only [if_pos below, List.append_assoc, List.getElem?_append_left below]
  · rw [if_neg below, List.append_assoc]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    congr 1
    omega

/-- The insertion can be longer than the public root scope. Newly inserted free
positions are never used by the shifted argument. -/
theorem shift_returned {scope tree} (typed : TreeTyping scope tree)
    (boundScope inserted suffix : List belle.formula.Formula) (context : scope = boundScope ++ suffix)
    (cutoff amount : Usize) (cutoffValue : cutoff.val = boundScope.length)
    (amountValue : amount.val = inserted.length) (output : belle.term.Tree)
    (returned : belle.term.Tree.shift tree cutoff amount = ok (.Ok output)) :
    TreeTyping (boundScope ++ inserted ++ suffix) output ∧ output.conclusion = tree.conclusion := by
  induction typed generalizing boundScope suffix cutoff output with
  | @hypothesis scope slot conclusion nodes depth lookup admitted =>
    rw [context] at lookup
    rw [belle.term.Tree.shift] at returned
    simp only [belle.term.Tree.node, belle.term.Tree.conclusion] at returned
    by_cases below : slot.val < cutoff.val
    · simp only [show slot < cutoff from below, ite_true,
        KernelTransport.formula_clone_exact, bind_tc_ok, belle.term.Tree.variable] at returned
      cases returned
      refine ⟨.hypothesis ?_ admitted, rfl⟩
      have insertedLookup := lookup_insert boundScope inserted suffix slot.val
      simpa only [← cutoffValue, if_pos below] using insertedLookup.trans lookup
    · cases shiftedRun : slot + amount with
      | fail error => simp [show ¬slot < cutoff from below, shiftedRun] at returned
      | div => simp [show ¬slot < cutoff from below, shiftedRun] at returned
      | ok shifted =>
        have shiftedValue := add_returned slot amount shifted shiftedRun
        simp only [show ¬slot < cutoff from below, ite_false, shiftedRun,
          KernelTransport.formula_clone_exact, bind_tc_ok, belle.term.Tree.variable] at returned
        cases returned
        refine ⟨.hypothesis ?_ admitted, rfl⟩
        have insertedLookup := lookup_insert boundScope inserted suffix slot.val
        simpa only [← cutoffValue, if_neg below, ← amountValue, ← shiftedValue]
          using insertedLookup.trans lookup
  | @introduce scope domain body conclusion nodes depth typed admitted cached ih =>
    rw [belle.term.Tree.shift] at returned
    simp only [belle.term.Tree.node] at returned
    cases nextRun : cutoff + 1#usize with
    | fail error => simp [nextRun] at returned
    | div => simp [nextRun] at returned
    | ok next =>
      have nextValue := add_returned cutoff 1#usize next nextRun
      cases child : belle.term.Tree.shift body next amount with
      | fail error => simp [nextRun, child] at returned
      | div => simp [nextRun, child] at returned
      | ok result => cases result with
        | Err error => simp [nextRun, child, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
        | Ok shifted =>
          simp only [nextRun, child, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch] at returned
          obtain ⟨childTyped, childConclusion⟩ := ih (domain :: boundScope) suffix
            (by simp [context]) next (by simp only [List.length_cons]; simpa [cutoffValue] using nextValue)
            shifted child
          have fields := tree_introduce_returned domain shifted output returned
          refine ⟨tree_introduce_typed childTyped admitted returned, ?_⟩
          have same := fields.cached
          rw [childConclusion, cached] at same
          exact (core.result.Result.Ok.inj (Result.ok.inj same)).symm
  | @eliminate scope function argument conclusion nodes depth typedF typedA cached ihf iha =>
    rw [belle.term.Tree.shift] at returned
    simp only [belle.term.Tree.node] at returned
    cases first : belle.term.Tree.shift function cutoff amount with
    | fail error => simp [first] at returned
    | div => simp [first] at returned
    | ok result => cases result with
      | Err error => simp [first, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
      | Ok left =>
        cases second : belle.term.Tree.shift argument cutoff amount with
        | fail error => simp [first, second, core.result.Result.Insts.CoreOpsTry.branch] at returned
        | div => simp [first, second, core.result.Result.Insts.CoreOpsTry.branch] at returned
        | ok result => cases result with
          | Err error => simp [first, second, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
          | Ok right =>
            simp only [first, second, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch] at returned
            obtain ⟨leftTyped, leftConclusion⟩ := ihf boundScope suffix context cutoff cutoffValue left first
            obtain ⟨rightTyped, rightConclusion⟩ := iha boundScope suffix context cutoff cutoffValue right second
            have fields := tree_eliminate_returned left right output returned
            refine ⟨tree_eliminate_typed leftTyped rightTyped returned, ?_⟩
            have same := fields.cached
            rw [leftConclusion, rightConclusion, cached] at same
            exact (core.result.Result.Ok.inj (Result.ok.inj same)).symm

private theorem lookup_remove (boundScope suffix : List belle.formula.Formula)
    (domain : belle.formula.Formula) (index : Nat) (different : index ≠ boundScope.length) :
    (boundScope ++ suffix)[if index < boundScope.length then index else index - 1]? =
      (boundScope ++ domain :: suffix)[index]? := by
  by_cases below : index < boundScope.length
  · simp only [if_pos below, List.getElem?_append_left below]
  · rw [if_neg below, List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega), List.getElem?_cons]
    simp only [show index - boundScope.length ≠ 0 from by omega, ite_false]
    congr 1
    omega

/-- Replacement removes exactly the selected slot; shifting the argument keeps
its free slots outside the arbitrary local binder boundScope. -/
theorem replace_returned {scope tree} (typed : TreeTyping scope tree)
    (boundScope suffix : List belle.formula.Formula) (domain : belle.formula.Formula)
    (context : scope = boundScope ++ domain :: suffix)
    (argument : belle.term.Tree) (argumentTyped : TreeTyping suffix argument)
    (argumentConclusion : argument.conclusion = domain)
    (binder : Usize) (binderValue : binder.val = boundScope.length) (output : belle.term.Tree)
    (returned : belle.term.Tree.replace tree binder argument = ok (.Ok output)) :
    TreeTyping (boundScope ++ suffix) output ∧ output.conclusion = tree.conclusion := by
  induction typed generalizing boundScope binder output with
  | @hypothesis scope slot conclusion nodes depth lookup admitted =>
    rw [context] at lookup
    rw [belle.term.Tree.replace] at returned
    simp only [belle.term.Tree.node, belle.term.Tree.conclusion] at returned
    by_cases matching : slot = binder
    · simp only [matching, ite_true] at returned
      obtain ⟨shiftedTyped, shiftedConclusion⟩ := shift_returned argumentTyped [] boundScope suffix rfl
        0#usize binder rfl binderValue output returned
      have selected : domain = conclusion := by
        rw [matching, binderValue, List.getElem?_append_right le_rfl] at lookup
        simpa only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] using lookup
      exact ⟨shiftedTyped, shiftedConclusion.trans (argumentConclusion.trans selected)⟩
    · simp only [matching, ite_false] at returned
      have different : slot.val ≠ boundScope.length := by
        intro same
        exact matching (UScalar.eq_of_val_eq (same.trans binderValue.symm))
      by_cases below : slot.val < binder.val
      · simp only [show slot < binder from below, ite_true,
          KernelTransport.formula_clone_exact, bind_tc_ok, belle.term.Tree.variable] at returned
        cases returned
        refine ⟨.hypothesis ?_ admitted, rfl⟩
        have removedLookup := lookup_remove boundScope suffix domain slot.val different
        simpa only [← binderValue, if_pos below] using removedLookup.trans lookup
      · cases loweredRun : slot - 1#usize with
        | fail error => simp [show ¬slot < binder from below, loweredRun] at returned
        | div => simp [show ¬slot < binder from below, loweredRun] at returned
        | ok lowered =>
          have exact := UScalar.sub_equiv slot 1#usize
          rw [loweredRun] at exact
          have loweredValue : lowered.val = slot.val - 1 := by
            have value : slot.val = lowered.val + 1 := by simpa using exact.2.1
            omega
          simp only [show ¬slot < binder from below, ite_false, loweredRun,
            KernelTransport.formula_clone_exact, bind_tc_ok, belle.term.Tree.variable] at returned
          cases returned
          refine ⟨.hypothesis ?_ admitted, rfl⟩
          have removedLookup := lookup_remove boundScope suffix domain slot.val different
          simpa only [← binderValue, if_neg below, ← loweredValue] using removedLookup.trans lookup
  | @introduce scope localDomain body conclusion nodes depth typed admitted cached ih =>
    rw [belle.term.Tree.replace] at returned
    simp only [belle.term.Tree.node] at returned
    cases nextRun : binder + 1#usize with
    | fail error => simp [nextRun] at returned
    | div => simp [nextRun] at returned
    | ok next =>
      have nextValue := add_returned binder 1#usize next nextRun
      cases child : belle.term.Tree.replace body next argument with
      | fail error => simp [nextRun, child] at returned
      | div => simp [nextRun, child] at returned
      | ok result => cases result with
        | Err error => simp [nextRun, child, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
        | Ok replaced =>
          simp only [nextRun, child, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch] at returned
          obtain ⟨childTyped, childConclusion⟩ := ih (localDomain :: boundScope)
            (by simp [context]) next (by simp only [List.length_cons]; simpa [binderValue] using nextValue)
            replaced child
          have fields := tree_introduce_returned localDomain replaced output returned
          refine ⟨tree_introduce_typed childTyped admitted returned, ?_⟩
          have same := fields.cached
          rw [childConclusion, cached] at same
          exact (core.result.Result.Ok.inj (Result.ok.inj same)).symm
  | @eliminate scope function value conclusion nodes depth typedF typedA cached ihf iha =>
    rw [belle.term.Tree.replace] at returned
    simp only [belle.term.Tree.node] at returned
    cases first : belle.term.Tree.replace function binder argument with
    | fail error => simp [first] at returned
    | div => simp [first] at returned
    | ok result => cases result with
      | Err error => simp [first, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
      | Ok left =>
        cases second : belle.term.Tree.replace value binder argument with
        | fail error => simp [first, second, core.result.Result.Insts.CoreOpsTry.branch] at returned
        | div => simp [first, second, core.result.Result.Insts.CoreOpsTry.branch] at returned
        | ok result => cases result with
          | Err error => simp [first, second, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
          | Ok right =>
            simp only [first, second, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch] at returned
            obtain ⟨leftTyped, leftConclusion⟩ := ihf boundScope context binder binderValue left first
            obtain ⟨rightTyped, rightConclusion⟩ := iha boundScope context binder binderValue right second
            have fields := tree_eliminate_returned left right output returned
            refine ⟨tree_eliminate_typed leftTyped rightTyped returned, ?_⟩
            have same := fields.cached
            rw [leftConclusion, rightConclusion, cached] at same
            exact (core.result.Result.Ok.inj (Result.ok.inj same)).symm

/-- Actual success establishes the scope and type checks before replacement. -/
theorem instantiate_returned (source argument output : belle.term.Term)
    (returned : belle.term.Term.instantiate source argument = ok (.Ok output)) :
    source.scope.val = argument.tree.conclusion :: argument.scope.val ∧
      output.scope.val = argument.scope.val ∧
      belle.term.Tree.replace source.tree 0#usize argument.tree = ok (.Ok output.tree) := by
  cases context : source.scope.val with
  | nil =>
    simp [belle.term.Term.instantiate, core.slice.Slice.is_empty, alloc.vec.Vec.deref, context] at returned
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
    have eta : belle.term.Tree.mk argument.tree.node argument.tree.conclusion
        argument.tree.nodes argument.tree.depth = argument.tree := by cases argument.tree; rfl
    simp only [belle.term.Term.instantiate, nonempty, Bool.false_eq_true, ite_false,
      tailRun, same_scope_exact, bind_tc_ok] at returned
    by_cases same : rest = argument.scope.val
    · simp only [tail, alloc.vec.Vec.deref, same, decide_true, ite_true,
        alloc.vec.Vec.index_slice_index, indexed, selected, bind_tc_ok,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        belle.formula.Formula.Insts.CoreCmpPartialEqFormula.eq, same_tree_exact, eta] at returned
      by_cases sameType : domain = argument.tree.conclusion
      · simp only [sameType, decide_true] at returned
        cases replaced : belle.term.Tree.replace source.tree 0#usize argument.tree with
        | fail error => simp [replaced] at returned
        | div => simp [replaced] at returned
        | ok result => cases result with
          | Err error => simp [replaced, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at returned
          | Ok tree =>
            simp only [replaced, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, copy_scope_run] at returned
            cases returned
            exact ⟨by simp only [sameType, same], rfl, rfl⟩
      · simp [sameType] at returned
    · simp [tail, alloc.vec.Vec.deref, same] at returned

theorem instantiate_tree_typed (source argument output : belle.term.Term)
    (sourceTyped : TreeTyping source.scope.val source.tree)
    (argumentTyped : TreeTyping argument.scope.val argument.tree)
    (returned : belle.term.Term.instantiate source argument = ok (.Ok output)) :
    TreeTyping output.scope.val output.tree ∧ output.tree.conclusion = source.tree.conclusion := by
  obtain ⟨context, scopeEq, replaced⟩ := instantiate_returned source argument output returned
  obtain ⟨typed, conclusion⟩ := replace_returned sourceTyped [] argument.scope.val
    argument.tree.conclusion context argument.tree argumentTyped rfl 0#usize rfl output.tree replaced
  exact ⟨by simpa only [List.nil_append, scopeEq] using typed, conclusion⟩

theorem instantiate_typed (source argument output : belle.term.Term)
    (sourceTyped : Typed source) (argumentTyped : Typed argument)
    (returned : belle.term.Term.instantiate source argument = ok (.Ok output)) :
    Typed output ∧ output.tree.conclusion = source.tree.conclusion := by
  obtain ⟨_, scopeEq, _⟩ := instantiate_returned source argument output returned
  obtain ⟨typed, conclusion⟩ := instantiate_tree_typed source argument output
    sourceTyped.tree argumentTyped.tree returned
  exact ⟨⟨by simpa only [scopeEq] using argumentTyped.scope, typed⟩, conclusion⟩

/-- Construction and successful erasure refer to the same actual returned term.
No erasure-completion or native-constructor-origin premise is inferred. -/
theorem instantiate_erased_returned (source argument instantiated : belle.term.Term)
    (output : belle.kernel.Theorem) (sourceTyped : Typed source) (argumentTyped : Typed argument)
    (constructed : belle.term.Term.instantiate source argument = ok (.Ok instantiated))
    (erased : belle.term.Term.erase instantiated = ok output) :
    Erased instantiated.scope.val instantiated.tree output ∧
      instantiated.scope.val = argument.scope.val ∧ output.conclusion = source.tree.conclusion := by
  obtain ⟨typed, conclusion⟩ := instantiate_typed source argument instantiated sourceTyped argumentTyped constructed
  have association := erased_returned instantiated output typed erased
  exact ⟨association, (instantiate_returned source argument instantiated constructed).2.1,
    association.conclusion.trans conclusion⟩

/-- The constructed term supplies the structural premise to the existing
interpretation contract; forcing still consumes every emitted hypothesis root. -/
theorem interpret_instantiated_forcing [primitives : _root_.Belle.NamedFormula.Primitives]
    (source argument instantiated : belle.term.Term) (output : belle.kernel.Theorem)
    (sourceTyped : Typed source) (argumentTyped : Typed argument)
    (constructed : belle.term.Term.instantiate source argument = ok (.Ok instantiated))
    (erased : belle.term.Term.erase instantiated = ok output)
    (vocabulary : belle.interpretation.Vocabulary)
    (before after : Slice intuit.formula.Node) (limits : intuit.error.Limits)
    (targets : List (Minerva.Issy.Formula (Fin vocabulary.names.val.length)))
    (conclusion : Minerva.Issy.Formula (Fin vocabulary.names.val.length)) (work : Nat)
    (owner : belle.interpretation.Interpretation) (unique : vocabulary.names.val.Nodup)
    (inputs : ResolvedFormulas primitives.deref vocabulary.names output.hypotheses.val targets)
    (resolved : Resolved primitives.deref vocabulary.names (decoded output.conclusion) conclusion work)
    (returned : belle.interpretation.Subject.interpret (.Theorem output) vocabulary before limits =
      ok (.Ok owner, after)) {W : Type u} [Preorder W] :
    ∃ association : Erased instantiated.scope.val instantiated.tree output,
      ∃ verified : TheoremInterpretation output vocabulary before after limits targets conclusion owner,
        ∀ (model : MinervaOrder.Intuitionistic.Model W (Fin vocabulary.names.val.length)) (world : W),
          (∀ root ∈ owner.roots.val, ∀ bound : root.val < owner.formula.nodes.val.length,
            model.Forces world ((Intuit.Formula.program owner.formula.nodes verified.valid owner.formula.nodes.val.length
              le_rfl).formulas ⟨root.val, bound⟩)) →
          model.Forces world ((Intuit.Formula.program owner.formula.nodes verified.valid owner.formula.nodes.val.length
            le_rfl).formulas ⟨owner.formula.nodes.val.length - 1, by have := verified.nonempty; omega⟩) := by
  have typed := (instantiate_typed source argument instantiated sourceTyped argumentTyped constructed).1
  exact interpret_erased_forcing instantiated output typed.tree erased vocabulary before after limits
    targets conclusion work owner unique inputs resolved returned

end
end Minerva.Verification.Belle.NamedFormula.TermInstantiation

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermInstantiation.shift_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermInstantiation.shift_returned

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermInstantiation.replace_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermInstantiation.replace_returned

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermInstantiation.instantiate_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermInstantiation.instantiate_returned

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermInstantiation.instantiate_tree_typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermInstantiation.instantiate_tree_typed

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermInstantiation.instantiate_typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermInstantiation.instantiate_typed

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermInstantiation.instantiate_erased_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermInstantiation.instantiate_erased_returned

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermInstantiation.interpret_instantiated_forcing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermInstantiation.interpret_instantiated_forcing
