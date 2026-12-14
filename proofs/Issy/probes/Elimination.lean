import ScopedProbe.Operations

namespace ScopedProbe

open Aeneas Aeneas.Std Result issy_scoped_probe Minerva.Issy

def eliminationError (function argument : scoped.Tree) : Option scoped.Error :=
  match function.conclusion with
  | .mk (.Atom _) _ _ => some .NotFunction
  | .mk (.Implication premise _) _ _ =>
      if premise ≠ argument.conclusion then some .TypeMismatch
      else if 255 < function.nodes.val + argument.nodes.val + 1 then some .Nodes
      else if 32 < 1 + max function.depth.val argument.depth.val then some .Depth
      else none

theorem tree_eliminate_exact (function argument : scoped.Tree)
    (hf : function.nodes.val ≤ 255 ∧ function.depth.val ≤ 32)
    (ha : argument.nodes.val ≤ 255 ∧ argument.depth.val ≤ 32) :
    ∃ nodes depth : Usize,
      nodes.val = function.nodes.val + argument.nodes.val + 1 ∧
      depth.val = 1 + max function.depth.val argument.depth.val ∧
      scoped.Tree.eliminate function argument = (do
        let result ← function.conclusion.apply argument.conclusion
        match result with
        | .Err .NotImplication => ok (.Err .NotFunction)
        | .Err .PremiseMismatch => ok (.Err .TypeMismatch)
        | .Ok conclusion =>
            if 255 < nodes.val then ok (.Err .Nodes)
            else if 32 < depth.val then ok (.Err .Depth)
            else ok (.Ok (.mk (.Eliminate function argument) conclusion nodes depth)) :
        Result (core.result.Result scoped.Tree scoped.Error)) := by
  obtain ⟨sum, sumRun, sumValue⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := function.nodes) (y := argument.nodes) (by scalar_tac))
  obtain ⟨nodes, nodesRun, nodesValue⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := sum) (y := 1#usize) (by scalar_tac))
  let deepest := if function.depth >= argument.depth then function.depth else argument.depth
  have deepestValue : deepest.val = max function.depth.val argument.depth.val := by
    dsimp [deepest]
    split <;> scalar_tac
  have deepestRun : (if function.depth >= argument.depth then ok function.depth
      else ok argument.depth : Result Usize) = ok deepest := by
    dsimp [deepest]
    split <;> rfl
  obtain ⟨depth, depthRun, depthValue⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := 1#usize) (y := deepest) (by scalar_tac))
  refine ⟨nodes, depth, by scalar_tac, by scalar_tac, ?_⟩
  cases returned : function.conclusion.apply argument.conclusion with
  | fail error => simp [scoped.Tree.eliminate, returned]
  | div => simp [scoped.Tree.eliminate, returned]
  | ok result => cases result with
    | Err error => cases error <;> simp [scoped.Tree.eliminate, returned]
    | Ok conclusion =>
      simp only [scoped.Tree.eliminate, returned, sumRun, nodesRun, deepestRun, depthRun, bind_tc_ok]
      by_cases hn : 255 < nodes.val <;> by_cases hd : 32 < depth.val <;>
        simp [scoped.check_size, scoped.MAX_NODES, scoped.MAX_DEPTH, hn, hd] <;> rfl

structure Applied (function argument output : scoped.Tree) : Prop where
  application : function.conclusion.apply argument.conclusion = ok (.Ok output.conclusion)
  node : output.node = .Eliminate function argument
  nodes : output.nodes.val = function.nodes.val + argument.nodes.val + 1
  depth : output.depth.val = 1 + max function.depth.val argument.depth.val
  nodeBound : output.nodes.val ≤ 255
  depthBound : output.depth.val ≤ 32

theorem tree_eliminate_total (function argument : scoped.Tree)
    (hf : function.nodes.val ≤ 255 ∧ function.depth.val ≤ 32)
    (ha : argument.nodes.val ≤ 255 ∧ argument.depth.val ≤ 32) :
    ∃ outcome, scoped.Tree.eliminate function argument = ok outcome ∧
      match outcome with
      | .Ok output => Applied function argument output ∧ eliminationError function argument = none
      | .Err error => eliminationError function argument = some error := by
  obtain ⟨nodes, depth, hn, hd, run⟩ := tree_eliminate_exact function argument hf ha
  rw [run]
  cases shape : function.conclusion with
  | mk node fnodes fdepth => cases node with
    | Atom text =>
      exact ⟨.Err .NotFunction, by rw [apply_atom]; rfl, by simp [eliminationError, shape]⟩
    | Implication premise consequent =>
      rw [apply_implication]
      split
      next same =>
        simp only [bind_tc_ok]
        split
        next nodeExceeded =>
          exact ⟨.Err .Nodes, rfl,
            by simp only [eliminationError, shape, ne_eq, same, not_true_eq_false, if_false, ← hn, if_pos nodeExceeded]⟩
        next nodeWithin =>
          split
          next depthExceeded =>
            exact ⟨.Err .Depth, rfl,
              by simp only [eliminationError, shape, ne_eq, same, not_true_eq_false, if_false,
                ← hn, if_neg nodeWithin, ← hd, if_pos depthExceeded]⟩
          next depthWithin =>
            refine ⟨.Ok (.mk (.Eliminate function argument) consequent nodes depth), rfl, ?_, ?_⟩
            · exact ⟨by rw [shape, apply_implication, if_pos same]; rfl, rfl, hn, hd,
                by change nodes.val ≤ 255; omega, by change depth.val ≤ 32; omega⟩
            · simp only [eliminationError, shape, ne_eq, same, not_true_eq_false, if_false,
                ← hn, if_neg nodeWithin, ← hd, if_neg depthWithin]
      next different =>
        exact ⟨.Err .TypeMismatch, rfl, by simp [eliminationError, shape, different]⟩

theorem Applied.rep {Γ p q} {function argument output : scoped.Tree}
    {df : Derivation Γ (.imp p q)} {da : Derivation Γ p}
    (applied : Applied function argument output)
    (hf : TreeRep function df) (ha : TreeRep argument da) :
    TreeRep output (.eliminate df da) := by
  have valid := ResourceValid.apply_preserves hf.conclusion_valid applied.application
  have meaning := apply_return_shape _ _ _ applied.application
  rw [hf.conclusion_meaning, ha.conclusion_meaning] at meaning
  have conclusionMeaning := (Minerva.Issy.Formula.imp.inj meaning).2.symm
  cases output with
  | mk node conclusion nodes depth =>
    have shape := applied.node
    simp only [scoped.Tree.node] at shape
    subst node
    exact TreeRep.eliminate hf ha valid conclusionMeaning
      applied.nodes applied.depth applied.nodeBound applied.depthBound

def eliminateError (function argument : scoped.Term) : Option scoped.Error :=
  if function.scope.val ≠ argument.scope.val then some .ScopeMismatch
  else eliminationError function.tree argument.tree

theorem eliminate_exact (function argument : scoped.Term)
    (bounded : function.scope.val.length ≤ 32) :
    ∃ copied : alloc.vec.Vec formula.Formula, copied.val = function.scope.val ∧
      issy_scoped_probe.eliminate function argument =
        (if function.scope.val = argument.scope.val then (do
          let outcome ← scoped.Tree.eliminate function.tree argument.tree
          match outcome with
          | .Ok tree => ok (.Ok ⟨copied, tree⟩)
          | .Err error => ok (.Err error))
        else ok (.Err .ScopeMismatch) : Result (core.result.Result scoped.Term scoped.Error)) := by
  obtain ⟨copied, copyRun, copiedValue⟩ := copy_scope_exact (alloc.vec.Vec.deref function.scope) bounded
  refine ⟨copied, copiedValue, ?_⟩
  by_cases same : function.scope.val = argument.scope.val
  · have scopes : scoped.same_scope (alloc.vec.Vec.deref function.scope)
        (alloc.vec.Vec.deref argument.scope) = ok true := by
      simp [same_scope_exact, alloc.vec.Vec.deref, same]
    cases returned : scoped.Tree.eliminate function.tree argument.tree with
    | fail error => simp [issy_scoped_probe.eliminate, scoped.Term.eliminate, scopes,
        if_pos same, copy_exact, returned]
    | div => simp [issy_scoped_probe.eliminate, scoped.Term.eliminate, scopes,
        if_pos same, copy_exact, returned]
    | ok outcome => cases outcome <;>
        simp [issy_scoped_probe.eliminate, scoped.Term.eliminate, scopes,
          if_pos same, copy_exact, returned, copyRun] <;> rfl
  · simp [issy_scoped_probe.eliminate, scoped.Term.eliminate, same_scope_exact,
      alloc.vec.Vec.deref, same]

theorem eliminate_total (function argument : scoped.Term)
    (scopeBound : function.scope.val.length ≤ 32)
    (hf : function.tree.nodes.val ≤ 255 ∧ function.tree.depth.val ≤ 32)
    (ha : argument.tree.nodes.val ≤ 255 ∧ argument.tree.depth.val ≤ 32) :
    ∃ outcome, issy_scoped_probe.eliminate function argument = ok outcome ∧
      match outcome with
      | .Ok output => output.scope.val = function.scope.val ∧
          Applied function.tree argument.tree output.tree ∧ eliminateError function argument = none
      | .Err error => eliminateError function argument = some error := by
  obtain ⟨copied, copiedValue, run⟩ := eliminate_exact function argument scopeBound
  rw [run]
  split
  next same =>
    obtain ⟨outcome, returned, contract⟩ := tree_eliminate_total function.tree argument.tree hf ha
    rw [returned]
    cases outcome with
    | Err error =>
      exact ⟨.Err error, rfl, by simpa only [eliminateError, same, ne_self_iff_false, if_false] using contract⟩
    | Ok tree =>
      refine ⟨.Ok ⟨copied, tree⟩, rfl, copiedValue, contract.1, ?_⟩
      simpa only [eliminateError, same, ne_self_iff_false, if_false] using contract.2
  next different =>
    exact ⟨.Err .ScopeMismatch, rfl, by simp only [eliminateError, if_pos different]⟩

theorem eliminate_rep {Γ p q} (function argument : scoped.Term)
    (df : Derivation Γ (.imp p q)) (da : Derivation Γ p)
    (hf : ScopedRep function df) (ha : ScopedRep argument da) :
    ∃ outcome, issy_scoped_probe.eliminate function argument = ok outcome ∧
      match outcome with
      | .Ok output => ScopedRep output (.eliminate df da) ∧ eliminateError function argument = none
      | .Err error => eliminateError function argument = some error := by
  obtain ⟨outcome, returned, contract⟩ := eliminate_total function argument hf.bounded hf.tree.bounds ha.tree.bounds
  cases outcome with
  | Err error => exact ⟨.Err error, returned, contract⟩
  | Ok output =>
    obtain ⟨scope, applied, noError⟩ := contract
    exact ⟨.Ok output, returned, {
      scope := by simpa only [scope] using hf.scope
      formulas := by simpa only [scope] using hf.formulas
      bounded := by simpa only [scope] using hf.bounded
      tree := applied.rep hf.tree ha.tree
    }, noError⟩

theorem eliminate_refused_iff (function argument : scoped.Term)
    (scopeBound : function.scope.val.length ≤ 32)
    (hf : function.tree.nodes.val ≤ 255 ∧ function.tree.depth.val ≤ 32)
    (ha : argument.tree.nodes.val ≤ 255 ∧ argument.tree.depth.val ≤ 32) (error : scoped.Error) :
    issy_scoped_probe.eliminate function argument = ok (.Err error) ↔
      eliminateError function argument = some error := by
  obtain ⟨outcome, returned, contract⟩ := eliminate_total function argument scopeBound hf ha
  rw [returned]
  cases outcome with
  | Ok output => simp [contract.2.2]
  | Err actual => simp [contract]

theorem eliminate_accepts_iff (function argument : scoped.Term)
    (scopeBound : function.scope.val.length ≤ 32)
    (hf : function.tree.nodes.val ≤ 255 ∧ function.tree.depth.val ≤ 32)
    (ha : argument.tree.nodes.val ≤ 255 ∧ argument.tree.depth.val ≤ 32) :
    (∃ output, issy_scoped_probe.eliminate function argument = ok (.Ok output)) ↔
      eliminateError function argument = none := by
  obtain ⟨outcome, returned, contract⟩ := eliminate_total function argument scopeBound hf ha
  rw [returned]
  cases outcome with
  | Ok output => simp [contract.2.2]
  | Err actual => simp [contract]

theorem eliminate_typed_error {Γ p q} {function argument : scoped.Term}
    {df : Derivation Γ (.imp p q)} {da : Derivation Γ p}
    (hf : ScopedRep function df) (ha : ScopedRep argument da) :
    eliminateError function argument =
      if 255 < function.tree.nodes.val + argument.tree.nodes.val + 1 then some .Nodes
      else if 32 < 1 + max function.tree.depth.val argument.tree.depth.val then some .Depth
      else none := by
  have sameScope := hf.same_scope ha
  simp only [eliminateError, sameScope, ne_self_iff_false, if_false]
  have meaning := hf.tree.conclusion_meaning
  have valid := hf.tree.conclusion_valid
  cases shape : function.tree.conclusion with
  | mk node nodes depth => cases node with
    | Atom text => simp [shape, decode, toCore, Issy.decode] at meaning
    | Implication premise consequent =>
      rw [shape] at meaning valid
      have parts := Minerva.Issy.Formula.imp.inj meaning
      cases valid with
      | implication premiseValid _ =>
        have same := ResourceValid.decode_injective premiseValid ha.tree.conclusion_valid
          (parts.1.trans ha.tree.conclusion_meaning.symm)
        simp [eliminationError, shape, same]

end ScopedProbe

/-- info: 'ScopedProbe.eliminationError' does not depend on any axioms -/
#guard_msgs in
#print axioms ScopedProbe.eliminationError

/-- info: 'ScopedProbe.tree_eliminate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.tree_eliminate_exact

/-- info: 'ScopedProbe.Applied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.Applied

/-- info: 'ScopedProbe.tree_eliminate_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.tree_eliminate_total

/-- info: 'ScopedProbe.Applied.rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.Applied.rep

/-- info: 'ScopedProbe.eliminateError' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ScopedProbe.eliminateError

/-- info: 'ScopedProbe.eliminate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.eliminate_exact

/-- info: 'ScopedProbe.eliminate_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.eliminate_total

/-- info: 'ScopedProbe.eliminate_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.eliminate_rep

/-- info: 'ScopedProbe.eliminate_refused_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.eliminate_refused_iff

/-- info: 'ScopedProbe.eliminate_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.eliminate_accepts_iff

/-- info: 'ScopedProbe.eliminate_typed_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.eliminate_typed_error
