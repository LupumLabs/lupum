import ScopedProbe.Funs
import Issy.Resources

namespace ScopedProbe

open Aeneas Aeneas.Std Result issy_scoped_probe

deriving instance DecidableEq for formula.Node, formula.Formula

/-- The two extraction roots retain distinct nominal types for the same Rust formula. -/
def toCore : formula.Formula → issy_core.formula.Formula
  | .mk (.Atom atom) nodes depth => .mk (.Atom atom) nodes depth
  | .mk (.Implication premise consequent) nodes depth =>
      .mk (.Implication (toCore premise) (toCore consequent)) nodes depth

def decode (proposition : formula.Formula) : Minerva.Issy.Formula String :=
  Issy.decode (toCore proposition)

abbrev ResourceValid (proposition : formula.Formula) := Issy.ResourceValid (toCore proposition)

@[simp] theorem toCore_nodes (proposition : formula.Formula) :
    (toCore proposition).nodes = proposition.nodes := by
  cases proposition with | mk node _ _ => cases node <;> rfl

@[simp] theorem toCore_depth (proposition : formula.Formula) :
    (toCore proposition).depth = proposition.depth := by
  cases proposition with | mk node _ _ => cases node <;> rfl

theorem toCore_injective : Function.Injective toCore := by
  intro left right same
  match left, right with
  | .mk (.Atom _) _ _, .mk (.Atom _) _ _ => simpa [toCore] using same
  | .mk (.Atom _) _ _, .mk (.Implication _ _) _ _ => simp [toCore] at same
  | .mk (.Implication _ _) _ _, .mk (.Atom _) _ _ => simp [toCore] at same
  | .mk (.Implication p q) n d, .mk (.Implication r s) m e =>
    simp only [toCore, issy_core.formula.Formula.mk.injEq,
      issy_core.formula.Node.Implication.injEq] at same
    obtain ⟨⟨hp, hq⟩, hn, hd⟩ := same
    have pr := toCore_injective hp
    have qs := toCore_injective hq
    subst r s m e
    rfl
termination_by left => sizeOf left

theorem copy_tree_exact (proposition : formula.Formula) :
    proposition.copy_tree = ok proposition := by
  match proposition with
  | .mk (.Atom atom) nodes depth =>
    rw [formula.Formula.copy_tree]
    rfl
  | .mk (.Implication premise consequent) nodes depth =>
    rw [formula.Formula.copy_tree]
    simp only [formula.Formula.node, formula.Formula.nodes, formula.Formula.depth,
      copy_tree_exact premise, copy_tree_exact consequent, bind_tc_ok]
termination_by sizeOf proposition

theorem same_tree_exact (left right : formula.Formula) :
    left.same_tree right = ok (decide (left = right)) := by
  match left, right with
  | .mk (.Atom a) n d, .mk (.Atom b) m e =>
    rw [formula.Formula.same_tree]
    by_cases a = b <;> by_cases n = m <;> by_cases d = e <;>
      simp_all [formula.Formula.node, formula.Formula.nodes, formula.Formula.depth,
        alloc.string.String.Insts.CoreCmpPartialEqString.eq]
  | .mk (.Atom _) _ _, .mk (.Implication _ _) _ _ =>
    rw [formula.Formula.same_tree]
    simp [formula.Formula.node]
  | .mk (.Implication _ _) _ _, .mk (.Atom _) _ _ =>
    rw [formula.Formula.same_tree]
    simp [formula.Formula.node]
  | .mk (.Implication p q) n d, .mk (.Implication r s) m e =>
    rw [formula.Formula.same_tree]
    have hp := same_tree_exact p r
    have hq := same_tree_exact q s
    by_cases p = r <;> by_cases q = s <;> by_cases n = m <;> by_cases d = e <;>
      simp_all [formula.Formula.node, formula.Formula.nodes, formula.Formula.depth]
termination_by sizeOf left

theorem implies_return_shape (premise consequent returned : formula.Formula)
    (accepted : premise.implies consequent = ok (.Ok returned)) :
    decode returned = .imp (decode premise) (decode consequent) := by
  simp only [formula.Formula.implies, formula.Formula.Insts.CoreCloneClone.clone,
    copy_tree_exact, bind_tc_ok] at accepted
  cases first : 1#usize + premise.nodes <;> simp_all
  rename_i sum
  cases second : sum + consequent.nodes <;> simp_all
  split at accepted
  · cases third : 1#usize + premise.depth <;> simp_all
    split at accepted <;> simp_all
    split at accepted <;> simp_all
    cases accepted
    rfl
  · cases third : 1#usize + consequent.depth <;> simp_all
    split at accepted <;> simp_all
    split at accepted <;> simp_all
    cases accepted
    rfl

theorem apply_atom (atom : String) (nodes depth : Usize) (argument : formula.Formula) :
    (formula.Formula.mk (.Atom atom) nodes depth).apply argument =
      ok (.Err .NotImplication) := by
  rw [formula.Formula.apply]
  rfl

theorem apply_implication (premise consequent argument : formula.Formula) (nodes depth : Usize) :
    (formula.Formula.mk (.Implication premise consequent) nodes depth).apply argument =
      if premise = argument then ok (.Ok consequent) else ok (.Err .PremiseMismatch) := by
  rw [formula.Formula.apply]
  simp [formula.Formula.node, same_tree_exact, copy_tree_exact]

theorem apply_return_shape (function argument returned : formula.Formula)
    (accepted : function.apply argument = ok (.Ok returned)) :
    decode function = .imp (decode argument) (decode returned) := by
  match function with
  | .mk (.Atom atom) nodes depth => simp [apply_atom] at accepted
  | .mk (.Implication premise consequent) nodes depth =>
    rw [apply_implication] at accepted
    split at accepted
    next same =>
      cases same
      cases accepted
      rfl
    next => simp at accepted

namespace ResourceValid

theorem bounds {proposition : formula.Formula} (valid : ResourceValid proposition) :
    proposition.nodes.val ≤ 255 ∧ proposition.depth.val ≤ 32 := by
  simpa only [toCore_nodes, toCore_depth] using Issy.ResourceValid.bounds valid

theorem decode_injective {left right : formula.Formula}
    (hl : ResourceValid left) (hr : ResourceValid right) (same : decode left = decode right) :
    left = right := toCore_injective (Issy.ResourceValid.decode_injective hl hr same)

theorem implies_exact {premise consequent : formula.Formula}
    (hp : ResourceValid premise) (hq : ResourceValid consequent) :
    ∃ nodes depth : Usize,
      nodes.val = 1 + premise.nodes.val + consequent.nodes.val ∧
      depth.val = 1 + max premise.depth.val consequent.depth.val ∧
      premise.implies consequent =
        if nodes.val > 255 then ok (.Err .Nodes)
        else if depth.val > 32 then ok (.Err .Depth)
        else ok (.Ok (.mk (.Implication premise consequent) nodes depth)) := by
  obtain ⟨pn, pd⟩ := hp.bounds
  obtain ⟨qn, qd⟩ := hq.bounds
  obtain ⟨first, firstRun, firstValue⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := 1#usize) (y := premise.nodes) (by scalar_tac))
  obtain ⟨nodes, nodesRun, nodesValue⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := first) (y := consequent.nodes) (by scalar_tac))
  let deepest := if premise.depth >= consequent.depth then premise.depth else consequent.depth
  have deepestValue : deepest.val = max premise.depth.val consequent.depth.val := by
    dsimp [deepest]
    split <;> scalar_tac
  have deepestRun : (if premise.depth >= consequent.depth then ok premise.depth
      else ok consequent.depth : Result Usize) = ok deepest := by
    dsimp [deepest]
    split <;> rfl
  obtain ⟨depth, depthRun, depthValue⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := 1#usize) (y := deepest) (by scalar_tac))
  refine ⟨nodes, depth, by scalar_tac, by scalar_tac, ?_⟩
  simp only [formula.Formula.implies, firstRun, nodesRun, deepestRun, depthRun,
    formula.Formula.Insts.CoreCloneClone.clone, copy_tree_exact, bind_tc_ok]
  simp [formula.MAX_NODES, formula.MAX_DEPTH]

theorem implies_preserves {premise consequent returned : formula.Formula}
    (hp : ResourceValid premise) (hq : ResourceValid consequent)
    (accepted : premise.implies consequent = ok (.Ok returned)) : ResourceValid returned := by
  obtain ⟨nodes, depth, hn, hd, run⟩ := hp.implies_exact hq
  rw [run] at accepted
  split at accepted
  · simp at accepted
  · split at accepted
    · simp at accepted
    · have returnedEq := core.result.Result.Ok.inj (Result.ok.inj accepted)
      cases returnedEq
      exact Issy.ResourceValid.implication hp hq (by simpa using hn) (by simpa using hd) (by omega) (by omega)

theorem apply_preserves {function argument returned : formula.Formula}
    (valid : ResourceValid function)
    (accepted : function.apply argument = ok (.Ok returned)) : ResourceValid returned := by
  cases function with
  | mk node nodes depth => cases node with
    | Atom text => simp [apply_atom] at accepted
    | Implication premise consequent =>
      rw [apply_implication] at accepted
      split at accepted
      · cases accepted
        cases valid with
        | implication _ consequentValid => exact consequentValid
      · simp at accepted

theorem measures {proposition : formula.Formula} (valid : ResourceValid proposition) :
    proposition.nodes.val = Issy.treeNodes (decode proposition) ∧
    proposition.depth.val = Issy.treeDepth (decode proposition) := by
  simpa only [decode, toCore_nodes, toCore_depth] using Issy.ResourceValid.measures valid

theorem implies_returns {premise consequent output : formula.Formula}
    (hp : ResourceValid premise) (hq : ResourceValid consequent) (ho : ResourceValid output)
    (meaning : decode output = .imp (decode premise) (decode consequent)) :
    premise.implies consequent = ok (.Ok output) := by
  obtain ⟨nodes, depth, hn, hd, run⟩ := hp.implies_exact hq
  have nodeCount : nodes.val = output.nodes.val := by
    rw [ho.measures.1, meaning, Issy.treeNodes, ← hp.measures.1, ← hq.measures.1]
    exact hn
  have treeDepth : depth.val = output.depth.val := by
    rw [ho.measures.2, meaning, Issy.treeDepth, ← hp.measures.2, ← hq.measures.2]
    exact hd
  have nodeWithin : ¬255 < nodes.val := by have := ho.bounds; omega
  have depthWithin : ¬32 < depth.val := by have := ho.bounds; omega
  rw [run, if_neg nodeWithin, if_neg depthWithin]
  have valid : ResourceValid (.mk (.Implication premise consequent) nodes depth) :=
    Issy.ResourceValid.implication hp hq (by simpa using hn) (by simpa using hd) (by omega) (by omega)
  have same := decode_injective valid ho (show
      decode (.mk (.Implication premise consequent) nodes depth) = decode output from meaning.symm)
  rw [same]

theorem apply_returns {function argument output : formula.Formula}
    (hf : ResourceValid function) (ha : ResourceValid argument) (ho : ResourceValid output)
    (meaning : decode function = .imp (decode argument) (decode output)) :
    function.apply argument = ok (.Ok output) := by
  cases function with
  | mk node nodes depth => cases node with
    | Atom text => simp [decode, toCore, Issy.decode] at meaning
    | Implication premise consequent =>
      have parts := Minerva.Issy.Formula.imp.inj meaning
      cases hf with
      | implication premiseValid consequentValid =>
        have premiseSame := decode_injective premiseValid ha parts.1
        have consequentSame := decode_injective consequentValid ho parts.2
        rw [apply_implication, if_pos premiseSame, consequentSame]

end ResourceValid
end ScopedProbe

/-- info: 'ScopedProbe.toCore' does not depend on any axioms -/
#guard_msgs in
#print axioms ScopedProbe.toCore

/-- info: 'ScopedProbe.decode' does not depend on any axioms -/
#guard_msgs in
#print axioms ScopedProbe.decode

/-- info: 'ScopedProbe.ResourceValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.ResourceValid

/-- info: 'ScopedProbe.toCore_nodes' does not depend on any axioms -/
#guard_msgs in
#print axioms ScopedProbe.toCore_nodes

/-- info: 'ScopedProbe.toCore_depth' does not depend on any axioms -/
#guard_msgs in
#print axioms ScopedProbe.toCore_depth

/-- info: 'ScopedProbe.toCore_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.toCore_injective

/-- info: 'ScopedProbe.copy_tree_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.copy_tree_exact

/-- info: 'ScopedProbe.same_tree_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.same_tree_exact

/-- info: 'ScopedProbe.implies_return_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.implies_return_shape

/-- info: 'ScopedProbe.apply_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.apply_atom

/-- info: 'ScopedProbe.apply_implication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.apply_implication

/-- info: 'ScopedProbe.apply_return_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.apply_return_shape

/-- info: 'ScopedProbe.ResourceValid.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.ResourceValid.bounds

/-- info: 'ScopedProbe.ResourceValid.decode_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.ResourceValid.decode_injective

/-- info: 'ScopedProbe.ResourceValid.implies_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.ResourceValid.implies_exact

/-- info: 'ScopedProbe.ResourceValid.implies_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.ResourceValid.implies_preserves

/-- info: 'ScopedProbe.ResourceValid.apply_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.ResourceValid.apply_preserves

/-- info: 'ScopedProbe.ResourceValid.measures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.ResourceValid.measures

/-- info: 'ScopedProbe.ResourceValid.implies_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.ResourceValid.implies_returns

/-- info: 'ScopedProbe.ResourceValid.apply_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.ResourceValid.apply_returns
