import Issy.Formula

namespace Issy

open Aeneas Aeneas.Std Result issy_core

def treeNodes : Minerva.Issy.Formula String → Nat
  | .atom _ => 1
  | .imp premise consequent => 1 + treeNodes premise + treeNodes consequent

def treeDepth : Minerva.Issy.Formula String → Nat
  | .atom _ => 1
  | .imp premise consequent => 1 + max (treeDepth premise) (treeDepth consequent)

/-- Canonical resource metadata; atom spelling is a separate admission boundary. -/
inductive ResourceValid : formula.Formula → Prop where
  | atom (text : String) : ResourceValid (.mk (.Atom text) 1#usize 1#usize)
  | implication {premise consequent : formula.Formula} {nodes depth : Usize}
      (left : ResourceValid premise) (right : ResourceValid consequent)
      (nodeCount : nodes.val = 1 + premise.nodes.val + consequent.nodes.val)
      (treeDepth : depth.val = 1 + max premise.depth.val consequent.depth.val)
      (nodeBound : nodes.val ≤ 255) (depthBound : depth.val ≤ 32) :
      ResourceValid (.mk (.Implication premise consequent) nodes depth)

namespace ResourceValid

theorem measures {proposition : formula.Formula} (valid : ResourceValid proposition) :
    proposition.nodes.val = treeNodes (decode proposition) ∧
    proposition.depth.val = treeDepth (decode proposition) := by
  induction valid with
  | atom => simp [formula.Formula.nodes, formula.Formula.depth, decode, treeNodes, treeDepth]
  | implication _ _ hn hd _ _ ihp ihq =>
    simpa [decode, treeNodes, treeDepth, ← ihp.1, ← ihp.2, ← ihq.1, ← ihq.2] using ⟨hn, hd⟩

theorem bounds {proposition : formula.Formula} (valid : ResourceValid proposition) :
    proposition.nodes.val ≤ 255 ∧ proposition.depth.val ≤ 32 := by
  cases valid with
  | atom => simp [formula.Formula.nodes, formula.Formula.depth]
  | implication _ _ _ _ hn hd => exact ⟨hn, hd⟩

theorem decode_injective {left right : formula.Formula}
    (hl : ResourceValid left) (hr : ResourceValid right) (same : decode left = decode right) :
    left = right := by
  induction hl generalizing right with
  | atom text =>
    cases hr with
    | atom other => simpa [decode] using same
    | implication => simp [decode] at same
  | @implication p q n d hp hq hn hd _ _ ihp ihq =>
    cases hr with
    | atom => simp [decode] at same
    | @implication r s m e hr hs hm he _ _ =>
      have parts := Minerva.Issy.Formula.imp.inj same
      have pr := ihp hr parts.1
      have qs := ihq hs parts.2
      subst r s
      have nm : n = m := by scalar_tac
      have de : d = e := by scalar_tac
      subst m e
      rfl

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
      exact .implication hp hq hn hd (by omega) (by omega)

theorem apply_preserves {function argument returned : formula.Formula}
    (valid : ResourceValid function)
    (accepted : function.apply argument = ok (.Ok returned)) : ResourceValid returned := by
  cases valid with
  | atom => simp [apply_atom] at accepted
  | implication hp hq =>
    rw [apply_implication] at accepted
    split at accepted
    · cases accepted
      exact hq
    · simp at accepted

end ResourceValid
end Issy

/-- info: 'Issy.treeNodes' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.treeNodes

/-- info: 'Issy.treeDepth' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.treeDepth

/-- info: 'Issy.ResourceValid.measures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.ResourceValid.measures

/-- info: 'Issy.ResourceValid.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.ResourceValid.bounds

/-- info: 'Issy.ResourceValid.decode_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.ResourceValid.decode_injective

/-- info: 'Issy.ResourceValid.implies_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.ResourceValid.implies_exact

/-- info: 'Issy.ResourceValid.implies_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.ResourceValid.implies_preserves

/-- info: 'Issy.ResourceValid.apply_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.ResourceValid.apply_preserves
