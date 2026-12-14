import Issy.Resources
import Issy.Union

namespace Issy

open Aeneas Aeneas.Std Result issy_core

theorem introduce_exact (self : kernel.Theorem) (premise : formula.Formula)
    (bounded : self.hypotheses.val.length ≤ 32) :
    ∃ hypotheses : alloc.vec.Vec formula.Formula,
      hypotheses.val = self.hypotheses.val.filter (· != premise) ∧
      issy_core.introduce self premise = (do
        let conclusion ← premise.implies self.conclusion
        match conclusion with
        | .Ok proposition => ok (.Ok ⟨hypotheses, proposition⟩)
        | .Err error => ok (.Err (.FormulaLimit error))) := by
  obtain ⟨hypotheses, filtered, exactOutput⟩ := filter_exact self.hypotheses premise bounded
  refine ⟨hypotheses, exactOutput, ?_⟩
  simp only [issy_core.introduce, kernel.Theorem.introduce, filtered, bind_tc_ok]
  rfl

theorem introduce_total (self : kernel.Theorem) (premise : formula.Formula)
    (bounded : self.hypotheses.val.length ≤ 32)
    (hp : ResourceValid premise) (hq : ResourceValid self.conclusion) :
    ∃ outcome, issy_core.introduce self premise = ok outcome ∧
      match outcome with
      | .Ok output =>
          output.hypotheses.val = self.hypotheses.val.filter (· != premise) ∧
          decode output.conclusion = .imp (decode premise) (decode self.conclusion) ∧
          ResourceValid output.conclusion
      | .Err (.FormulaLimit .Nodes) => 255 < 1 + premise.nodes.val + self.conclusion.nodes.val
      | .Err (.FormulaLimit .Depth) =>
          1 + premise.nodes.val + self.conclusion.nodes.val ≤ 255 ∧
          32 < 1 + max premise.depth.val self.conclusion.depth.val
      | .Err _ => False := by
  obtain ⟨hypotheses, filtered, run⟩ := introduce_exact self premise bounded
  obtain ⟨nodes, depth, hn, hd, impliesRun⟩ := hp.implies_exact hq
  rw [run, impliesRun]
  split
  · exact ⟨.Err (.FormulaLimit .Nodes), rfl, by omega⟩
  · split
    · exact ⟨.Err (.FormulaLimit .Depth), rfl, by omega, by omega⟩
    · exact ⟨.Ok ⟨hypotheses, .mk (.Implication premise self.conclusion) nodes depth⟩,
        rfl, filtered, rfl, .implication hp hq hn hd (by omega) (by omega)⟩

private theorem clone_context_exact (hypotheses : alloc.vec.Vec formula.Formula) :
    alloc.vec.CloneVec.clone formula.Formula.Insts.CoreCloneClone hypotheses = ok hypotheses := by
  obtain ⟨output, cloned, same⟩ := WP.spec_imp_exists
    (Slice.clone_spec (s := hypotheses) (clone := formula.Formula.Insts.CoreCloneClone.clone)
      (by intro proposition _; exact copy_tree_exact proposition))
  cases same
  exact cloned

theorem eliminate_exact (self argument : kernel.Theorem)
    (bounded : self.hypotheses.val.length ≤ 32) :
    ∃ merged, kernel.merge self.hypotheses (alloc.vec.Vec.deref argument.hypotheses) = ok merged ∧
      (match merged with
      | .Ok hypotheses => hypotheses.val = stableUnion self.hypotheses.val argument.hypotheses.val ∧
          hypotheses.val.length ≤ 32
      | .Err error => error = .HypothesisLimit ∧
          32 < (stableUnion self.hypotheses.val argument.hypotheses.val).length) ∧
      issy_core.eliminate self argument = (do
        let conclusion ← self.conclusion.apply argument.conclusion
        match conclusion with
        | .Err .NotImplication => ok (.Err .NotImplication)
        | .Err .PremiseMismatch => ok (.Err .PremiseMismatch)
        | .Ok proposition =>
          match merged with
          | .Ok hypotheses => ok (.Ok ⟨hypotheses, proposition⟩)
          | .Err error => ok (.Err error)) := by
  obtain ⟨merged, mergedRun, mergeSpec⟩ := merge_exact self.hypotheses
    (alloc.vec.Vec.deref argument.hypotheses) bounded
  refine ⟨merged, mergedRun, mergeSpec, ?_⟩
  simp only [issy_core.eliminate, kernel.Theorem.eliminate, clone_context_exact,
    mergedRun, bind_tc_ok]
  cases self.conclusion.apply argument.conclusion with
  | fail error => rfl
  | div => rfl
  | ok result => cases result with
    | Err error => cases error <;> rfl
    | Ok conclusion => cases merged <;> rfl

theorem eliminate_total (self argument : kernel.Theorem)
    (bounded : self.hypotheses.val.length ≤ 32) :
    ∃ outcome, issy_core.eliminate self argument = ok outcome ∧
      match self.conclusion, outcome with
      | .mk (.Atom _) _ _, .Err .NotImplication => True
      | .mk (.Implication premise _) _ _, .Err .PremiseMismatch => premise ≠ argument.conclusion
      | .mk (.Implication premise _) _ _, .Err .HypothesisLimit => premise = argument.conclusion ∧
          32 < (stableUnion self.hypotheses.val argument.hypotheses.val).length
      | .mk (.Implication premise consequent) _ _, .Ok output => premise = argument.conclusion ∧
          output.conclusion = consequent ∧
          output.hypotheses.val = stableUnion self.hypotheses.val argument.hypotheses.val ∧
          output.hypotheses.val.length ≤ 32
      | _, _ => False := by
  obtain ⟨merged, _, mergeSpec, run⟩ := eliminate_exact self argument bounded
  rw [run]
  cases self.conclusion with
  | mk node nodes depth => cases node with
    | Atom text => exact ⟨.Err .NotImplication, by rw [apply_atom]; rfl, trivial⟩
    | Implication premise consequent =>
      rw [apply_implication]
      split
      · cases merged with
        | Err error =>
          obtain ⟨rfl, overflow⟩ := mergeSpec
          exact ⟨.Err .HypothesisLimit, rfl, by assumption, overflow⟩
        | Ok hypotheses =>
          exact ⟨.Ok ⟨hypotheses, consequent⟩, rfl, by assumption, rfl, mergeSpec⟩
      · exact ⟨.Err .PremiseMismatch, rfl, by assumption⟩

end Issy

/-- info: 'Issy.introduce_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.introduce_exact

/-- info: 'Issy.introduce_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.introduce_total

/-- info: 'Issy.eliminate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.eliminate_exact

/-- info: 'Issy.eliminate_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.eliminate_total
