import Issy.Funs
import Minerva.Issy.Syntax

namespace Issy

open Aeneas Aeneas.Std Result issy_core

deriving instance DecidableEq for formula.Node, formula.Formula

/-- Metadata is observed by admission; proposition meaning retains only the syntax. -/
def decode : formula.Formula → Minerva.Issy.Formula String
  | .mk (.Atom atom) _ _ => .atom atom
  | .mk (.Implication premise consequent) _ _ => .imp (decode premise) (decode consequent)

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

end Issy

/-- info: 'Issy.decode' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.decode

/-- info: 'Issy.copy_tree_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.copy_tree_exact

/-- info: 'Issy.same_tree_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.same_tree_exact

/-- info: 'Issy.implies_return_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.implies_return_shape

/-- info: 'Issy.apply_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.apply_atom

/-- info: 'Issy.apply_implication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.apply_implication

/-- info: 'Issy.apply_return_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.apply_return_shape
