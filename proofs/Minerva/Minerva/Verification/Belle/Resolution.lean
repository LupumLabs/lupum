import Issy.Resources
import Minerva.Integration.IssyIntuit
import Mathlib.Data.List.Nodup

/-! Occurrence-local interpretation of named atoms in an ordered vocabulary. -/

namespace Minerva.Verification.Belle.NamedFormula

open Aeneas Aeneas.Std Result

/-- Each leaf records only the successful foreign conversion used by that occurrence. -/
inductive Resolved (deref : String → Result Str) (names : Slice Str) :
    Minerva.Issy.Formula String → Minerva.Issy.Formula (Fin names.val.length) → Nat → Prop where
  | atom (text : String) (position : Fin names.val.length)
      (fidelity : deref text = ok names.val[position.val]) :
      Resolved deref names (.atom text) (.atom position) (position.val + 2)
  | implication {premise consequent : Minerva.Issy.Formula String}
      {left right : Minerva.Issy.Formula (Fin names.val.length)} {leftWork rightWork : Nat}
      (leftResolved : Resolved deref names premise left leftWork)
      (rightResolved : Resolved deref names consequent right rightWork) :
      Resolved deref names (.imp premise consequent) (.imp left right) (1 + leftWork + rightWork)

def comparisonWork {atoms : Nat} : Minerva.Issy.Formula (Fin atoms) → Nat
  | .atom position => position.val + 1
  | .imp premise consequent => comparisonWork premise + comparisonWork consequent

theorem resolved_work_exact {deref : String → Result Str} {names : Slice Str}
    {source : Minerva.Issy.Formula String} {target : Minerva.Issy.Formula (Fin names.val.length)}
    {work : Nat} (resolved : Resolved deref names source target work) :
    work = Issy.treeNodes source + comparisonWork target := by
  induction resolved with
  | atom => simp [Issy.treeNodes, comparisonWork]; omega
  | implication _ _ left right => simp only [Issy.treeNodes, comparisonWork]; omega

theorem vocabulary_position_unique (names : Slice Str) (unique : names.val.Nodup)
    (left right : Fin names.val.length) (same : names.val[left.val] = names.val[right.val]) :
    left = right := by
  exact unique.injective_get same

theorem vocabulary_earlier_ne (names : Slice Str) (unique : names.val.Nodup)
    (position : Fin names.val.length) (earlier : Nat) (bound : earlier < position.val) :
    names.val[earlier]'(lt_trans bound position.isLt) ≠ names.val[position.val] := by
  intro same
  have equal := vocabulary_position_unique names unique
    ⟨earlier, lt_trans bound position.isLt⟩ position same
  have : earlier = position.val := congrArg Fin.val equal
  omega

theorem resolved_nodes_le_work {deref : String → Result Str} {names : Slice Str}
    {source : Minerva.Issy.Formula String} {target : Minerva.Issy.Formula (Fin names.val.length)}
    {work : Nat} (resolved : Resolved deref names source target work) :
    Issy.treeNodes source ≤ work := by
  induction resolved with
  | atom => simp [Issy.treeNodes]
  | implication _ _ left right => simp only [Issy.treeNodes]; omega

theorem resolved_work_positive {deref : String → Result Str} {names : Slice Str}
    {source : Minerva.Issy.Formula String} {target : Minerva.Issy.Formula (Fin names.val.length)}
    {work : Nat} (resolved : Resolved deref names source target work) : 0 < work := by
  cases resolved <;> omega

theorem resolved_unique {deref : String → Result Str} {names : Slice Str}
    (unique : names.val.Nodup) {source : Minerva.Issy.Formula String}
    {left right : Minerva.Issy.Formula (Fin names.val.length)} {leftWork rightWork : Nat}
    (leftResolved : Resolved deref names source left leftWork)
    (rightResolved : Resolved deref names source right rightWork) :
    left = right ∧ leftWork = rightWork := by
  induction leftResolved generalizing right rightWork with
  | atom text position fidelity =>
    cases rightResolved with
    | atom other otherPosition otherFidelity =>
      have same := Result.ok.inj (fidelity.symm.trans otherFidelity)
      have equal := vocabulary_position_unique names unique position otherPosition same
      subst otherPosition
      exact ⟨rfl, rfl⟩
  | implication _ _ leftIH rightIH =>
    cases rightResolved with
    | implication otherLeft otherRight =>
      obtain ⟨rfl, rfl⟩ := leftIH otherLeft
      obtain ⟨rfl, rfl⟩ := rightIH otherRight
      exact ⟨rfl, rfl⟩

end Minerva.Verification.Belle.NamedFormula

/-- info: 'Minerva.Verification.Belle.NamedFormula.resolved_work_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.resolved_work_exact

/-- info: 'Minerva.Verification.Belle.NamedFormula.vocabulary_position_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.vocabulary_position_unique

/-- info: 'Minerva.Verification.Belle.NamedFormula.vocabulary_earlier_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.vocabulary_earlier_ne

/-- info: 'Minerva.Verification.Belle.NamedFormula.resolved_nodes_le_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.resolved_nodes_le_work

/-- info: 'Minerva.Verification.Belle.NamedFormula.resolved_work_positive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.resolved_work_positive

/-- info: 'Minerva.Verification.Belle.NamedFormula.resolved_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.resolved_unique
