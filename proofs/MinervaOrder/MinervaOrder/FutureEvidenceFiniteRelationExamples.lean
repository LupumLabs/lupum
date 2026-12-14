import MinervaOrder.FutureEvidenceFiniteRelation
import MinervaOrder.FutureEvidenceReturnBaseChangeExamples

/-! Exhaustive finite tables retain dependent witnesses through ordinary substitution. -/

namespace MinervaOrder.FiniteRelation.Examples

open CategoryTheory FutureEvidence
open FutureEvidence.ReturnDisplay.Kernel.Examples (Payload branchPayload mem_branchPayload
  substitutedBranch substitutedInput mem_substitutedBranch payloadProjection projection)

set_option backward.isDefEq.respectTransparency false

def base (y : Fin 3) : Bool := y.val != 0

def first : Displayed (id : Bool → Bool) base where
  table a y := decide (base y = a)
  support _ _ member := of_decide_eq_true member

def second : Displayed base (fun p : Payload => base p.1) where
  table y p := decide (p.1 = y)
  support _ _ member := congrArg base (of_decide_eq_true member)

def branch : Displayed (id : Bool → Bool) (fun p : Payload => base p.1) :=
  first.comp second

theorem branch_true (a : Bool) (p : Payload) :
    branch.table a p = true ↔ base p.1 = a := by
  simp [branch, Displayed.comp, comp_true, first, second]

theorem branch_coverage {C : Type} [Category.{0} C] {c d : C} (a : Bool) (f : c ⟶ d) :
    row branch.table a = (branchPayload.map.app c a).app f := by
  ext p
  exact (mem_row branch.table a p).trans
    ((branch_true a p).trans (mem_branchPayload a f p).symm)

theorem branch_rows :
    row branch.table false = ({⟨0, 0⟩} : Finset Payload) ∧
    row branch.table true = ({⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩} : Finset Payload) := by
  decide

/-- Pairs retain the substituted input independently of the selected witness. -/
def substituted : Displayed (id : Fin 3 → Fin 3) (Prod.fst : Fin 3 × Payload → Fin 3) where
  table n p := decide (p.1 = n) && branch.table (base n) p.2
  support _ _ member := of_decide_eq_true (Bool.and_eq_true_iff.mp member).1

theorem substituted_true (n : Fin 3) (p : Fin 3 × Payload) :
    substituted.table n p = true ↔ p.1 = n ∧ base p.2.1 = base n := by
  simp [substituted, branch_true]

theorem substituted_support (n : Fin 3) (p : Fin 3 × Payload)
    (member : p ∈ row substituted.table n) : base p.1 = base p.2.1 := by
  obtain ⟨same, valid⟩ := (substituted_true n p).mp ((mem_row _ _ _).mp member)
  exact (congrArg base same).trans valid.symm

theorem substituted_coverage {C : Type} [Category.{0} C] {c d : C}
    (n : Fin 3) (f : c ⟶ d)
    (p : (ReturnDisplay.BaseChange.obj (projection (C := C))
      (payloadProjection ≫ projection)).obj d) :
    p.val ∈ row substituted.table n ↔
      p ∈ (substitutedBranch.map.app c (substitutedInput c n)).app f := by
  exact (mem_row substituted.table n p.val).trans
    ((substituted_true n p.val).trans (mem_substitutedBranch n f p).symm)

theorem substituted_retains_distinct_witness :
    ((1 : Fin 3), (⟨2, 2⟩ : Payload)) ∈ row substituted.table 1 := by decide

end MinervaOrder.FiniteRelation.Examples

/-- info: 'MinervaOrder.FiniteRelation.Examples.base' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Examples.base

/-- info: 'MinervaOrder.FiniteRelation.Examples.first' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Examples.first

/-- info: 'MinervaOrder.FiniteRelation.Examples.second' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Examples.second

/-- info: 'MinervaOrder.FiniteRelation.Examples.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Examples.branch

/-- info: 'MinervaOrder.FiniteRelation.Examples.branch_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Examples.branch_true

/-- info: 'MinervaOrder.FiniteRelation.Examples.branch_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Examples.branch_coverage

/-- info: 'MinervaOrder.FiniteRelation.Examples.branch_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Examples.branch_rows

/-- info: 'MinervaOrder.FiniteRelation.Examples.substituted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Examples.substituted

/-- info: 'MinervaOrder.FiniteRelation.Examples.substituted_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Examples.substituted_true

/-- info: 'MinervaOrder.FiniteRelation.Examples.substituted_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Examples.substituted_support

/-- info: 'MinervaOrder.FiniteRelation.Examples.substituted_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Examples.substituted_coverage

/-- info: 'MinervaOrder.FiniteRelation.Examples.substituted_retains_distinct_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Examples.substituted_retains_distinct_witness
