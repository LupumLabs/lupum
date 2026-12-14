import Intuit.Dense.Counts
import Intuit.Formula
import Intuit.Presentation
import MinervaOrder.IntuitionisticBoundaryAssignments
import Mathlib.Algebra.BigOperators.Fin

/-! The production interpretation preserves every implication and pending row coordinate. -/

namespace Intuit.Dense

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

theorem instruction_count {atoms position : ℕ} (node : formula.Node)
    (valid : Intuit.Formula.NodeValid atoms position node) :
    (Intuit.Formula.instruction node valid).impCount = if isImplication node then 1 else 0 := by
  cases node <;> rfl

theorem program_count {atoms : ℕ} (nodes : Slice formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes) (k : ℕ) (bound : k ≤ nodes.val.length) :
    (Intuit.Formula.program nodes valid k bound).impCount =
      (nodes.val.take k).countP isImplication := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Intuit.Formula.program, Program.impCount, ih, instruction_count]
    rw [List.take_succ_eq_append_getElem (by omega)]
    simp only [List.countP_append, List.countP_singleton]
    rfl

theorem formula_count {atoms : ℕ} (nodes : Slice formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes) :
    (Intuit.Formula.program nodes valid nodes.val.length le_rfl).impCount =
      nodes.val.countP isImplication := by
  simpa only [List.take_length] using program_count nodes valid nodes.val.length le_rfl

theorem indexed_count {α : Type} (values : List α) (predicate : α → Bool) :
    Fintype.card {i : Fin values.length // predicate values[i.val] = true} =
      values.countP predicate := by
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  induction values with
  | nil => simp
  | cons value values ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, List.countP_cons]
    erw [ih]
    exact Nat.add_comm _ _

abbrev PendingPosition (P : presentation.Presentation) :=
  {i : Fin P.reachability.rows.prefixes.val.length //
    isPending P.reachability.rows.prefixes.val[i.val] = true}

def pendingPositions {P : presentation.Presentation} (valid : Intuit.Presentation.Valid P) :
    BoundaryAssignment.PendingWorld (Intuit.Presentation.semantic valid) ≃ PendingPosition P := by
  rcases P with ⟨⟨R, ⟨worlds, access⟩⟩, atoms, values⟩
  have same := valid.built.worlds
  change worlds = Slice.len R.prefixes at same
  subst worlds
  apply Equiv.subtypeEquivRight
  intro i
  rw [Intuit.Presentation.semantic_closed]
  simp only [Intuit.Rows.header, List.getD_eq_getElem (hn := i.isLt), isPending]
  cases R.prefixes.val[i.val].exhausted <;> decide

theorem pending_count {P : presentation.Presentation} (valid : Intuit.Presentation.Valid P) :
    Fintype.card (BoundaryAssignment.PendingWorld (Intuit.Presentation.semantic valid)) =
      P.reachability.rows.prefixes.val.countP isPending := by
  calc
    _ = Fintype.card (PendingPosition P) := Fintype.card_congr (pendingPositions valid)
    _ = _ := indexed_count P.reachability.rows.prefixes.val isPending

end Intuit.Dense

/-- info: 'Intuit.Dense.instruction_count' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.instruction_count
/-- info: 'Intuit.Dense.program_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.program_count
/-- info: 'Intuit.Dense.formula_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.formula_count
/-- info: 'Intuit.Dense.indexed_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.indexed_count
/-- info: 'Intuit.Dense.pending_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.pending_count

/-- info: 'Intuit.Dense.pendingPositions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.pendingPositions
