import Intuit.Dense.Coordinates

/-! Semantic implication coordinates retain their raw positions and shared operands. -/

namespace Intuit.Dense

open Aeneas Aeneas.Std intuit
open MinervaOrder.Intuitionistic.Finite

theorem instruction_operands {atoms position : ℕ} (node : formula.Node)
    (valid : Intuit.Formula.NodeValid atoms position node)
    (i : (Intuit.Formula.instruction node valid).Implications) :
    ∃ a b, node = .Imp a b ∧
      ((Intuit.Formula.instruction node valid).implicationAt i).position.val = position ∧
      ((Intuit.Formula.instruction node valid).implicationAt i).antecedent.val = a.val ∧
      ((Intuit.Formula.instruction node valid).implicationAt i).consequent.val = b.val := by
  cases node with
  | Imp a b => exact ⟨a, b, rfl, rfl, rfl, rfl⟩
  | _ => exact nomatch i

theorem program_operands {atoms : ℕ} (nodes : Slice formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes) (k : ℕ) (bound : k ≤ nodes.val.length)
    (i : (Intuit.Formula.program nodes valid k bound).Implications) :
    ∃ a b, nodes.val.getD ((Intuit.Formula.program nodes valid k bound).implicationAt i).position.val
        .Bottom = .Imp a b ∧
      ((Intuit.Formula.program nodes valid k bound).implicationAt i).antecedent.val = a.val ∧
      ((Intuit.Formula.program nodes valid k bound).implicationAt i).consequent.val = b.val := by
  induction k with
  | zero => exact nomatch i
  | succ k ih =>
    cases i with
    | inl earlier =>
      simpa only [Intuit.Formula.program, Program.implicationAt, ImplicationAt.castSucc,
        Fin.val_castSucc] using ih (by omega) earlier
    | inr current =>
      obtain ⟨a, b, raw, position, antecedent, consequent⟩ := instruction_operands nodes.val[k]
        (valid ⟨k, by omega⟩) current
      refine ⟨a, b, ?_, antecedent, consequent⟩
      simp only [Intuit.Formula.program, Program.implicationAt]
      rw [position]
      rw [List.getD_eq_getElem (hn := by omega)]
      exact raw

abbrev ImplicationPosition (nodes : Slice formula.Node) :=
  {i : Fin nodes.val.length // isImplication nodes.val[i.val] = true}

def implicationPosition {atoms : ℕ} (nodes : Slice formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes)
    (i : (Intuit.Formula.program nodes valid nodes.val.length le_rfl).Implications) :
    ImplicationPosition nodes :=
  ⟨((Intuit.Formula.program nodes valid nodes.val.length le_rfl).implicationAt i).position, by
    obtain ⟨a, b, raw, _, _⟩ := program_operands nodes valid nodes.val.length le_rfl i
    rw [List.getD_eq_getElem (hn :=
      ((Intuit.Formula.program nodes valid nodes.val.length le_rfl).implicationAt i).position.isLt)] at raw
    simp only [raw, isImplication]⟩

theorem implication_position_injective {atoms : ℕ} (nodes : Slice formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes) : Function.Injective (implicationPosition nodes valid) := by
  intro left right same
  exact (Intuit.Formula.program nodes valid nodes.val.length le_rfl).implication_position_injective
    (congrArg Subtype.val same)

theorem implication_position_bijective {atoms : ℕ} (nodes : Slice formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes) : Function.Bijective (implicationPosition nodes valid) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨implication_position_injective nodes valid, ?_⟩
  rw [Program.card_implications, formula_count, indexed_count]

noncomputable def implicationPositions {atoms : ℕ} (nodes : Slice formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes) :
    (Intuit.Formula.program nodes valid nodes.val.length le_rfl).Implications ≃ ImplicationPosition nodes :=
  Equiv.ofBijective _ (implication_position_bijective nodes valid)

theorem implication_position {atoms : ℕ} (nodes : Slice formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes)
    (i : (Intuit.Formula.program nodes valid nodes.val.length le_rfl).Implications) :
    (implicationPositions nodes valid i).val =
      ((Intuit.Formula.program nodes valid nodes.val.length le_rfl).implicationAt i).position := rfl

theorem pending_position {P : presentation.Presentation} (valid : Intuit.Presentation.Valid P)
    (world : BoundaryAssignment.PendingWorld (Intuit.Presentation.semantic valid)) :
    (pendingPositions valid world).val.val = world.val.val := by
  rcases P with ⟨⟨R, ⟨worlds, access⟩⟩, atoms, values⟩
  have same := valid.built.worlds
  change worlds = Slice.len R.prefixes at same
  subst worlds
  rfl

theorem pending_position_order {P : presentation.Presentation} (valid : Intuit.Presentation.Valid P)
    (left right : BoundaryAssignment.PendingWorld (Intuit.Presentation.semantic valid)) :
    (pendingPositions valid left).val ≤ (pendingPositions valid right).val ↔ left.val ≤ right.val := by
  change (pendingPositions valid left).val.val ≤ (pendingPositions valid right).val.val ↔ _
  rw [pending_position, pending_position]
  rfl

end Intuit.Dense

/-- info: 'Intuit.Dense.instruction_operands' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.instruction_operands
/-- info: 'Intuit.Dense.program_operands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.program_operands
/-- info: 'Intuit.Dense.implication_position_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.implication_position_injective
/-- info: 'Intuit.Dense.implication_position_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.implication_position_bijective
/-- info: 'Intuit.Dense.implication_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.implication_position
/-- info: 'Intuit.Dense.pending_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.pending_position
/-- info: 'Intuit.Dense.pending_position_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.pending_position_order
/-- info: 'Intuit.Dense.implicationPositions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.implicationPositions
