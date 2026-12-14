import Intuit.Dense.Positions
import Intuit.Dense.Semantics
import MinervaOrder.IntuitionisticNumbering
import Mathlib.Order.Hom.Set

/-! Prefix counts enumerate selected raw positions in their stored order. -/

namespace Intuit.Dense.Ordinal

abbrev Selected {α : Type} (values : List α) (predicate : α → Bool) :=
  {i : Fin values.length // predicate values[i.val] = true}

theorem prefix_count_lt {α : Type} (values : List α) (predicate : α → Bool)
    (i : Selected values predicate) :
    (values.take i.val.val).countP predicate < values.countP predicate := by
  have total := congrArg (List.countP predicate) (List.take_append_drop i.val.val values)
  rw [List.countP_append, List.drop_eq_getElem_cons i.val.isLt] at total
  simp only [List.countP_cons, i.property, ite_true] at total
  omega

def ordinal {α : Type} (values : List α) (predicate : α → Bool)
    (i : Selected values predicate) : Fin (values.countP predicate) :=
  ⟨(values.take i.val.val).countP predicate, prefix_count_lt values predicate i⟩

theorem ordinal_strictMono {α : Type} (values : List α) (predicate : α → Bool) :
    StrictMono (ordinal values predicate) := by
  intro i j earlier
  have step := (List.take_sublist_take_left (l := values)
    (show i.val.val + 1 ≤ j.val.val from earlier)).countP_le (p := predicate)
  rw [List.take_succ_eq_append_getElem i.val.isLt, List.countP_append,
    List.countP_singleton, i.property] at step
  change (values.take i.val.val).countP predicate < (values.take j.val.val).countP predicate
  simp only [ite_true] at step
  omega

theorem ordinal_bijective {α : Type} (values : List α) (predicate : α → Bool) :
    Function.Bijective (ordinal values predicate) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨(ordinal_strictMono values predicate).injective, ?_⟩
  rw [Intuit.Dense.indexed_count, Fintype.card_fin]

noncomputable def ordering {α : Type} (values : List α) (predicate : α → Bool) :
    Selected values predicate ≃o Fin (values.countP predicate) :=
  { toEquiv := Equiv.ofBijective _ (ordinal_bijective values predicate)
    map_rel_iff' := (ordinal_strictMono values predicate).le_iff_le }

theorem ordinal_value {α : Type} (values : List α) (predicate : α → Bool)
    (i : Selected values predicate) :
    (ordering values predicate i).val = (values.take i.val.val).countP predicate := rfl

open Aeneas Aeneas.Std intuit
open MinervaOrder.Intuitionistic.Finite

def pendingPositionsOrder {P : presentation.Presentation} (valid : Intuit.Presentation.Valid P) :
    BoundaryAssignment.PendingWorld (Intuit.Presentation.semantic valid) ≃o
      Selected P.reachability.rows.prefixes.val Intuit.Dense.isPending :=
  { toEquiv := Intuit.Dense.pendingPositions valid
    map_rel_iff' := fun {left right} => Intuit.Dense.pending_position_order valid left right }

theorem pending_ordinal {P : presentation.Presentation} (valid : Intuit.Presentation.Valid P)
    (world : BoundaryAssignment.PendingWorld (Intuit.Presentation.semantic valid)) :
    ((StorageNumbering.pendingOrder (Intuit.Presentation.semantic valid)).symm world).val =
      (P.reachability.rows.prefixes.val.take world.val.val).countP Intuit.Dense.isPending := by
  let counted := (pendingPositionsOrder valid).trans
    (ordering P.reachability.rows.prefixes.val Intuit.Dense.isPending)
  let semantic := (monoEquivOfFin
    (BoundaryAssignment.PendingWorld (Intuit.Presentation.semantic valid)) rfl).symm.trans
    (Fin.castOrderIso (Intuit.Dense.pending_count valid))
  have same : counted = semantic := Subsingleton.elim _ _
  have value := congrArg (fun e => (e world).val) same
  change (P.reachability.rows.prefixes.val.take
    (Intuit.Dense.pendingPositions valid world).val.val).countP Intuit.Dense.isPending =
    ((StorageNumbering.pendingOrder (Intuit.Presentation.semantic valid)).symm world).val at value
  rw [Intuit.Dense.pending_position] at value
  exact value.symm

theorem implication_prefix_inverse {a k : ℕ} (prior : Program (Fin a) k)
    (node : Instruction (Fin a) k) (i : prior.Implications) :
    (StorageNumbering.implicationOrder (.snoc prior node)).symm (.inl i) =
      Fin.castAdd node.impCount ((StorageNumbering.implicationOrder prior).symm i) := by
  apply (StorageNumbering.implicationOrder (.snoc prior node)).injective
  simp only [Equiv.apply_symm_apply, StorageNumbering.implication_prefix]

theorem implication_suffix_inverse {a k : ℕ} (prior : Program (Fin a) k)
    (node : Instruction (Fin a) k) (i : node.Implications) :
    (StorageNumbering.implicationOrder (.snoc prior node)).symm (.inr i) =
      Fin.natAdd prior.impCount ((StorageNumbering.instructionOrder node).symm i) := by
  apply (StorageNumbering.implicationOrder (.snoc prior node)).injective
  simp only [Equiv.apply_symm_apply, StorageNumbering.implication_suffix]

theorem instruction_ordinal {a k : ℕ} (node : Instruction (Fin a) k)
    (i : node.Implications) : ((StorageNumbering.instructionOrder node).symm i).val = 0 := by
  cases node with
  | imp _ _ => rfl
  | _ => exact nomatch i

theorem implication_ordinal {atoms : ℕ} (nodes : Slice formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes) (k : ℕ) (bound : k ≤ nodes.val.length)
    (i : (Intuit.Formula.program nodes valid k bound).Implications) :
    ((StorageNumbering.implicationOrder (Intuit.Formula.program nodes valid k bound)).symm i).val =
      (nodes.val.take ((Intuit.Formula.program nodes valid k bound).implicationAt i).position.val).countP
        Intuit.Dense.isImplication := by
  induction k with
  | zero => exact nomatch i
  | succ k ih =>
    cases i with
    | inl earlier =>
      simp only [Intuit.Formula.program]
      erw [implication_prefix_inverse]
      simpa only [Fin.val_castAdd, Program.implicationAt, ImplicationAt.castSucc,
        Fin.val_castSucc] using ih (by omega) earlier
    | inr current =>
      obtain ⟨a, b, raw, position, antecedent, consequent⟩ :=
        Intuit.Dense.instruction_operands nodes.val[k] (valid ⟨k, by omega⟩) current
      simp only [Intuit.Formula.program]
      erw [implication_suffix_inverse]
      simp only [Fin.val_natAdd, instruction_ordinal, Nat.add_zero, Program.implicationAt]
      rw [position]
      exact Intuit.Dense.program_count nodes valid k (by omega)

def implicationScanOrdinal {atoms : ℕ} (nodes : Slice formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes) (position : Intuit.Dense.ImplicationPosition nodes) :
    Fin (Intuit.Formula.program nodes valid nodes.val.length le_rfl).impCount :=
  Fin.cast (Intuit.Dense.formula_count nodes valid).symm
    (ordinal nodes.val Intuit.Dense.isImplication position)

def pendingScanOrdinal {P : presentation.Presentation} (valid : Intuit.Presentation.Valid P)
    (position : Intuit.Dense.PendingPosition P) :
    Fin (Fintype.card (BoundaryAssignment.PendingWorld (Intuit.Presentation.semantic valid))) :=
  Fin.cast (Intuit.Dense.pending_count valid).symm
    (ordinal P.reachability.rows.prefixes.val Intuit.Dense.isPending position)

theorem implication_scan_ordinal {atoms : ℕ} (nodes : Slice formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes)
    (i : (Intuit.Formula.program nodes valid nodes.val.length le_rfl).Implications) :
    implicationScanOrdinal nodes valid (Intuit.Dense.implicationPositions nodes valid i) =
      (StorageNumbering.implicationOrder (Intuit.Formula.program nodes valid nodes.val.length le_rfl)).symm i := by
  apply Fin.ext
  change (nodes.val.take (Intuit.Dense.implicationPositions nodes valid i).val.val).countP
    Intuit.Dense.isImplication = _
  rw [Intuit.Dense.implication_position]
  exact (implication_ordinal nodes valid nodes.val.length le_rfl i).symm

theorem pending_scan_ordinal {P : presentation.Presentation} (valid : Intuit.Presentation.Valid P)
    (world : BoundaryAssignment.PendingWorld (Intuit.Presentation.semantic valid)) :
    pendingScanOrdinal valid (Intuit.Dense.pendingPositions valid world) =
      (StorageNumbering.pendingOrder (Intuit.Presentation.semantic valid)).symm world := by
  apply Fin.ext
  change (P.reachability.rows.prefixes.val.take
    (Intuit.Dense.pendingPositions valid world).val.val).countP Intuit.Dense.isPending = _
  rw [Intuit.Dense.pending_position]
  exact (pending_ordinal valid world).symm

theorem signature_implication_scan (Q : frontier.FrontierQuery) (valid : Intuit.Frontier.Query.Valid Q)
    (index : Fin (2 ^ (Q.observation.atoms.val + (Intuit.BoundaryCoverage.program Q valid).impCount)))
    (i : (Intuit.BoundaryCoverage.program Q valid).Implications) :
    ((StorageNumbering.signatureIndex (Intuit.BoundaryCoverage.program Q valid)).symm index).2 i =
      index.val.testBit (Q.query.formula.atoms.val +
        (Q.query.formula.nodes.val.take
          ((Intuit.BoundaryCoverage.program Q valid).implicationAt i).position.val).countP
            Intuit.Dense.isImplication) := by
  rw [StorageNumbering.signature_implication, implication_ordinal]
  apply congrArg index.val.testBit
  have vocabulary := congrArg (fun atoms : Std.Usize => atoms.val)
    (Intuit.Frontier.Check.subject Q valid).vocabulary
  change Q.query.formula.atoms.val = Q.observation.atoms.val at vocabulary
  exact congrArg (fun atoms => atoms + _) vocabulary.symm

theorem assignment_scan_coordinate (Q : frontier.FrontierQuery) (valid : Intuit.Frontier.Query.Valid Q)
    (index : Fin (2 ^ (Fintype.card (BoundaryAssignment.PendingWorld
      (Intuit.Presentation.semantic valid.observation)) * (Intuit.BoundaryCoverage.program Q valid).impCount)))
    (world : BoundaryAssignment.PendingWorld (Intuit.Presentation.semantic valid.observation))
    (i : (Intuit.BoundaryCoverage.program Q valid).Implications) :
    (StorageNumbering.assignmentIndex (Intuit.Presentation.semantic valid.observation)
      (Intuit.BoundaryCoverage.program Q valid)).symm index world i = index.val.testBit
        ((Q.query.formula.nodes.val.take
          ((Intuit.BoundaryCoverage.program Q valid).implicationAt i).position.val).countP
            Intuit.Dense.isImplication + Q.query.formula.nodes.val.countP Intuit.Dense.isImplication *
          (Q.observation.reachability.rows.prefixes.val.take world.val.val).countP Intuit.Dense.isPending) := by
  rw [StorageNumbering.assignment_coordinate, implication_ordinal, pending_ordinal]
  apply congrArg index.val.testBit
  rw [Intuit.Dense.formula_count]

end Intuit.Dense.Ordinal

/-- info: 'Intuit.Dense.Ordinal.prefix_count_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Ordinal.prefix_count_lt
/-- info: 'Intuit.Dense.Ordinal.ordinal_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Ordinal.ordinal_strictMono
/-- info: 'Intuit.Dense.Ordinal.ordinal_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Ordinal.ordinal_bijective
/-- info: 'Intuit.Dense.Ordinal.ordering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Ordinal.ordering
/-- info: 'Intuit.Dense.Ordinal.ordinal_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Ordinal.ordinal_value

/-- info: 'Intuit.Dense.Ordinal.pendingPositionsOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Ordinal.pendingPositionsOrder
/-- info: 'Intuit.Dense.Ordinal.pending_ordinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Ordinal.pending_ordinal

/-- info: 'Intuit.Dense.Ordinal.implication_prefix_inverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Ordinal.implication_prefix_inverse
/-- info: 'Intuit.Dense.Ordinal.implication_suffix_inverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Ordinal.implication_suffix_inverse
/-- info: 'Intuit.Dense.Ordinal.instruction_ordinal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Ordinal.instruction_ordinal
/-- info: 'Intuit.Dense.Ordinal.implication_ordinal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Ordinal.implication_ordinal

/-- info: 'Intuit.Dense.Ordinal.signature_implication_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Ordinal.signature_implication_scan
/-- info: 'Intuit.Dense.Ordinal.assignment_scan_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Ordinal.assignment_scan_coordinate

/-- info: 'Intuit.Dense.Ordinal.implication_scan_ordinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Ordinal.implication_scan_ordinal
/-- info: 'Intuit.Dense.Ordinal.pending_scan_ordinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Ordinal.pending_scan_ordinal

/-- info: 'Intuit.Dense.Ordinal.ordinal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Ordinal.ordinal
/-- info: 'Intuit.Dense.Ordinal.implicationScanOrdinal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Ordinal.implicationScanOrdinal
/-- info: 'Intuit.Dense.Ordinal.pendingScanOrdinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Ordinal.pendingScanOrdinal
