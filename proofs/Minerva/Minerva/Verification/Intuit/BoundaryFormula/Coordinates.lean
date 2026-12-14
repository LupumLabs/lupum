import Minerva.Verification.Intuit.BoundaryFormula.Representation
import Intuit.Dense.Ordinals

/-! Circuit ordinals and captured scans select the same stored positions. -/

namespace Minerva.Verification.Intuit.BoundaryFormula

open Aeneas Aeneas.Std intuit
open MinervaOrder.Intuitionistic.Finite

theorem program_instruction {atoms : Nat} (nodes : Slice formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes) (count : Nat) (bound : count ≤ nodes.val.length)
    (position : Fin count) :
    (Intuit.Formula.program nodes valid count bound).instruction position =
      Intuit.Formula.instruction nodes.val[position.val] (valid ⟨position.val, by omega⟩) := by
  induction count with
  | zero => exact Fin.elim0 position
  | succ count ih =>
    induction position using Fin.lastCases with
    | last =>
      simp only [Intuit.Formula.program, Program.instruction_last]
      rfl
    | cast position =>
      simp only [Intuit.Formula.program, Program.instruction_castSucc]
      exact ih (by omega) position

theorem instruction_imp {atoms position : Nat} (entry : formula.Node)
    (valid : Intuit.Formula.NodeValid atoms position entry) (left right : Std.Usize)
    (raw : entry = .Imp left right) :
    ∃ a b : Fin position, Intuit.Formula.instruction entry valid = .imp a b ∧
      a.val = left.val ∧ b.val = right.val := by
  subst entry
  exact ⟨⟨left.val, valid.1⟩, ⟨right.val, valid.2⟩, rfl, rfl, rfl⟩

theorem instruction_congr {atoms position : Nat} (left right : formula.Node)
    (leftValid : Intuit.Formula.NodeValid atoms position left)
    (rightValid : Intuit.Formula.NodeValid atoms position right) (same : left = right) :
    Intuit.Formula.instruction left leftValid = Intuit.Formula.instruction right rightValid := by
  subst right
  rfl

theorem instruction_atom {atoms position : Nat} (entry : formula.Node)
    (valid : Intuit.Formula.NodeValid atoms position entry) (atom : Std.Usize)
    (raw : entry = .Atom atom) :
    ∃ a : Fin atoms, Intuit.Formula.instruction entry valid = .atom a ∧ a.val = atom.val := by
  subst entry
  exact ⟨⟨atom.val, valid⟩, rfl, rfl⟩

theorem instruction_bottom {atoms position : Nat} (entry : formula.Node)
    (valid : Intuit.Formula.NodeValid atoms position entry) (raw : entry = .Bottom) :
    Intuit.Formula.instruction entry valid = .bot := by subst entry; rfl

theorem instruction_top {atoms position : Nat} (entry : formula.Node)
    (valid : Intuit.Formula.NodeValid atoms position entry) (raw : entry = .Top) :
    Intuit.Formula.instruction entry valid = .top := by subst entry; rfl

theorem instruction_and {atoms position : Nat} (entry : formula.Node)
    (valid : Intuit.Formula.NodeValid atoms position entry) (left right : Std.Usize)
    (raw : entry = .And left right) :
    ∃ a b : Fin position, Intuit.Formula.instruction entry valid = .and a b ∧
      a.val = left.val ∧ b.val = right.val := by
  subst entry
  exact ⟨⟨left.val, valid.1⟩, ⟨right.val, valid.2⟩, rfl, rfl, rfl⟩

theorem instruction_or {atoms position : Nat} (entry : formula.Node)
    (valid : Intuit.Formula.NodeValid atoms position entry) (left right : Std.Usize)
    (raw : entry = .Or left right) :
    ∃ a b : Fin position, Intuit.Formula.instruction entry valid = .or a b ∧
      a.val = left.val ∧ b.val = right.val := by
  subst entry
  exact ⟨⟨left.val, valid.1⟩, ⟨right.val, valid.2⟩, rfl, rfl, rfl⟩

theorem implication_ordinal {atoms : Nat} (nodes : Slice formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes)
    (i : (Intuit.Formula.program nodes valid nodes.val.length le_rfl).Implications) :
    (Intuit.Formula.program nodes valid nodes.val.length le_rfl).impOrdinal i =
      (nodes.val.take ((Intuit.Formula.program nodes valid nodes.val.length le_rfl).implicationAt i).position.val).countP
        Intuit.Dense.isImplication := by
  let code := Intuit.Formula.program nodes valid nodes.val.length le_rfl
  let positions := Intuit.Dense.implicationPositions nodes valid
  let semantic : Intuit.Dense.ImplicationPosition nodes ≃ Fin code.impCount :=
    positions.symm.trans code.impEquiv
  have increasing : StrictMono semantic := by
    intro left right earlier
    change code.impOrdinal (positions.symm left) < code.impOrdinal (positions.symm right)
    have leftPosition : (code.implicationAt (positions.symm left)).position = left.val := by
      rw [←Intuit.Dense.implication_position nodes valid]
      exact congrArg Subtype.val (positions.apply_symm_apply left)
    have rightPosition : (code.implicationAt (positions.symm right)).position = right.val := by
      rw [←Intuit.Dense.implication_position nodes valid]
      exact congrArg Subtype.val (positions.apply_symm_apply right)
    exact code.impOrdinalAt_strictMono (leftPosition ▸ rightPosition ▸ earlier)
      (code.position_mem_impPositions _)
  let circuitOrder : Intuit.Dense.ImplicationPosition nodes ≃o Fin code.impCount :=
    { toEquiv := semantic, map_rel_iff' := increasing.le_iff_le }
  let scanOrder := (Intuit.Dense.Ordinal.ordering nodes.val Intuit.Dense.isImplication).trans
    (Fin.castOrderIso (Intuit.Dense.formula_count nodes valid).symm)
  have same : circuitOrder = scanOrder := Subsingleton.elim _ _
  have valueEq := congrArg (fun order => (order (positions i)).val) same
  change (code.impEquiv (positions.symm (positions i))).val =
    (nodes.val.take (positions i).val.val).countP Intuit.Dense.isImplication at valueEq
  simpa only [Equiv.symm_apply_apply, Program.impEquiv_val, positions,
    Intuit.Dense.implication_position] using valueEq

theorem pending_ordinal {subject : frontier.FrontierQuery}
    (checked : Intuit.Frontier.Query.Valid subject)
    (world : BoundaryAssignment.PendingWorld (Intuit.Presentation.semantic checked.observation)) :
    BoundaryAssignment.pendingOrdinal (Intuit.Presentation.semantic checked.observation) world.val =
      (subject.observation.reachability.rows.prefixes.val.take world.val.val).countP Intuit.Dense.isPending := by
  let presentation := Intuit.Presentation.semantic checked.observation
  have increasing : StrictMono (BoundaryAssignment.pendingEquiv presentation) := by
    intro left right earlier
    exact BoundaryAssignment.pendingOrdinal_strictMono presentation earlier
  let boundary : BoundaryAssignment.PendingWorld presentation ≃o
      Fin (Fintype.card (BoundaryAssignment.PendingWorld presentation)) :=
    { toEquiv := BoundaryAssignment.pendingEquiv presentation,
      map_rel_iff' := increasing.le_iff_le }
  have same : boundary = (monoEquivOfFin (BoundaryAssignment.PendingWorld presentation) rfl).symm :=
    Subsingleton.elim _ _
  have valueEq := congrArg (fun order => (order world).val) same
  exact valueEq.trans (Intuit.Dense.Ordinal.pending_ordinal checked.observation world)

theorem subject_worlds {subject : frontier.FrontierQuery}
    (checked : Intuit.Frontier.Query.Valid subject) :
    subject.observation.reachability.frame.worlds.val =
      subject.observation.reachability.rows.prefixes.val.length := by
  exact congrArg UScalar.val checked.observation.built.worlds

theorem subject_nonempty {subject : frontier.FrontierQuery}
    (checked : Intuit.Frontier.Query.Valid subject) :
    0 < subject.query.formula.nodes.val.length :=
  Nat.pos_of_ne_zero (Intuit.Frontier.Check.subject subject checked).nonempty

theorem raw_implication {subject : frontier.FrontierQuery}
    (checked : Intuit.Frontier.Query.Valid subject)
    (node : Fin subject.query.formula.nodes.val.length) (left right : Std.Usize)
    (raw : subject.query.formula.nodes.val.getD node.val .Bottom = .Imp left right) :
    ∃ i : (Code subject checked).Implications,
      ((Code subject checked).implicationAt i).position = node ∧
      ((Code subject checked).implicationAt i).antecedent.val = left.val ∧
      ((Code subject checked).implicationAt i).consequent.val = right.val ∧
      ((Code subject checked).impEquiv i).val =
        (subject.query.formula.nodes.val.take node.val).countP Intuit.Dense.isImplication := by
  let valid := (Intuit.Frontier.Check.subject subject checked).nodes
  let selected : Intuit.Dense.ImplicationPosition subject.query.formula.nodes :=
    ⟨node, by
      rw [List.getD_eq_getElem (hn := node.isLt)] at raw
      simp only [raw, Intuit.Dense.isImplication]⟩
  let i := (Intuit.Dense.implicationPositions subject.query.formula.nodes valid).symm selected
  have position : ((Code subject checked).implicationAt i).position = node := by
    rw [←Intuit.Dense.implication_position subject.query.formula.nodes valid]
    exact congrArg Subtype.val
      ((Intuit.Dense.implicationPositions subject.query.formula.nodes valid).apply_symm_apply selected)
  obtain ⟨a, b, operands, antecedent, consequent⟩ :=
    Intuit.Dense.program_operands subject.query.formula.nodes valid _ le_rfl i
  rw [position, raw] at operands
  have same := formula.Node.Imp.inj operands
  refine ⟨i, position, ?_, ?_, ?_⟩
  · exact antecedent.trans (congrArg UScalar.val same.1.symm)
  · exact consequent.trans (congrArg UScalar.val same.2.symm)
  · rw [Program.impEquiv_val, implication_ordinal, position]

theorem node_ordinal {subject : frontier.FrontierQuery}
    (checked : Intuit.Frontier.Query.Valid subject)
    (node : Fin subject.query.formula.nodes.val.length) (left right : Std.Usize)
    (raw : subject.query.formula.nodes.val.getD node.val .Bottom = .Imp left right) :
    (Code subject checked).impOrdinalAt node =
      (subject.query.formula.nodes.val.take node.val).countP Intuit.Dense.isImplication := by
  obtain ⟨i, position, _, _, ordinal⟩ := raw_implication checked node left right raw
  simpa only [Program.impEquiv_val, Program.impOrdinal, position] using ordinal

end Minerva.Verification.Intuit.BoundaryFormula

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.program_instruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.program_instruction

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.instruction_imp' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.instruction_imp

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.implication_ordinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.implication_ordinal

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.pending_ordinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.pending_ordinal

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.subject_worlds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.subject_worlds

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.subject_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.subject_nonempty

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.raw_implication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.raw_implication

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.node_ordinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.node_ordinal

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.instruction_congr' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.instruction_congr

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.instruction_atom' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.instruction_atom

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.instruction_bottom' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.instruction_bottom

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.instruction_top' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.instruction_top

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.instruction_and' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.instruction_and

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.instruction_or' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.instruction_or
