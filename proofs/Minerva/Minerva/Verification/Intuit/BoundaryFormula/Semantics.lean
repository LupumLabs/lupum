import Minerva.Verification.Intuit.BoundaryFormula.Representation
import Intuit.Cnf.Soundness

/-! Exact decoded gates transfer native asserted-CNF unsatisfiability. -/

namespace Minerva.Verification.Intuit.BoundaryFormula.Semantics

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

private theorem instruction_decoded {atoms position : Nat} (node : formula.Node)
    (valid : Intuit.Formula.NodeValid atoms position node) :
    (decode node).toInstruction ((decode_bounded atoms position node).mpr valid) =
      Intuit.Formula.instruction node valid := by
  cases node <;> rfl

theorem decoded_bounded (atoms : Nat) (nodes : Slice formula.Node) :
    Gates.Bounded atoms (nodes.val.map decode) ↔ Intuit.Formula.Valid atoms nodes := by
  constructor
  · intro bounded i
    have cell := bounded i.val (by simpa only [List.length_map] using i.isLt)
    rw [List.getElem_map] at cell
    exact (decode_bounded atoms i.val nodes.val[i.val]).mp cell
  · intro valid i inside
    have native : i < nodes.val.length := by simpa only [List.length_map] using inside
    rw [List.getElem_map]
    exact (decode_bounded atoms i nodes.val[i]).mpr (valid ⟨i, native⟩)

theorem program_decoded {atoms : Nat} (nodes : Slice formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes) (count : Nat) (bounded : count ≤ nodes.val.length) :
    Intuit.Formula.program nodes valid count bounded =
      Gates.toProgram atoms (nodes.val.map decode) ((decoded_bounded atoms nodes).mpr valid)
        count (by simpa only [List.length_map] using bounded) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [Intuit.Formula.program, Gates.toProgram, ih]
    congr 1
    simp only [List.getElem_map]
    convert (instruction_decoded nodes.val[count] (valid ⟨count, by omega⟩)).symm using 1
    rfl

theorem value_false (F : formula.Formula) (valid : Intuit.Formula.Valid F.atoms.val F.nodes)
    (nonempty : 0 < F.nodes.val.length)
    (unsatisfiable : ¬∃ values, CNF.Satisfies (Intuit.Cnf.asserted F) values)
    (values : Fin F.atoms.val → Bool) :
    Gates.value (Gate.extend values) (F.nodes.val.map decode) (F.nodes.val.length - 1) = false := by
  have falseRoot : (Intuit.Formula.program F.nodes valid F.nodes.val.length le_rfl).classical values
      ⟨F.nodes.val.length - 1, by omega⟩ = false := by
    apply Bool.eq_false_iff.mpr
    intro trueRoot
    obtain ⟨outputs, satisfied⟩ := (Program.extension_iff _ _ values).mpr
      (by simpa only [Program.classical_eq] using trueRoot)
    apply unsatisfiable
    refine ⟨Intuit.Cnf.assignment values outputs, ?_⟩
    rw [←Intuit.Cnf.numbered_asserted F valid nonempty, CNF.satisfies_rename,
      Intuit.Cnf.assignment_number]
    exact satisfied
  rw [program_decoded, Gates.classical_toProgram] at falseRoot
  exact falseRoot

theorem circuit_valid (subject : frontier.FrontierQuery) (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile subject checked))
    (atoms : Nat) (nodes : Slice formula.Node)
    (bits : atoms = Intuit.Dense.assignmentBits subject)
    (decoded : nodes.val.map decode = circuit subject checked claim listed) :
    Intuit.Formula.Valid atoms nodes := by
  apply (decoded_bounded atoms nodes).mp
  rw [decoded]
  have width : BoundaryAssignment.width (Intuit.Presentation.semantic checked.observation)
      (Code subject checked) = atoms := by
    rw [bits]
    exact Intuit.Dense.assignment_width subject checked
  rw [←width, circuit]
  exact BoundaryCircuit.gates_bounded _ _ _ _ _ _ _

theorem native_unsatisfiable {subject : frontier.FrontierQuery}
    {checked : Intuit.Frontier.Query.Valid subject} {claim : dense.universal.DenseClaim}
    {records : Records} {listed : List (Profile subject checked)}
    {before after : Slice formula.Node} {result : dense.boundary.BoundaryFormula}
    (written : Written subject checked claim records listed before after result)
    (unsatisfiable : ¬∃ values, CNF.Satisfies (Intuit.Cnf.asserted result.formula) values) :
    CNF.Unsatisfiable
      ((BoundaryCircuit.program (Intuit.Presentation.semantic checked.observation)
        (Intuit.Model.semantic (Intuit.Presentation.rawModel subject.observation) checked.observation.model)
        (Code subject checked) (Intuit.Evaluation.root (Intuit.Frontier.Check.subject subject checked))
        (Intuit.BoundaryCoverage.point subject checked) (request claim) listed).asserted
      (BoundaryCircuit.rootPosition (Intuit.Presentation.semantic checked.observation)
        (Intuit.Model.semantic (Intuit.Presentation.rawModel subject.observation) checked.observation.model)
        (Code subject checked) (Intuit.Evaluation.root (Intuit.Frontier.Check.subject subject checked))
        (Intuit.BoundaryCoverage.point subject checked) (request claim) listed)) := by
  rw [BoundaryCircuit.program, Gates.asserted_unsatisfiable_iff]
  have width : result.formula.atoms.val = BoundaryAssignment.width
      (Intuit.Presentation.semantic checked.observation) (Code subject checked) :=
    written.atomsEq.trans (Intuit.Dense.assignment_width subject checked).symm
  have lengths := congrArg List.length written.circuitEq
  simp only [List.length_map] at lengths
  have falsity := value_false result.formula written.valid (by have := written.nonempty; omega) unsatisfiable
  rw [written.circuitEq, width, lengths] at falsity
  intro values
  simpa only [circuit, BoundaryCircuit.rootPosition, BoundaryCircuit.length_gates] using falsity values

end Minerva.Verification.Intuit.BoundaryFormula.Semantics

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Semantics.decoded_bounded' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Semantics.decoded_bounded

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Semantics.program_decoded' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Semantics.program_decoded

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Semantics.value_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Semantics.value_false

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Semantics.circuit_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Semantics.circuit_valid

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Semantics.native_unsatisfiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Semantics.native_unsatisfiable
