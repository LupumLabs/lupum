import Intuit.Dense.Layout
import Intuit.Dense.Coordinates
import Intuit.BoundaryCoverage
import MinervaOrder.IntuitionisticTableAdmission

/-! Admitted production layouts have the exact finite signature and assignment cardinalities. -/

namespace Intuit.Dense

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

theorem power_refines (bits cells : Std.Usize) (budget : error.Budget) (pair : Std.Usize × error.Budget)
    (accepted : dense.power bits cells budget = ok (.Ok pair)) :
    TableAdmission.power bits.val cells.val = some pair.1.val ∧
      pair.2.remaining.val + bits.val = budget.remaining.val := by
  obtain ⟨result, run, outcome⟩ := power bits cells budget
  rw [run] at accepted
  cases result with
  | Err refusal => cases accepted
  | Ok actual =>
    cases accepted
    exact ⟨(TableAdmission.power_iff _ _ _).mpr ⟨outcome.1, outcome.2.1⟩, outcome.2.2⟩

theorem power_admission_iff (bits cells : Std.Usize) (budget : error.Budget) :
    (∃ pair, dense.power bits cells budget = ok (.Ok pair)) ↔
      TableAdmission.power bits.val cells.val = some (2 ^ bits.val) ∧ bits.val ≤ budget.remaining.val := by
  rw [power_accept_iff, TableAdmission.power_iff]
  simp only [true_and]

theorem signature_width (Q : frontier.FrontierQuery) (valid : Frontier.Query.Valid Q) :
    Q.observation.atoms.val + (BoundaryCoverage.program Q valid).impCount = signatureBits Q := by
  rw [formula_count]
  unfold signatureBits implications
  rw [(Frontier.Check.subject Q valid).vocabulary]

theorem assignment_width (Q : frontier.FrontierQuery) (valid : Frontier.Query.Valid Q) :
    Fintype.card (BoundaryAssignment.PendingWorld (Presentation.semantic valid.observation)) *
      (BoundaryCoverage.program Q valid).impCount = assignmentBits Q := by
  rw [pending_count, formula_count]
  rfl

theorem signature_cardinal (Q : frontier.FrontierQuery) (valid : Frontier.Query.Valid Q) :
    Fintype.card (Signature Q.observation.atoms.val (BoundaryCoverage.program Q valid)) =
      2 ^ signatureBits Q := by
  rw [Signature.cardinal, signature_width]

theorem assignment_cardinal (Q : frontier.FrontierQuery) (valid : Frontier.Query.Valid Q) :
    Fintype.card (BoundaryAssignment.Assignment (Presentation.semantic valid.observation)
      (BoundaryCoverage.program Q valid)) = 2 ^ assignmentBits Q := by
  rw [BoundaryAssignment.cardinal, assignment_width]

theorem constructed_coordinates (P : presentation.Presentation) (valid : Presentation.Valid P)
    (F : formula.Formula) (nodes : Intuit.Formula.Valid F.atoms.val F.nodes)
    (nonempty : F.nodes.val.length ≠ 0) (world : Std.Usize) (Q : frontier.FrontierQuery)
    (returned : frontier.Presentation.frontier_query P F world = ok (.Ok Q)) :
    ∃ checked : Frontier.Query.Valid Q, Q.observation = P ∧
      Intuit.Query.Matches (Presentation.rawModel P) F world Q.query ∧
      Fintype.card (Signature Q.observation.atoms.val (BoundaryCoverage.program Q checked)) =
        2 ^ (F.atoms.val + F.nodes.val.countP isImplication) ∧
      Fintype.card (BoundaryAssignment.Assignment (Presentation.semantic checked.observation)
        (BoundaryCoverage.program Q checked)) =
        2 ^ (P.reachability.rows.prefixes.val.countP isPending * F.nodes.val.countP isImplication) := by
  obtain ⟨same, matched, checked⟩ := Frontier.Query.valid_of_construction P valid F nodes nonempty world Q returned
  refine ⟨checked, same, matched, ?_, ?_⟩
  · exact (signature_cardinal Q checked).trans (by unfold signatureBits implications; rw [matched.2.1])
  · exact (assignment_cardinal Q checked).trans
      (by unfold assignmentBits pendingWorlds implications; rw [same, matched.2.1])

theorem layout_cardinal (Q : frontier.FrontierQuery) (valid : Frontier.Query.Valid Q)
    (limits : error.Limits) (sized : dense.DenseLayout)
    (accepted : dense.FrontierQuery.dense_layout Q limits = ok (.Ok sized)) :
    sized.subject = Q ∧
      sized.signatures.val = Fintype.card (Signature Q.observation.atoms.val (BoundaryCoverage.program Q valid)) ∧
      sized.cases.val = Fintype.card (BoundaryAssignment.Assignment
        (Presentation.semantic valid.observation) (BoundaryCoverage.program Q valid)) := by
  have matched := (layout_sound Q limits sized accepted).1
  exact ⟨matched.retained, matched.signatures.trans (signature_cardinal Q valid).symm,
    matched.cases.trans (assignment_cardinal Q valid).symm⟩

theorem layout_accept_iff_semantic (Q : frontier.FrontierQuery) (valid : Frontier.Query.Valid Q)
    (limits : error.Limits) :
    (∃ sized, dense.FrontierQuery.dense_layout Q limits = ok (.Ok sized)) ↔
      InputsReady Q limits ∧
      Fintype.card (Signature Q.observation.atoms.val (BoundaryCoverage.program Q valid)) ≤ limits.cells.val ∧
      Fintype.card (BoundaryAssignment.Assignment (Presentation.semantic valid.observation)
        (BoundaryCoverage.program Q valid)) ≤ limits.cells.val ∧
      sizingWork Q ≤ limits.work.val := by
  rw [layout_accept_iff, signature_cardinal, assignment_cardinal]
  exact ⟨fun ready => ⟨ready.input, ready.signatures, ready.cases, ready.work⟩,
    fun ⟨input, signatures, cases, work⟩ => ⟨input, signatures, cases, work⟩⟩

theorem constructed_layout (P : presentation.Presentation) (valid : Presentation.Valid P)
    (F : formula.Formula) (nodes : Intuit.Formula.Valid F.atoms.val F.nodes)
    (nonempty : F.nodes.val.length ≠ 0) (world : Std.Usize) (Q : frontier.FrontierQuery)
    (returned : frontier.Presentation.frontier_query P F world = ok (.Ok Q))
    (limits : error.Limits) (sized : dense.DenseLayout)
    (accepted : dense.FrontierQuery.dense_layout Q limits = ok (.Ok sized)) :
    ∃ checked : Frontier.Query.Valid Q, Q.observation = P ∧
      Intuit.Query.Matches (Presentation.rawModel P) F world Q.query ∧
      Matches Q sized ∧ Ready Q limits ∧
      sized.signatures.val = Fintype.card (Signature Q.observation.atoms.val (BoundaryCoverage.program Q checked)) ∧
      sized.cases.val = Fintype.card (BoundaryAssignment.Assignment
        (Presentation.semantic checked.observation) (BoundaryCoverage.program Q checked)) := by
  obtain ⟨same, matched, checked⟩ :=
    Frontier.Query.valid_of_construction P valid F nodes nonempty world Q returned
  have machine := layout_sound Q limits sized accepted
  have cardinal := layout_cardinal Q checked limits sized accepted
  exact ⟨checked, same, matched, machine.1, machine.2, cardinal.2⟩

end Intuit.Dense

/-- info: 'Intuit.Dense.signature_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.signature_width
/-- info: 'Intuit.Dense.assignment_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.assignment_width
/-- info: 'Intuit.Dense.signature_cardinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.signature_cardinal
/-- info: 'Intuit.Dense.assignment_cardinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.assignment_cardinal
/-- info: 'Intuit.Dense.constructed_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.constructed_coordinates

/-- info: 'Intuit.Dense.power_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.power_refines

/-- info: 'Intuit.Dense.power_admission_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.power_admission_iff

/-- info: 'Intuit.Dense.layout_cardinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.layout_cardinal

/-- info: 'Intuit.Dense.layout_accept_iff_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.layout_accept_iff_semantic

/-- info: 'Intuit.Dense.constructed_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.constructed_layout
