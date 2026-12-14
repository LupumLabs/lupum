import Intuit.Dense.SignatureAccess
import Intuit.Dense.AssignmentAccess

/-! Production reads agree with the complete semantic signature and assignment numbering. -/

namespace Intuit.Dense.Access

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

def signatureIndex (selected : dense.access.DenseSignature) (valid : ValidSignature selected)
    (checked : Frontier.Query.Valid selected.layout.subject) :
    Fin (2 ^ (selected.layout.subject.observation.atoms.val +
      (BoundaryCoverage.program selected.layout.subject checked).impCount)) :=
  ⟨selected.index.val, by
    rw [signature_width selected.layout.subject checked, ← valid.1.signatures]
    exact valid.2⟩

def assignmentIndex (selected : dense.access.DenseAssignment) (valid : ValidAssignment selected)
    (checked : Frontier.Query.Valid selected.layout.subject) :
    Fin (2 ^ (Fintype.card (BoundaryAssignment.PendingWorld (Presentation.semantic checked.observation)) *
      (BoundaryCoverage.program selected.layout.subject checked).impCount)) :=
  ⟨selected.index.val, by
    rw [assignment_width selected.layout.subject checked, ← valid.1.cases]
    exact valid.2⟩

theorem semantic_implication_node (Q : frontier.FrontierQuery) (checked : Frontier.Query.Valid Q)
    (i : (BoundaryCoverage.program Q checked).Implications) (node : Std.Usize)
    (position : node.val = ((BoundaryCoverage.program Q checked).implicationAt i).position.val) :
    implicationNode Q.query.formula.nodes node = true := by
  have inside : node.val < Q.query.formula.nodes.val.length := by
    rw [position]
    exact ((BoundaryCoverage.program Q checked).implicationAt i).position.isLt
  obtain ⟨a, b, entry, _, _⟩ :=
    program_operands Q.query.formula.nodes (Frontier.Check.subject Q checked).nodes _ le_rfl i
  simp only [implicationNode, inside, decide_true, Bool.true_and]
  rw [position, entry]
  rfl

theorem semantic_pending_world (Q : frontier.FrontierQuery) (checked : Frontier.Query.Valid Q)
    (world : BoundaryAssignment.PendingWorld (Presentation.semantic checked.observation))
    (raw : Std.Usize) (position : raw.val = world.val.val) :
    pendingWorld Q.observation.reachability.rows.prefixes raw = true := by
  let stored := pendingPositions checked.observation world
  have same : stored.val.val = raw.val := (pending_position checked.observation world).trans position.symm
  have inside : raw.val < Q.observation.reachability.rows.prefixes.val.length := by
    rw [← same]
    exact stored.val.isLt
  have chosen : isPending (Q.observation.reachability.rows.prefixes.val.getD raw.val ⟨0#usize, true⟩) = true := by
    rw [← same, List.getD_eq_getElem (hn := stored.val.isLt)]
    exact stored.property
  simp only [pendingWorld, inside, decide_true, Bool.true_and, chosen]

theorem atom_semantic (selected : dense.access.DenseSignature) (valid : ValidSignature selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (raw : Std.Usize)
    (inside : raw.val < selected.layout.subject.observation.atoms.val) :
    dense.access.DenseSignature.atom selected raw = ok (some
      (((StorageNumbering.signatureIndex (BoundaryCoverage.program selected.layout.subject checked)).symm
        (signatureIndex selected valid checked)).1 ⟨raw.val, inside⟩)) := by
  have inFormula : raw.val < selected.layout.subject.query.formula.atoms.val := by
    rw [(Frontier.Check.subject selected.layout.subject checked).vocabulary]
    exact inside
  rw [atom selected valid raw, if_pos inFormula, StorageNumbering.signature_atom]
  rfl

theorem signature_semantic (selected : dense.access.DenseSignature) (valid : ValidSignature selected)
    (checked : Frontier.Query.Valid selected.layout.subject)
    (i : (BoundaryCoverage.program selected.layout.subject checked).Implications)
    (raw : Std.Usize)
    (position : raw.val = ((BoundaryCoverage.program selected.layout.subject checked).implicationAt i).position.val)
    (limits : error.Limits) (ready : InputsReady selected.layout.subject limits)
    (work : raw.val ≤ limits.work.val) :
    dense.access.DenseSignature.implication selected raw limits = ok (.Ok (some
      (((StorageNumbering.signatureIndex (BoundaryCoverage.program selected.layout.subject checked)).symm
        (signatureIndex selected valid checked)).2 i))) := by
  rw [signature selected valid raw limits ready,
    semantic_implication_node selected.layout.subject checked i raw position]
  simp only [ite_true, work]
  rw [Ordinal.signature_implication_scan]
  simp only [signatureIndex, position]

theorem assignment_semantic (selected : dense.access.DenseAssignment) (valid : ValidAssignment selected)
    (checked : Frontier.Query.Valid selected.layout.subject)
    (world : BoundaryAssignment.PendingWorld (Presentation.semantic checked.observation))
    (i : (BoundaryCoverage.program selected.layout.subject checked).Implications)
    (rawWorld rawNode : Std.Usize) (worldPosition : rawWorld.val = world.val.val)
    (nodePosition : rawNode.val = ((BoundaryCoverage.program selected.layout.subject checked).implicationAt i).position.val)
    (limits : error.Limits) (ready : InputsReady selected.layout.subject limits)
    (work : rawWorld.val + rawNode.val ≤ limits.work.val) :
    dense.access.DenseAssignment.implication selected rawWorld rawNode limits = ok (.Ok (some
      ((StorageNumbering.assignmentIndex (Presentation.semantic checked.observation)
        (BoundaryCoverage.program selected.layout.subject checked)).symm
          (assignmentIndex selected valid checked) world i))) := by
  rw [assignment selected valid rawWorld rawNode limits ready,
    semantic_implication_node selected.layout.subject checked i rawNode nodePosition,
    semantic_pending_world selected.layout.subject checked world rawWorld worldPosition]
  simp only [Bool.and_self, ite_true, work]
  rw [Ordinal.assignment_scan_coordinate]
  simp only [assignmentIndex, worldPosition, nodePosition, valid.1.implications,
    implications, Nat.add_comm, Nat.mul_comm]

theorem constructed_signature (Q : frontier.FrontierQuery) (limits : error.Limits) (layout : dense.DenseLayout)
    (admitted : dense.FrontierQuery.dense_layout Q limits = ok (.Ok layout))
    (index : Std.Usize) (selected : dense.access.DenseSignature)
    (returned : dense.access.DenseLayout.signature layout index = ok (some selected)) :
    selected.layout.subject = Q ∧ selected.index = index ∧ ValidSignature selected := by
  have matched := (layout_sound Q limits layout admitted).1
  have retained : Matches layout.subject layout := by rw [matched.retained]; exact matched
  obtain ⟨same, word, valid⟩ := selected_signature layout retained index selected returned
  exact ⟨same ▸ matched.retained, word, valid⟩

theorem constructed_assignment (Q : frontier.FrontierQuery) (limits : error.Limits) (layout : dense.DenseLayout)
    (admitted : dense.FrontierQuery.dense_layout Q limits = ok (.Ok layout))
    (index : Std.Usize) (selected : dense.access.DenseAssignment)
    (returned : dense.access.DenseLayout.assignment layout index = ok (some selected)) :
    selected.layout.subject = Q ∧ selected.index = index ∧ ValidAssignment selected := by
  have matched := (layout_sound Q limits layout admitted).1
  have retained : Matches layout.subject layout := by rw [matched.retained]; exact matched
  obtain ⟨same, word, valid⟩ := selected_assignment layout retained index selected returned
  exact ⟨same ▸ matched.retained, word, valid⟩

end Intuit.Dense.Access

/-- info: 'Intuit.Dense.Access.signatureIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.signatureIndex
/-- info: 'Intuit.Dense.Access.assignmentIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.assignmentIndex
/-- info: 'Intuit.Dense.Access.semantic_implication_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.semantic_implication_node
/-- info: 'Intuit.Dense.Access.semantic_pending_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.semantic_pending_world
/-- info: 'Intuit.Dense.Access.atom_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.atom_semantic
/-- info: 'Intuit.Dense.Access.signature_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.signature_semantic
/-- info: 'Intuit.Dense.Access.assignment_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.assignment_semantic
/-- info: 'Intuit.Dense.Access.constructed_signature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.constructed_signature
/-- info: 'Intuit.Dense.Access.constructed_assignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.constructed_assignment
