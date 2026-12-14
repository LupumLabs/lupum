import Intuit.Dense.Semantics
import MinervaOrder.IntuitionisticBoundaryAcceptance

/-! Exact subject, compiled exclusion positions and returned circuit storage. -/

namespace Minerva.Verification.Intuit.BoundaryFormula

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

abbrev Records := Option (Slice (Option dense.certificate.DenseExclusion))

def recordValues : Records → List (Option dense.certificate.DenseExclusion)
  | none => []
  | some table => table.val

def presentIndices (records : Records) : List Nat :=
  (List.range (recordValues records).length).filter fun i =>
    ((recordValues records).getD i none).isSome

def request : dense.universal.DenseClaim → BoundaryAssignment.RootClaim
  | .Forced => .forced
  | .NotForced => .notForced

def decode : formula.Node → Gate
  | .Atom i => .atom i.val
  | .Bottom => .bot
  | .Top => .top
  | .And l r => .and l.val r.val
  | .Or l r => .or l.val r.val
  | .Imp l r => .imp l.val r.val

abbrev Code (subject : frontier.FrontierQuery) (checked : Intuit.Frontier.Query.Valid subject) :=
  Intuit.BoundaryCoverage.program subject checked

abbrev Profile (subject : frontier.FrontierQuery) (checked : Intuit.Frontier.Query.Valid subject) :=
  Signature subject.observation.atoms.val (Code subject checked)

noncomputable def profileIndices {subject : frontier.FrontierQuery}
    (checked : Intuit.Frontier.Query.Valid subject) (listed : List (Profile subject checked)) : List Nat :=
  listed.map fun profile => (StorageNumbering.signatureIndex (Code subject checked) profile).val

noncomputable def circuit (subject : frontier.FrontierQuery)
    (checked : Intuit.Frontier.Query.Valid subject) (claim : dense.universal.DenseClaim)
    (listed : List (Profile subject checked)) : List Gate :=
  BoundaryCircuit.gates (Intuit.Presentation.semantic checked.observation)
    (Intuit.Model.semantic (Intuit.Presentation.rawModel subject.observation) checked.observation.model)
    (Code subject checked) (Intuit.Evaluation.root (Intuit.Frontier.Check.subject subject checked))
    (Intuit.BoundaryCoverage.point subject checked) (request claim) listed

def nodeCount (subject : frontier.FrontierQuery) (present : Nat) : Nat :=
  let worlds := subject.observation.reachability.rows.prefixes.val.length
  let nodes := subject.query.formula.nodes.val.length
  let implications := Intuit.Dense.implications subject
  2 + nodes * worlds * (4 * worlds + 1) + implications * worlds * 4 +
    worlds * worlds * implications * 3 + worlds * present * (2 * implications + 2) + 8

/-- Exact native layout work. The atom-scan allowance is retained even when no
record table is supplied and the member writer is skipped. -/
def writerWork (subject : frontier.FrontierQuery) (records : Records) : Nat :=
  let worlds := subject.observation.reachability.rows.prefixes.val.length
  let slots := (recordValues records).length
  subject.query.formula.nodes.val.length + worlds + slots +
    worlds * subject.query.formula.atoms.val + worlds * slots +
    nodeCount subject (presentIndices records).length

/-- The listed profiles are exactly the source slots compiled into the returned circuit.
The source table is not retained by the native formula or conclusion. -/
structure Written (subject : frontier.FrontierQuery) (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (records : Records)
    (listed : List (Profile subject checked)) (before after : Slice formula.Node)
    (result : dense.boundary.BoundaryFormula) : Prop where
  subjectEq : result.subject = subject
  claimEq : result.claim = claim
  indicesEq : profileIndices checked listed = presentIndices records
  bitsEq : result.formula.atoms = result.layout.atoms
  atomsEq : result.formula.atoms.val = Intuit.Dense.assignmentBits subject
  recordsEq : result.layout.records.val = listed.length
  countEq : result.layout.nodes.val = nodeCount subject listed.length
  workEq : result.layout.work.val = writerWork subject records
  prefixEq : result.formula.nodes.val = after.val.take result.layout.nodes.val
  circuitEq : result.formula.nodes.val.map decode = circuit subject checked claim listed
  valid : Intuit.Formula.Valid result.formula.atoms.val result.formula.nodes
  nonempty : result.formula.nodes.val.length ≠ 0
  lengthEq : after.val.length = before.val.length
  tailEq : ∀ i, result.layout.nodes.val ≤ i → after.val.getD i .Bottom = before.val.getD i .Bottom

theorem decode_bounded (atoms position : Nat) (node : formula.Node) :
    (decode node).Bounded atoms position ↔ Intuit.Formula.NodeValid atoms position node := by
  cases node <;> rfl

theorem presentIndices_none : presentIndices none = [] := rfl

theorem circuit_length (subject : frontier.FrontierQuery)
    (checked : Intuit.Frontier.Query.Valid subject) (claim : dense.universal.DenseClaim)
    (listed : List (Profile subject checked)) :
    (circuit subject checked claim listed).length = nodeCount subject listed.length := by
  rw [circuit, BoundaryCircuit.length_gates]
  have worlds := congrArg UScalar.val checked.observation.built.worlds
  change subject.observation.reachability.frame.worlds.val =
    subject.observation.reachability.rows.prefixes.val.length at worlds
  have implications := Intuit.Dense.formula_count subject.query.formula.nodes
    (Intuit.Frontier.Check.subject subject checked).nodes
  simp only [nodeCount, BoundaryCircuit.size, BoundaryCircuit.reconSize,
    BoundaryCircuit.chainSize, BoundaryCircuit.nonlocalSize, BoundaryCircuit.edgeSize,
    BoundaryCircuit.memberSize, BoundaryCircuit.memberSlotSize]
  rw [worlds, implications]
  simp only [Intuit.Dense.implications]
  ring

end Minerva.Verification.Intuit.BoundaryFormula

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.request' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.request

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.decode' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.decode

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.decode_bounded' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.decode_bounded

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Records' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Records

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.recordValues' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.recordValues

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.presentIndices' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.presentIndices

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.nodeCount' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.nodeCount

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.writerWork' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.writerWork

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.presentIndices_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.presentIndices_none

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Code

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Profile

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.profileIndices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.profileIndices

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.circuit

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Written

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.circuit_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.circuit_length
