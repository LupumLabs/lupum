import Minerva.Verification.Intuit.BoundaryFormula.Dimensions
import Minerva.Verification.Intuit.BoundaryFormula.Coordinates

/-! Checked native dimensions give the circuit's positional bounds. -/

namespace Minerva.Verification.Intuit.BoundaryFormula

open Aeneas Aeneas.Std Result WP intuit
open MinervaOrder.Intuitionistic.Finite

structure Shape (subject : frontier.FrontierQuery) (checked : Intuit.Frontier.Query.Valid subject)
    (listed : List (Profile subject checked)) (dims : dense.boundary.Dims) : Prop where
  worlds : dims.worlds.val = subject.observation.reachability.frame.worlds.val
  atoms : dims.atoms = subject.query.formula.atoms
  nodes : dims.nodes.val = subject.query.formula.nodes.val.length
  implications : dims.implications.val = (Code subject checked).impCount
  records : dims.records.val = listed.length
  chain : dims.chain.val = BoundaryCircuit.chainSize dims.worlds.val
  nonlocal : dims.nonlocal_base.val = 2 + BoundaryCircuit.reconSize dims.worlds.val dims.nodes.val
  edge : dims.edge_base.val = 2 + BoundaryCircuit.reconSize dims.worlds.val dims.nodes.val +
    BoundaryCircuit.nonlocalSize dims.worlds.val dims.implications.val
  member : dims.member_base.val = 2 + BoundaryCircuit.reconSize dims.worlds.val dims.nodes.val +
    BoundaryCircuit.nonlocalSize dims.worlds.val dims.implications.val +
    BoundaryCircuit.edgeSize dims.worlds.val dims.implications.val
  memberSlot : dims.member_slot.val = BoundaryCircuit.memberSlotSize dims.implications.val
  final : dims.final_base.val = BoundaryCircuit.finalBase dims.worlds.val dims.nodes.val
    dims.implications.val dims.records.val

theorem Shape.length {subject : frontier.FrontierQuery} {checked : Intuit.Frontier.Query.Valid subject}
    {listed : List (Profile subject checked)} {dims : dense.boundary.Dims}
    (shape : Shape subject checked listed dims) (claim : dense.universal.DenseClaim) :
    (circuit subject checked claim listed).length = dims.final_base.val + 8 := by
  rw [circuit, BoundaryCircuit.length_gates, shape.final, shape.worlds, shape.nodes,
    shape.implications, shape.records]
  simp only [BoundaryCircuit.size, BoundaryCircuit.finalBase]
  omega

theorem Shape.reconstruction_le {subject : frontier.FrontierQuery} {checked : Intuit.Frontier.Query.Valid subject}
    {listed : List (Profile subject checked)} {dims : dense.boundary.Dims}
    (shape : Shape subject checked listed dims) :
    dims.nonlocal_base.val ≤ dims.final_base.val := by
  rw [shape.nonlocal, shape.final]
  simp only [BoundaryCircuit.finalBase]
  omega

theorem Shape.implication_product {subject : frontier.FrontierQuery} {checked : Intuit.Frontier.Query.Valid subject}
    {listed : List (Profile subject checked)} {dims : dense.boundary.Dims}
    (shape : Shape subject checked listed dims) (bounded : dims.final_base.val + 8 ≤ Usize.max) :
    dims.worlds.val * dims.implications.val ≤ Usize.max := by
  rw [shape.final] at bounded
  simp only [BoundaryCircuit.finalBase, BoundaryCircuit.nonlocalSize] at bounded
  rw [Nat.mul_comm dims.worlds.val dims.implications.val]
  omega

theorem Shape.of_meaning {subject : frontier.FrontierQuery}
    (checked : Intuit.Frontier.Query.Valid subject) (listed : List (Profile subject checked))
    (implications slots records : Std.Usize) (dims : dense.boundary.Dims)
    (meaning : Dimensions.Meaning (Slice.len subject.observation.reachability.rows.prefixes)
      subject.query.formula.atoms (Slice.len subject.query.formula.nodes) implications slots records dims)
    (implicationCount : implications.val = Intuit.Dense.implications subject)
    (recordCount : records.val = listed.length) : Shape subject checked listed dims := by
  have codeCount := Intuit.Dense.formula_count subject.query.formula.nodes
    (Intuit.Frontier.Check.subject subject checked).nodes
  refine ⟨?_, meaning.atomsEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [meaning.worldsEq]
    exact (subject_worlds checked).symm
  · rw [meaning.nodesEq]; rfl
  · rw [meaning.implicationsEq, implicationCount]
    exact codeCount.symm
  · rw [meaning.recordsEq, recordCount]
  · rw [meaning.chainEq, meaning.worldsEq]
    simp only [BoundaryCircuit.chainSize]
    ring
  · rw [meaning.nonlocalEq, meaning.worldsEq, meaning.nodesEq]
    simp only [BoundaryCircuit.reconSize, BoundaryCircuit.chainSize]
    ring
  · rw [meaning.edgeEq, meaning.worldsEq, meaning.nodesEq, meaning.implicationsEq]
    simp only [BoundaryCircuit.reconSize, BoundaryCircuit.chainSize, BoundaryCircuit.nonlocalSize]
    ring
  · rw [meaning.memberEq, meaning.worldsEq, meaning.nodesEq, meaning.implicationsEq]
    simp only [BoundaryCircuit.reconSize, BoundaryCircuit.chainSize, BoundaryCircuit.nonlocalSize,
      BoundaryCircuit.edgeSize]
    ring
  · rw [meaning.memberSlotEq, meaning.implicationsEq]
    simp only [BoundaryCircuit.memberSlotSize]
    omega
  · rw [meaning.finalEq, meaning.worldsEq, meaning.nodesEq, meaning.implicationsEq, meaning.recordsEq]
    simp only [BoundaryCircuit.finalBase, BoundaryCircuit.reconSize, BoundaryCircuit.chainSize,
      BoundaryCircuit.nonlocalSize, BoundaryCircuit.edgeSize, BoundaryCircuit.memberSize,
      BoundaryCircuit.memberSlotSize]
    ring

theorem circuit_at {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile subject checked))
    (index : BoundaryCircuit.Idx subject.observation.reachability.frame.worlds.val
      subject.query.formula.nodes.val.length (Code subject checked).impCount listed.length) :
    (circuit subject checked claim listed).getD (BoundaryCircuit.pos index) .bot =
      BoundaryCircuit.gate (Intuit.Presentation.semantic checked.observation)
        (Intuit.Model.semantic (Intuit.Presentation.rawModel subject.observation) checked.observation.model)
        (Code subject checked) (Intuit.Evaluation.root (Intuit.Frontier.Check.subject subject checked))
        (Intuit.BoundaryCoverage.point subject checked) (request claim) listed index := by
  rw [circuit, List.getD_eq_getElem]
  exact BoundaryCircuit.gates_pos ..

theorem value_position (dims : dense.boundary.Dims)
    (chain : dims.chain.val = BoundaryCircuit.chainSize dims.worlds.val)
    (region : 2 + BoundaryCircuit.reconSize dims.worlds.val dims.nodes.val ≤ dims.final_base.val)
    (bounded : dims.final_base.val + 8 ≤ Usize.max)
    (node world : Std.Usize) (nodeBound : node.val < dims.nodes.val)
    (worldBound : world.val < dims.worlds.val) :
    ∃ value, dense.boundary.Dims.value dims node world = ok value ∧
      value.val = 2 + (node.val * dims.worlds.val + world.val) * dims.chain.val + dims.worlds.val * 4 := by
  have block : node.val * dims.worlds.val + world.val + 1 ≤ dims.nodes.val * dims.worlds.val := by
    have scaled := Nat.mul_le_mul_right dims.worlds.val nodeBound
    rw [Nat.succ_mul] at scaled
    omega
  have scaled := Nat.mul_le_mul_right dims.chain.val block
  have chainPositive : 0 < dims.chain.val := by rw [chain]; simp [BoundaryCircuit.chainSize]
  have baseBound : 2 + (node.val * dims.worlds.val + world.val) * dims.chain.val +
      dims.worlds.val * 4 < dims.final_base.val := by
    rw [Nat.add_mul, Nat.one_mul] at scaled
    simp only [BoundaryCircuit.reconSize] at region
    rw [←Nat.mul_assoc, ←chain] at region
    have chainValue : dims.chain.val = 1 + dims.worlds.val * 4 := chain
    omega
  have mulBound : node.val * dims.worlds.val ≤ node.val * dims.worlds.val + world.val := by omega
  have chainedBound : node.val * dims.worlds.val + world.val ≤
      (node.val * dims.worlds.val + world.val) * dims.chain.val :=
    Nat.le_mul_of_pos_right _ chainPositive
  obtain ⟨first, firstRun, firstValue⟩ := spec_imp_exists
    (Std.Usize.mul_spec (x := node) (y := dims.worlds) (by omega))
  obtain ⟨second, secondRun, secondValue⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := first) (y := world) (by omega))
  obtain ⟨third, thirdRun, thirdValue⟩ := spec_imp_exists
    (Std.Usize.mul_spec (x := second) (y := dims.chain) (by rw [secondValue, firstValue]; omega))
  obtain ⟨fourth, fourthRun, fourthValue⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := 2#usize) (y := third) (by scalar_tac))
  obtain ⟨fifth, fifthRun, fifthValue⟩ := spec_imp_exists
    (Std.Usize.mul_spec (x := dims.worlds) (y := 4#usize) (by scalar_tac))
  obtain ⟨value, lastRun, lastValue⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := fourth) (y := fifth) (by scalar_tac))
  refine ⟨value, ?_, ?_⟩
  · simp only [dense.boundary.Dims.value, firstRun, secondRun, thirdRun, fourthRun,
      fifthRun, lastRun, bind_tc_ok]
  · scalar_tac

end Minerva.Verification.Intuit.BoundaryFormula

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Shape

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Shape.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Shape.length

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Shape.of_meaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Shape.of_meaning

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.circuit_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.circuit_at

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.value_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.value_position

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Shape.reconstruction_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Shape.reconstruction_le

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Shape.implication_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Shape.implication_product
