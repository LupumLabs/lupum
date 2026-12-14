import Minerva.Verification.Intuit.BoundaryFormula.Buffer
import Minerva.Verification.Intuit.BoundaryFormula.Geometry

/-! The captured defect writers fill their semantic regions and retain every other cell. -/

set_option maxHeartbeats 1800000

namespace Minerva.Verification.Intuit.BoundaryFormula.Defects

open Aeneas Aeneas.Std Result ControlFlow WP intuit
open MinervaOrder.Intuitionistic.Finite

private theorem nonlocal_end {subject : frontier.FrontierQuery}
    {checked : Intuit.Frontier.Query.Valid subject} {listed : List (Profile subject checked)}
    {dims : dense.boundary.Dims} (shape : Shape subject checked listed dims) :
    dims.nonlocal_base.val + dims.implications.val * dims.worlds.val * 4 = dims.edge_base.val := by
  rw [shape.nonlocal, shape.edge]

private theorem edge_end {subject : frontier.FrontierQuery}
    {checked : Intuit.Frontier.Query.Valid subject} {listed : List (Profile subject checked)}
    {dims : dense.boundary.Dims} (shape : Shape subject checked listed dims) :
    dims.edge_base.val + dims.worlds.val * dims.worlds.val * dims.implications.val * 3 =
      dims.member_base.val := by
  rw [shape.edge, shape.member]

private theorem member_end {subject : frontier.FrontierQuery}
    {checked : Intuit.Frontier.Query.Valid subject} {listed : List (Profile subject checked)}
    {dims : dense.boundary.Dims} (shape : Shape subject checked listed dims) :
    dims.member_base.val + dims.worlds.val * dims.records.val * dims.member_slot.val =
      dims.final_base.val := by
  rw [shape.member, shape.memberSlot, shape.final]

private theorem recon_region {subject : frontier.FrontierQuery}
    {checked : Intuit.Frontier.Query.Valid subject} {listed : List (Profile subject checked)}
    {dims : dense.boundary.Dims} (shape : Shape subject checked listed dims) :
    2 + BoundaryCircuit.reconSize dims.worlds.val dims.nodes.val ≤ dims.final_base.val := by
  rw [shape.final]
  simp only [BoundaryCircuit.finalBase]
  omega

private def finalGate (dims : dense.boundary.Dims) (root : Nat)
    (claim : dense.universal.DenseClaim) (slot : Nat) : Gate :=
  let base := dims.final_base.val
  let nonlocal := if dims.implications.val * dims.worlds.val = 0 then 0 else dims.edge_base.val - 1
  let edges := if dims.worlds.val * dims.worlds.val * dims.implications.val = 0 then 0
    else dims.member_base.val - 1
  let members := if dims.worlds.val * dims.records.val = 0 then 0 else dims.final_base.val - 1
  if slot = 0 then .imp root 0
  else if slot = 1 then .imp base 0
  else if slot = 2 then .imp nonlocal 0
  else if slot = 3 then .imp edges 0
  else if slot = 4 then .imp members 0
  else if slot = 5 then .and (match claim with | .Forced => base | .NotForced => base + 1) (base + 2)
  else if slot = 6 then .and (base + 3) (base + 4)
  else .and (base + 5) (base + 6)

private theorem final_cells {subject : frontier.FrontierQuery}
    (checked : Intuit.Frontier.Query.Valid subject) (claim : dense.universal.DenseClaim)
    (listed : List (Profile subject checked)) (dims : dense.boundary.Dims)
    (shape : Shape subject checked listed dims) (slot : Fin 8) :
    (circuit subject checked claim listed).getD (dims.final_base.val + slot.val) .bot =
      finalGate dims
        (2 + ((dims.nodes.val - 1) * dims.worlds.val + subject.query.world.val) * dims.chain.val +
          dims.worlds.val * 4) claim slot.val := by
  have position : dims.final_base.val = BoundaryCircuit.finalBase
      subject.observation.reachability.frame.worlds.val subject.query.formula.nodes.val.length
      (Code subject checked).impCount listed.length := by
    rw [shape.final, shape.worlds, shape.nodes, shape.implications, shape.records]
  have gateAt := circuit_at checked claim listed (.inr (.inr (.inr (.inr (.inr slot)))))
  rw [BoundaryCircuit.pos_final, ←position] at gateAt
  rw [gateAt]
  simp only [BoundaryCircuit.gate, BoundaryCircuit.finalGate]
  have nonlocal : (if dims.implications.val * dims.worlds.val = 0 then 0 else dims.edge_base.val - 1) =
      BoundaryCircuit.nonlocalResult dims.worlds.val dims.nodes.val dims.implications.val := by
    simp only [BoundaryCircuit.nonlocalResult, BoundaryCircuit.prevNonlocal]
    split <;> rename_i test
    · rfl
    · rw [←nonlocal_end shape, shape.nonlocal]
      omega
  have edges : (if dims.worlds.val * dims.worlds.val * dims.implications.val = 0 then 0
      else dims.member_base.val - 1) =
      BoundaryCircuit.edgeResult dims.worlds.val dims.nodes.val dims.implications.val := by
    simp only [BoundaryCircuit.edgeResult, BoundaryCircuit.prevEdge]
    split <;> rename_i test
    · rfl
    · rw [←edge_end shape, shape.edge]
      omega
  have members : (if dims.worlds.val * dims.records.val = 0 then 0 else dims.final_base.val - 1) =
      BoundaryCircuit.memberResult dims.worlds.val dims.nodes.val dims.implications.val dims.records.val := by
    simp only [BoundaryCircuit.memberResult, BoundaryCircuit.prevMember]
    split <;> rename_i test
    · rfl
    · rw [←member_end shape, shape.member, shape.memberSlot]
      have count : dims.worlds.val * dims.records.val = (dims.worlds.val * dims.records.val - 1) + 1 := by omega
      rw [count, Nat.add_mul]
      simp only [Nat.add_sub_cancel, Nat.one_mul, BoundaryCircuit.memberSlotSize]
      omega
  simp only [finalGate, nonlocal, edges, members]
  rw [shape.worlds, shape.nodes, shape.implications, shape.records, shape.chain, shape.worlds]
  simp only [position, BoundaryCircuit.valuePos, BoundaryCircuit.reconBase]
  cases claim <;> rfl

theorem write_final (subject : frontier.FrontierQuery)
    (checked : Intuit.Frontier.Query.Valid subject) (claim : dense.universal.DenseClaim)
    (listed : List (Profile subject checked)) (storage : Slice formula.Node)
    (dims : dense.boundary.Dims) (shape : Shape subject checked listed dims)
    (room : dims.final_base.val + 8 ≤ storage.val.length)
    (bounded : dims.final_base.val + 8 ≤ Usize.max) :
    ∃ after, dense.boundary.write_final subject claim storage dims = ok after ∧
      Filled (circuit subject checked claim listed) storage after dims.final_base.val
        (dims.final_base.val + 8) := by
  have nonempty : 0 < dims.nodes.val := by rw [shape.nodes]; exact subject_nonempty checked
  have world : subject.query.world.val < dims.worlds.val := by
    rw [shape.worlds]; exact (Intuit.Frontier.Check.subject subject checked).world
  obtain ⟨last, lastRun, lastValue⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := dims.nodes) (y := 1#usize) (by scalar_tac))
  have lastPosition : last.val = dims.nodes.val - 1 := by simpa using lastValue.1
  obtain ⟨root, rootRun, rootValue⟩ := value_position dims shape.chain (recon_region shape) bounded
    last subject.query.world (by omega) world
  have rootPosition : root.val = 2 + ((dims.nodes.val - 1) * dims.worlds.val + subject.query.world.val) *
      dims.chain.val + dims.worlds.val * 4 := by simpa only [lastPosition] using rootValue
  have nlEnd := nonlocal_end shape
  have edgeEnd := edge_end shape
  have memberEnd := member_end shape
  have membersBefore : dims.member_base.val ≤ dims.final_base.val := by omega
  have edgesBefore : dims.edge_base.val ≤ dims.final_base.val := by omega
  have nworlds : 0 < dims.worlds.val := by omega
  have square : dims.worlds.val * dims.worlds.val ≤ dims.final_base.val := by
    have reconstruction := recon_region shape
    have nodesPositive : 1 ≤ dims.nodes.val := by omega
    have scaled := Nat.mul_le_mul_right
      (dims.worlds.val * BoundaryCircuit.chainSize dims.worlds.val) nodesPositive
    have value : dims.worlds.val * dims.worlds.val ≤
        dims.worlds.val * BoundaryCircuit.chainSize dims.worlds.val := by
      simp only [BoundaryCircuit.chainSize]
      nlinarith
    simp only [BoundaryCircuit.reconSize] at reconstruction
    omega
  have memberSlots : 1 ≤ dims.member_slot.val := by
    rw [shape.memberSlot]; simp [BoundaryCircuit.memberSlotSize]
  have memberCount := Nat.le_mul_of_pos_right (dims.worlds.val * dims.records.val) memberSlots
  obtain ⟨nlCount, nlRun, nlValue⟩ := spec_imp_exists
    (Std.Usize.mul_spec (x := dims.implications) (y := dims.worlds) (by omega))
  obtain ⟨nonlocal, nonlocalRun, nonlocalValue⟩ :
      ∃ result : Std.Usize, (if nlCount = 0#usize then ok 0#usize else dims.edge_base - 1#usize) = ok result ∧
        result.val = if dims.implications.val * dims.worlds.val = 0 then 0 else dims.edge_base.val - 1 := by
    by_cases zero : nlCount = 0#usize
    · exact ⟨0#usize, by simp only [zero, ite_true], by simp_all⟩
    · obtain ⟨result, run, value⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := dims.edge_base) (y := 1#usize) (by scalar_tac))
      refine ⟨result, by simp only [zero, ite_false, run], ?_⟩
      have nonzero : nlCount.val ≠ 0 := by scalar_tac
      simp only [←nlValue, if_neg nonzero]
      simpa using value.1
  obtain ⟨worldPairs, squareRun, squareValue⟩ := spec_imp_exists
    (Std.Usize.mul_spec (x := dims.worlds) (y := dims.worlds) (by omega))
  obtain ⟨edgeCount, edgeRun, edgeValue⟩ := spec_imp_exists
    (Std.Usize.mul_spec (x := worldPairs) (y := dims.implications) (by scalar_tac))
  obtain ⟨edges, edgesRun, edgesValue⟩ :
      ∃ result : Std.Usize, (if edgeCount = 0#usize then ok 0#usize else dims.member_base - 1#usize) = ok result ∧
        result.val = if dims.worlds.val * dims.worlds.val * dims.implications.val = 0 then 0
          else dims.member_base.val - 1 := by
    by_cases zero : edgeCount = 0#usize
    · exact ⟨0#usize, by simp only [zero, ite_true], by simp_all⟩
    · obtain ⟨result, run, value⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := dims.member_base) (y := 1#usize) (by scalar_tac))
      refine ⟨result, by simp only [zero, ite_false, run], ?_⟩
      have nonzero : edgeCount.val ≠ 0 := by scalar_tac
      simp only [←squareValue, ←edgeValue, if_neg nonzero]
      simpa using value.1
  obtain ⟨recordCount, recordRun, recordValue⟩ := spec_imp_exists
    (Std.Usize.mul_spec (x := dims.worlds) (y := dims.records) (by omega))
  obtain ⟨members, membersRun, membersValue⟩ :
      ∃ result : Std.Usize, (if recordCount = 0#usize then ok 0#usize else dims.final_base - 1#usize) = ok result ∧
        result.val = if dims.worlds.val * dims.records.val = 0 then 0 else dims.final_base.val - 1 := by
    by_cases zero : recordCount = 0#usize
    · exact ⟨0#usize, by simp only [zero, ite_true], by simp_all⟩
    · obtain ⟨result, run, value⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := dims.final_base) (y := 1#usize) (by scalar_tac))
      refine ⟨result, by simp only [zero, ite_false, run], ?_⟩
      have nonzero : recordCount.val ≠ 0 := by scalar_tac
      simp only [←recordValue, if_neg nonzero]
      simpa using value.1
  let target := circuit subject checked claim listed
  have cell := final_cells checked claim listed dims shape
  have initial : Filled target storage storage dims.final_base.val dims.final_base.val := Filled.empty ..
  obtain ⟨s0, run0, fill0⟩ := initial.update (by omega) dims.final_base rfl (by omega)
    (.Imp root 0#usize) (by simpa [target, rootPosition, finalGate, decode] using (cell ⟨0, by omega⟩).symm)
  obtain ⟨p1, p1Run, p1Value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := dims.final_base) (y := 1#usize) (by scalar_tac))
  obtain ⟨s1, run1, fill1⟩ := fill0.update (by omega) p1 (by scalar_tac) (by rw [fill0.length]; omega)
    (.Imp dims.final_base 0#usize) (by simpa [target, finalGate, decode] using (cell ⟨1, by omega⟩).symm)
  obtain ⟨p2, p2Run, p2Value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := dims.final_base) (y := 2#usize) (by scalar_tac))
  obtain ⟨s2, run2, fill2⟩ := fill1.update (by omega) p2 (by scalar_tac) (by rw [fill1.length]; omega)
    (.Imp nonlocal 0#usize) (by simpa [target, finalGate, decode, nonlocalValue, Nat.add_assoc] using (cell ⟨2, by omega⟩).symm)
  obtain ⟨p3, p3Run, p3Value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := dims.final_base) (y := 3#usize) (by scalar_tac))
  obtain ⟨s3, run3, fill3⟩ := fill2.update (by omega) p3 (by scalar_tac) (by rw [fill2.length]; omega)
    (.Imp edges 0#usize) (by simpa [target, finalGate, decode, edgesValue, Nat.add_assoc] using (cell ⟨3, by omega⟩).symm)
  obtain ⟨p4, p4Run, p4Value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := dims.final_base) (y := 4#usize) (by scalar_tac))
  obtain ⟨s4, run4, fill4⟩ := fill3.update (by omega) p4 (by scalar_tac) (by rw [fill3.length]; omega)
    (.Imp members 0#usize) (by simpa [target, finalGate, decode, membersValue, Nat.add_assoc] using (cell ⟨4, by omega⟩).symm)
  let wrong := match claim with | .Forced => dims.final_base | .NotForced => p1
  obtain ⟨p5, p5Run, p5Value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := dims.final_base) (y := 5#usize) (by scalar_tac))
  obtain ⟨s5, run5, fill5⟩ := fill4.update (by omega) p5 (by scalar_tac) (by rw [fill4.length]; omega)
    (.And wrong p2) (by cases claim <;> simpa [target, wrong, finalGate, decode, p1Value, p2Value, Nat.add_assoc] using (cell ⟨5, by omega⟩).symm)
  obtain ⟨p6, p6Run, p6Value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := dims.final_base) (y := 6#usize) (by scalar_tac))
  obtain ⟨s6, run6, fill6⟩ := fill5.update (by omega) p6 (by scalar_tac) (by rw [fill5.length]; omega)
    (.And p3 p4) (by simpa [target, finalGate, decode, p3Value, p4Value, Nat.add_assoc] using (cell ⟨6, by omega⟩).symm)
  obtain ⟨p7, p7Run, p7Value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := dims.final_base) (y := 7#usize) (by scalar_tac))
  obtain ⟨after, run7, fill7⟩ := fill6.update (by omega) p7 (by scalar_tac) (by rw [fill6.length]; omega)
    (.And p5 p6) (by simpa [target, finalGate, decode, p5Value, p6Value, Nat.add_assoc] using (cell ⟨7, by omega⟩).symm)
  refine ⟨after, ?_, ?_⟩
  · cases claim <;> simp only [wrong] at run5 ⊢
    all_goals simp only [dense.boundary.write_final, frontier.FrontierQuery.impl.query, query.Query.impl.world,
      lastRun, rootRun, nlRun, nonlocalRun, squareRun, edgeRun, edgesRun, recordRun, membersRun,
      run0, p1Run, run1, p2Run, run2, p3Run, run3, p4Run, run4, p5Run, run5, p6Run, run6,
      p7Run, run7, bind_tc_ok]

  · simpa only [Nat.add_assoc] using fill7

private def valueAt (dims : dense.boundary.Dims) (node world : Nat) : Nat :=
  2 + (node * dims.worlds.val + world) * dims.chain.val + dims.worlds.val * 4

private def nonlocalGate (dims : dense.boundary.Dims) (node ordinal left right world slot : Nat) : Gate :=
  let block := ordinal * dims.worlds.val + world
  let base := dims.nonlocal_base.val + block * 4
  if slot = 0 then .and (valueAt dims node world) (valueAt dims left world)
  else if slot = 1 then .imp (valueAt dims right world) 0
  else if slot = 2 then .and base (base + 1)
  else .or (if block = 0 then 0 else base - 1) (base + 2)

private theorem nonlocal_cells {subject : frontier.FrontierQuery}
    (checked : Intuit.Frontier.Query.Valid subject) (claim : dense.universal.DenseClaim)
    (listed : List (Profile subject checked)) (dims : dense.boundary.Dims)
    (shape : Shape subject checked listed dims)
    (node : Fin subject.query.formula.nodes.val.length) (ordinal left right world : Std.Usize)
    (raw : subject.query.formula.nodes.val.getD node.val .Bottom = .Imp left right)
    (scan : ordinal.val = (subject.query.formula.nodes.val.take node.val).countP Intuit.Dense.isImplication)
    (worldBound : world.val < dims.worlds.val) (slot : Fin 4) :
    (circuit subject checked claim listed).getD
      (dims.nonlocal_base.val + (ordinal.val * dims.worlds.val + world.val) * 4 + slot.val) .bot =
      nonlocalGate dims node.val ordinal.val left.val right.val world.val slot.val := by
  obtain ⟨i, position, antecedent, consequent, numbered⟩ := raw_implication checked node left right raw
  let w : Fin subject.observation.reachability.frame.worlds.val := ⟨world.val, by rw [←shape.worlds]; exact worldBound⟩
  let u := finProdFinEquiv ((Code subject checked).impEquiv i, w)
  have ordinalEq : ((Code subject checked).impEquiv i).val = ordinal.val := numbered.trans scan.symm
  have number : u.val = ordinal.val * subject.observation.reachability.frame.worlds.val + world.val := by
    simp only [u, finProdFinEquiv, Equiv.coe_fn_mk, ordinalEq, w]
    ring
  have base : BoundaryCircuit.nonlocalBase
      subject.observation.reachability.frame.worlds.val subject.query.formula.nodes.val.length
      (Code subject checked).impCount u = dims.nonlocal_base.val + (ordinal.val * dims.worlds.val + world.val) * 4 := by
    simp only [BoundaryCircuit.nonlocalBase, number]
    rw [shape.nonlocal, shape.worlds, shape.nodes]
  have previous : BoundaryCircuit.prevNonlocal subject.observation.reachability.frame.worlds.val
      subject.query.formula.nodes.val.length u.val =
      if ordinal.val * dims.worlds.val + world.val = 0 then 0
        else dims.nonlocal_base.val + (ordinal.val * dims.worlds.val + world.val) * 4 - 1 := by
    rw [BoundaryCircuit.prevNonlocal, number, shape.nonlocal, shape.worlds, shape.nodes]
    split <;> rename_i test
    · rfl
    · omega
  have gateAt := circuit_at checked claim listed (.inr (.inr (.inl (u, slot))))
  rw [BoundaryCircuit.pos_nonlocal, base] at gateAt
  rw [gateAt]
  simp only [BoundaryCircuit.gate, BoundaryCircuit.nonlocalGate, u, Equiv.symm_apply_apply,
    position]
  simp only [nonlocalGate, valueAt]
  rw [shape.chain, shape.worlds]
  simp only [BoundaryCircuit.valuePos, BoundaryCircuit.reconBase, w, antecedent, consequent]
  dsimp only [u, w] at base previous
  simp only [base, previous, shape.worlds, Nat.add_zero]

private theorem nonlocal_blocks {subject : frontier.FrontierQuery}
    (checked : Intuit.Frontier.Query.Valid subject) (claim : dense.universal.DenseClaim)
    (listed : List (Profile subject checked)) (storage : Slice formula.Node)
    (dims : dense.boundary.Dims) (shape : Shape subject checked listed dims)
    (room : dims.final_base.val + 8 ≤ storage.val.length)
    (bounded : dims.final_base.val + 8 ≤ Usize.max)
    (node ordinal left right : Std.Usize) (nodeBound : node.val < subject.query.formula.nodes.val.length)
    (raw : subject.query.formula.nodes.val.getD node.val .Bottom = .Imp left right)
    (scan : ordinal.val = (subject.query.formula.nodes.val.take node.val).countP Intuit.Dense.isImplication)
    (ordinalBound : ordinal.val < dims.implications.val) :
    ∃ after, dense.boundary.write_nonlocal_blocks node ordinal left right storage dims = ok after ∧
      Filled (circuit subject checked claim listed) storage after
        (dims.nonlocal_base.val + ordinal.val * dims.worlds.val * 4)
        (dims.nonlocal_base.val + (ordinal.val + 1) * dims.worlds.val * 4) := by
  let target := circuit subject checked claim listed
  let start := dims.nonlocal_base.val + ordinal.val * dims.worlds.val * 4
  let inv := fun state : Slice formula.Node × Std.Usize =>
    state.2.val ≤ dims.worlds.val ∧ Filled target storage state.1 start
      (dims.nonlocal_base.val + (ordinal.val * dims.worlds.val + state.2.val) * 4)
  have valid := (Intuit.Frontier.Check.subject subject checked).nodes ⟨node.val, nodeBound⟩
  have operands : left.val < dims.nodes.val ∧ right.val < dims.nodes.val := by
    rw [List.getD_eq_getElem (hn := nodeBound)] at raw
    rw [raw] at valid
    change left.val < node.val ∧ right.val < node.val at valid
    rw [shape.nodes]
    omega
  have nodeIn : node.val < dims.nodes.val := by rw [shape.nodes]; exact nodeBound
  have nlEnd := nonlocal_end shape
  have edgeEnd := edge_end shape
  have memberEnd := member_end shape
  have edgeBefore : dims.edge_base.val ≤ dims.final_base.val := by omega
  have ordinalScaled := Nat.mul_le_mul_right dims.worlds.val ordinalBound
  rw [Nat.succ_mul] at ordinalScaled
  unfold dense.boundary.write_nonlocal_blocks dense.boundary.write_nonlocal_blocks_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => dims.worlds.val - state.2.val)
  · rintro ⟨current, world⟩ ⟨worldBound, filled⟩
    change world.val ≤ dims.worlds.val at worldBound
    change Filled target storage current start
      (dims.nonlocal_base.val + (ordinal.val * dims.worlds.val + world.val) * 4) at filled
    change dense.boundary.write_nonlocal_blocks_loop.body node ordinal left right dims current world ⦃ _ ⦄
    rw [dense.boundary.write_nonlocal_blocks_loop.body]
    by_cases more : world.val < dims.worlds.val
    · have inside : world < dims.worlds := more
      simp only [inside, ite_true]
      have blockBound : ordinal.val * dims.worlds.val + world.val + 1 ≤ dims.implications.val * dims.worlds.val := by omega
      have finishBound : dims.nonlocal_base.val + (ordinal.val * dims.worlds.val + world.val) * 4 + 4 ≤
          dims.edge_base.val := by omega
      obtain ⟨product, productRun, productValue⟩ := spec_imp_exists
        (Std.Usize.mul_spec (x := ordinal) (y := dims.worlds) (by omega))
      obtain ⟨block, blockRun, blockValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := product) (y := world) (by omega))
      have blockPosition : block.val = ordinal.val * dims.worlds.val + world.val := by omega
      obtain ⟨offset, offsetRun, offsetValue⟩ := spec_imp_exists
        (Std.Usize.mul_spec (x := block) (y := 4#usize) (by scalar_tac))
      obtain ⟨base, baseRun, baseValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := dims.nonlocal_base) (y := offset) (by scalar_tac))
      have basePosition : base.val = dims.nonlocal_base.val + (ordinal.val * dims.worlds.val + world.val) * 4 := by scalar_tac
      obtain ⟨a, aRun, aValue⟩ := value_position dims shape.chain (recon_region shape) bounded node world nodeIn more
      obtain ⟨b, bRun, bValue⟩ := value_position dims shape.chain (recon_region shape) bounded left world operands.1 more
      obtain ⟨c, cRun, cValue⟩ := value_position dims shape.chain (recon_region shape) bounded right world operands.2 more
      have cell := nonlocal_cells checked claim listed dims shape ⟨node.val, nodeBound⟩ ordinal left right world raw scan more
      obtain ⟨s0, run0, fill0⟩ := filled.update (by dsimp [start]; omega) base basePosition
        (by rw [filled.length]; omega) (.And a b)
        (by simpa [target, nonlocalGate, valueAt, decode, aValue, bValue] using (cell ⟨0, by omega⟩).symm)
      obtain ⟨p1, p1Run, p1Value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := base) (y := 1#usize) (by scalar_tac))
      obtain ⟨s1, run1, fill1⟩ := fill0.update (by dsimp [start]; omega) p1 (by scalar_tac)
        (by rw [fill0.length]; omega) (.Imp c 0#usize)
        (by simpa [target, nonlocalGate, valueAt, decode, cValue, Nat.add_assoc] using (cell ⟨1, by omega⟩).symm)
      obtain ⟨p2, p2Run, p2Value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := base) (y := 2#usize) (by scalar_tac))
      obtain ⟨s2, run2, fill2⟩ := fill1.update (by dsimp [start]; omega) p2 (by scalar_tac)
        (by rw [fill1.length]; omega) (.And base p1)
        (by simpa [target, nonlocalGate, decode, basePosition, p1Value, Nat.add_assoc] using (cell ⟨2, by omega⟩).symm)
      obtain ⟨previous, previousRun, previousValue⟩ :
          ∃ result : Std.Usize, (if block = 0#usize then ok 0#usize else base - 1#usize) = ok result ∧
            result.val = if ordinal.val * dims.worlds.val + world.val = 0 then 0 else base.val - 1 := by
        by_cases zero : block = 0#usize
        · exact ⟨0#usize, by simp only [zero, ite_true], by simp_all⟩
        · obtain ⟨result, run, value⟩ := spec_imp_exists
            (Std.Usize.sub_spec (x := base) (y := 1#usize) (by scalar_tac))
          refine ⟨result, by simp only [zero, ite_false, run], ?_⟩
          have nonzero : block.val ≠ 0 := by scalar_tac
          simp only [←blockPosition, if_neg nonzero]
          simpa using value.1
      obtain ⟨p3, p3Run, p3Value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := base) (y := 3#usize) (by scalar_tac))
      obtain ⟨after, run3, fill3⟩ := fill2.update (by dsimp [start]; omega) p3 (by scalar_tac)
        (by rw [fill2.length]; omega) (.Or previous p2)
        (by simpa [target, nonlocalGate, decode, previousValue, basePosition, p2Value, Nat.add_assoc] using (cell ⟨3, by omega⟩).symm)
      obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := world) (y := 1#usize) (by have := dims.worlds.hBounds; scalar_tac))
      have nextPosition : next.val = world.val + 1 := by simpa using nextValue
      simp only [productRun, blockRun, offsetRun, baseRun, aRun, bRun, run0, cRun,
        p1Run, run1, p2Run, run2, previousRun, p3Run, run3, nextRun, bind_tc_ok, spec_ok]
      change (next.val ≤ dims.worlds.val ∧ Filled target storage after start
        (dims.nonlocal_base.val + (ordinal.val * dims.worlds.val + next.val) * 4)) ∧
        dims.worlds.val - next.val < dims.worlds.val - world.val
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      convert fill3 using 1
      simp only [nextPosition]
      omega
    · have outside : ¬world < dims.worlds := more
      have last : world.val = dims.worlds.val := by omega
      simp only [outside, ite_false, spec_ok]
      simpa [target, start, last, Nat.add_mul, Nat.mul_assoc] using filled
  · refine ⟨by simp, ?_⟩
    simpa [start, Nat.mul_assoc] using Filled.empty target storage start

private theorem prefix_step (nodes : Slice formula.Node) (node : Nat)
    (inside : node < nodes.val.length) :
    (nodes.val.take (node + 1)).countP Intuit.Dense.isImplication =
      (nodes.val.take node).countP Intuit.Dense.isImplication +
        if Intuit.Dense.isImplication (nodes.val.getD node .Bottom) then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem inside]
  simp only [List.countP_append, List.countP_singleton, List.getD_eq_getElem (hn := inside)]

private theorem implication_count {subject : frontier.FrontierQuery}
    {checked : Intuit.Frontier.Query.Valid subject} {listed : List (Profile subject checked)}
    {dims : dense.boundary.Dims} (shape : Shape subject checked listed dims) :
    subject.query.formula.nodes.val.countP Intuit.Dense.isImplication = dims.implications.val := by
  rw [shape.implications]
  exact (Intuit.Dense.formula_count subject.query.formula.nodes
    (Intuit.Frontier.Check.subject subject checked).nodes).symm

theorem write_nonlocal (subject : frontier.FrontierQuery)
    (checked : Intuit.Frontier.Query.Valid subject) (claim : dense.universal.DenseClaim)
    (listed : List (Profile subject checked)) (storage : Slice formula.Node)
    (dims : dense.boundary.Dims) (shape : Shape subject checked listed dims)
    (room : dims.final_base.val + 8 ≤ storage.val.length)
    (bounded : dims.final_base.val + 8 ≤ Usize.max) :
    ∃ after, dense.boundary.write_nonlocal subject storage dims = ok after ∧
      Filled (circuit subject checked claim listed) storage after dims.nonlocal_base.val dims.edge_base.val := by
  let nodes := subject.query.formula.nodes
  let target := circuit subject checked claim listed
  let inv := fun state : Slice formula.Node × Std.Usize × Std.Usize =>
    state.2.2.val ≤ nodes.val.length ∧ state.2.1.val ≤ state.2.2.val ∧
      state.2.1.val = (nodes.val.take state.2.2.val).countP Intuit.Dense.isImplication ∧
      state.2.1.val + (nodes.val.drop state.2.2.val).countP Intuit.Dense.isImplication =
        nodes.val.countP Intuit.Dense.isImplication ∧
      Filled target storage state.1 dims.nonlocal_base.val
        (dims.nonlocal_base.val + state.2.1.val * dims.worlds.val * 4)
  have total : nodes.val.countP Intuit.Dense.isImplication = dims.implications.val := implication_count shape
  have nlEnd := nonlocal_end shape
  simp only [dense.boundary.write_nonlocal, frontier.FrontierQuery.impl.query,
    query.Query.impl.formula, formula.Formula.impl.nodes, bind_tc_ok]
  unfold dense.boundary.write_nonlocal_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => nodes.val.length - state.2.2.val)
  · rintro ⟨current, ordinal, node⟩ ⟨nodeBound, ordinalBound, scan, remaining, filled⟩
    change node.val ≤ nodes.val.length at nodeBound
    change ordinal.val ≤ node.val at ordinalBound
    change ordinal.val = (nodes.val.take node.val).countP Intuit.Dense.isImplication at scan
    change ordinal.val + (nodes.val.drop node.val).countP Intuit.Dense.isImplication =
      nodes.val.countP Intuit.Dense.isImplication at remaining
    change Filled target storage current dims.nonlocal_base.val
      (dims.nonlocal_base.val + ordinal.val * dims.worlds.val * 4) at filled
    change dense.boundary.write_nonlocal_loop.body dims nodes current ordinal node ⦃ _ ⦄
    rw [dense.boundary.write_nonlocal_loop.body]
    by_cases more : node.val < nodes.val.length
    · have inside : node < dims.nodes := by change node.val < dims.nodes.val; rw [shape.nodes]; exact more
      simp only [inside, ite_true, Intuit.slice_index nodes node .Bottom more, bind_tc_ok]
      have dropStep := Intuit.Dense.count_step nodes.val Intuit.Dense.isImplication .Bottom node.val more
      have prefixStep := prefix_step nodes node.val more
      obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := node) (y := 1#usize) (by have := Slice.length_ineq nodes; scalar_tac))
      have nextPosition : next.val = node.val + 1 := by simpa using nextValue
      suffices step : ∃ after count,
          (match nodes.val.getD node.val .Bottom with
          | .Atom _ | .Bottom | .Top | .And _ _ | .Or _ _ => ok (current, ordinal)
          | .Imp left right => do
            let after ← dense.boundary.write_nonlocal_blocks node ordinal left right current dims
            let count ← ordinal + 1#usize
            ok (after, count)) = ok (after, count) ∧
          count.val = ordinal.val + (if Intuit.Dense.isImplication (nodes.val.getD node.val .Bottom) then 1 else 0) ∧
          Filled target storage after dims.nonlocal_base.val
            (dims.nonlocal_base.val + count.val * dims.worlds.val * 4) by
        obtain ⟨after, count, run, countValue, written⟩ := step
        cases entry : nodes.val.getD node.val .Bottom <;> simp only [entry] at run ⊢
        all_goals rw [run]
        all_goals simp only [bind_tc_ok, nextRun]
        all_goals change (next.val ≤ nodes.val.length ∧ count.val ≤ next.val ∧
          count.val = (nodes.val.take next.val).countP Intuit.Dense.isImplication ∧
          count.val + (nodes.val.drop next.val).countP Intuit.Dense.isImplication =
            nodes.val.countP Intuit.Dense.isImplication ∧
          Filled target storage after dims.nonlocal_base.val
            (dims.nonlocal_base.val + count.val * dims.worlds.val * 4)) ∧
          nodes.val.length - next.val < nodes.val.length - node.val
        all_goals rw [nextPosition]
        all_goals refine ⟨⟨by omega, ?_, by omega, by omega, written⟩, by omega⟩
        all_goals split at countValue <;> omega
      cases raw : nodes.val.getD node.val .Bottom with
      | Imp left right =>
        have selected : ordinal.val < dims.implications.val := by
          simp only [raw, Intuit.Dense.isImplication, ite_true] at dropStep
          omega
        obtain ⟨after, run, written⟩ := nonlocal_blocks checked claim listed current dims shape
          (by rw [filled.length]; exact room) bounded node ordinal left right more raw scan selected
        obtain ⟨count, countRun, countValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := ordinal) (y := 1#usize) (by have := Slice.length_ineq nodes; scalar_tac))
        have countPosition : count.val = ordinal.val + 1 := by simpa using countValue
        refine ⟨after, count, by simp only [run, countRun, bind_tc_ok], by simp [Intuit.Dense.isImplication, countPosition], ?_⟩
        rw [countPosition]
        exact filled.trans written (by omega) (by nlinarith)
      | _ => exact ⟨current, ordinal, rfl, by simp [Intuit.Dense.isImplication], filled⟩
    · have outside : ¬node < dims.nodes := by change ¬node.val < dims.nodes.val; rw [shape.nodes]; exact more
      have last : node.val = nodes.val.length := by omega
      simp only [outside, ite_false, spec_ok]
      have done : ordinal.val = dims.implications.val := by
        simpa only [last, List.take_length, total] using scan
      simpa only [done, nlEnd] using filled
  · exact ⟨by simp, by simp, by simp, by simp, by simpa using Filled.empty target storage dims.nonlocal_base.val⟩

private def edgeGate (dims : dense.boundary.Dims)
    (node ordinal world future : Nat) (reach : Bool) (slot : Nat) : Gate :=
  let block := (world * dims.worlds.val + future) * dims.implications.val + ordinal
  let base := dims.edge_base.val + block * 3
  if slot = 0 then (if reach then .imp (valueAt dims node future) 0 else .bot)
  else if slot = 1 then (if reach then .and (valueAt dims node world) base else .bot)
  else .or (if block = 0 then 0 else base - 1) (base + 1)

private theorem edge_cells {subject : frontier.FrontierQuery}
    (checked : Intuit.Frontier.Query.Valid subject) (claim : dense.universal.DenseClaim)
    (listed : List (Profile subject checked)) (dims : dense.boundary.Dims)
    (shape : Shape subject checked listed dims)
    (node : Fin subject.query.formula.nodes.val.length) (ordinal left right world future : Std.Usize)
    (raw : subject.query.formula.nodes.val.getD node.val .Bottom = .Imp left right)
    (scan : ordinal.val = (subject.query.formula.nodes.val.take node.val).countP Intuit.Dense.isImplication)
    (worldBound : world.val < dims.worlds.val) (futureBound : future.val < dims.worlds.val)
    (reach : Bool) (reachEq : reach = Intuit.Frame.access subject.query.model.frame world.val future.val)
    (slot : Fin 3) :
    (circuit subject checked claim listed).getD
      (dims.edge_base.val + ((world.val * dims.worlds.val + future.val) * dims.implications.val + ordinal.val) * 3 + slot.val) .bot =
      edgeGate dims node.val ordinal.val world.val future.val reach slot.val := by
  obtain ⟨i, position, _, _, numbered⟩ := raw_implication checked node left right raw
  let w : Fin subject.observation.reachability.frame.worlds.val := ⟨world.val, by rw [←shape.worlds]; exact worldBound⟩
  let f : Fin subject.observation.reachability.frame.worlds.val := ⟨future.val, by rw [←shape.worlds]; exact futureBound⟩
  let e := finProdFinEquiv (finProdFinEquiv (w, f), (Code subject checked).impEquiv i)
  have ordinalEq : ((Code subject checked).impEquiv i).val = ordinal.val := numbered.trans scan.symm
  have number : e.val = (world.val * dims.worlds.val + future.val) * dims.implications.val + ordinal.val := by
    simp only [e, finProdFinEquiv, Equiv.coe_fn_mk, ordinalEq, w, f]
    rw [shape.worlds, shape.implications]
    ring
  have base : BoundaryCircuit.edgeBase
      subject.observation.reachability.frame.worlds.val subject.query.formula.nodes.val.length
      (Code subject checked).impCount e =
      dims.edge_base.val + ((world.val * dims.worlds.val + future.val) * dims.implications.val + ordinal.val) * 3 := by
    simp only [BoundaryCircuit.edgeBase, number]
    rw [shape.edge, shape.worlds, shape.nodes, shape.implications]
  have previous : BoundaryCircuit.prevEdge subject.observation.reachability.frame.worlds.val
      subject.query.formula.nodes.val.length (Code subject checked).impCount e.val =
      if (world.val * dims.worlds.val + future.val) * dims.implications.val + ordinal.val = 0 then 0
      else dims.edge_base.val + ((world.val * dims.worlds.val + future.val) * dims.implications.val + ordinal.val) * 3 - 1 := by
    rw [BoundaryCircuit.prevEdge, number, shape.edge, shape.worlds, shape.nodes, shape.implications]
    split <;> rename_i test
    · rfl
    · omega
  have accessibility :
      (Intuit.Frame.semantic subject.observation.reachability.frame checked.observation.model.1).access w f = reach := by
    simpa only [Intuit.Frame.semantic, Intuit.Frame.access, checked.model, Intuit.Presentation.rawModel, w, f] using reachEq.symm
  have gateAt := circuit_at checked claim listed (.inr (.inr (.inr (.inl (e, slot)))))
  rw [BoundaryCircuit.pos_edge, base] at gateAt
  rw [gateAt]
  simp only [BoundaryCircuit.gate, BoundaryCircuit.edgeGate, e, Equiv.symm_apply_apply, position,
    accessibility, edgeGate, valueAt, BoundaryCircuit.valuePos, BoundaryCircuit.reconBase]
  dsimp only [e, w, f] at base previous
  simp only [base, previous, w, f, shape.chain, shape.worlds, Nat.add_zero]

private theorem edge_implication {subject : frontier.FrontierQuery}
    (checked : Intuit.Frontier.Query.Valid subject) (claim : dense.universal.DenseClaim)
    (listed : List (Profile subject checked)) (storage : Slice formula.Node)
    (dims : dense.boundary.Dims) (shape : Shape subject checked listed dims)
    (room : dims.final_base.val + 8 ≤ storage.val.length)
    (bounded : dims.final_base.val + 8 ≤ Usize.max)
    (node ordinal left right world future : Std.Usize)
    (nodeBound : node.val < subject.query.formula.nodes.val.length)
    (raw : subject.query.formula.nodes.val.getD node.val .Bottom = .Imp left right)
    (scan : ordinal.val = (subject.query.formula.nodes.val.take node.val).countP Intuit.Dense.isImplication)
    (ordinalBound : ordinal.val < dims.implications.val)
    (worldBound : world.val < dims.worlds.val) (futureBound : future.val < dims.worlds.val)
    (reach : Bool) (reachEq : reach = Intuit.Frame.access subject.query.model.frame world.val future.val) :
    ∃ after count next,
      dense.boundary.write_edge_pair_loop.body world future dims subject.query.formula.nodes reach storage ordinal node =
        ok (cont (reach, after, count, next)) ∧
      count.val = ordinal.val + 1 ∧ next.val = node.val + 1 ∧
      Filled (circuit subject checked claim listed) storage after
        (dims.edge_base.val + ((world.val * dims.worlds.val + future.val) * dims.implications.val + ordinal.val) * 3)
        (dims.edge_base.val + ((world.val * dims.worlds.val + future.val) * dims.implications.val + ordinal.val) * 3 + 3) := by
  let target := circuit subject checked claim listed
  let start := dims.edge_base.val + ((world.val * dims.worlds.val + future.val) * dims.implications.val + ordinal.val) * 3
  have edgeEnd := edge_end shape
  have memberEnd := member_end shape
  have memberBefore : dims.member_base.val ≤ dims.final_base.val := by omega
  have pairBound : world.val * dims.worlds.val + future.val + 1 ≤ dims.worlds.val * dims.worlds.val := by
    have scaled := Nat.mul_le_mul_right dims.worlds.val worldBound
    rw [Nat.succ_mul] at scaled
    omega
  have blockBound : (world.val * dims.worlds.val + future.val) * dims.implications.val + ordinal.val + 1 ≤
      dims.worlds.val * dims.worlds.val * dims.implications.val := by
    have scaled := Nat.mul_le_mul_right dims.implications.val pairBound
    rw [Nat.add_mul, Nat.one_mul] at scaled
    omega
  have pairScalar : world.val * dims.worlds.val + future.val ≤
      (world.val * dims.worlds.val + future.val) * dims.implications.val :=
    Nat.le_mul_of_pos_right _ (by omega)
  have finishBound : start + 3 ≤ dims.member_base.val := by dsimp [start]; omega
  obtain ⟨product, productRun, productValue⟩ := spec_imp_exists
    (Std.Usize.mul_spec (x := world) (y := dims.worlds) (by omega))
  obtain ⟨pair, pairRun, pairValue⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := product) (y := future) (by omega))
  have pairPosition : pair.val = world.val * dims.worlds.val + future.val := by omega
  obtain ⟨blocks, blocksRun, blocksValue⟩ := spec_imp_exists
    (Std.Usize.mul_spec (x := pair) (y := dims.implications) (by scalar_tac))
  obtain ⟨block, blockRun, blockValue⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := blocks) (y := ordinal) (by scalar_tac))
  have blockPosition : block.val = (world.val * dims.worlds.val + future.val) * dims.implications.val + ordinal.val := by
    rw [blockValue, blocksValue, pairPosition]
  have wholeBlock : dims.edge_base.val + block.val * 3 + 3 ≤ dims.member_base.val := by
    dsimp only [start] at finishBound
    omega
  obtain ⟨offset, offsetRun, offsetValue⟩ := spec_imp_exists
    (Std.Usize.mul_spec (x := block) (y := 3#usize) (by scalar_tac))
  obtain ⟨base, baseRun, baseValue⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := dims.edge_base) (y := offset) (by scalar_tac))
  have basePosition : base.val = start := by dsimp [start]; scalar_tac
  have nodeIn : node.val < dims.nodes.val := by rw [shape.nodes]; exact nodeBound
  obtain ⟨futureValue, futureRun, futurePosition⟩ := value_position dims shape.chain (recon_region shape) bounded node future nodeIn futureBound
  obtain ⟨worldValue, worldRun, worldPosition⟩ := value_position dims shape.chain (recon_region shape) bounded node world nodeIn worldBound
  obtain ⟨n0, n0Run, n0Gate⟩ : ∃ result : formula.Node,
      (if reach then do let value ← dense.boundary.Dims.value dims node future; ok (formula.Node.Imp value 0#usize)
       else ok formula.Node.Bottom) = ok result ∧
      decode result = edgeGate dims node.val ordinal.val world.val future.val reach 0 := by
    cases reach <;> simp [edgeGate, decode, futureRun, futurePosition, valueAt]
  obtain ⟨n1, n1Run, n1Gate⟩ : ∃ result : formula.Node,
      (if reach then do let value ← dense.boundary.Dims.value dims node world; ok (formula.Node.And value base)
       else ok formula.Node.Bottom) = ok result ∧
      decode result = edgeGate dims node.val ordinal.val world.val future.val reach 1 := by
    cases reach <;> simp [edgeGate, decode, worldRun, worldPosition, basePosition, start, valueAt]
  have cell := edge_cells checked claim listed dims shape ⟨node.val, nodeBound⟩ ordinal left right world future
    raw scan worldBound futureBound reach reachEq
  have initial : Filled target storage storage start start := Filled.empty ..
  obtain ⟨s0, run0, fill0⟩ := initial.update (by omega) base basePosition (by omega) n0
    (by rw [n0Gate]; exact (cell ⟨0, by omega⟩).symm)
  obtain ⟨p1, p1Run, p1Value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := base) (y := 1#usize) (by scalar_tac))
  obtain ⟨s1, run1, fill1⟩ := fill0.update (by omega) p1 (by scalar_tac) (by rw [fill0.length]; omega) n1
    (by rw [n1Gate]; exact (cell ⟨1, by omega⟩).symm)
  obtain ⟨previous, previousRun, previousValue⟩ :
      ∃ result : Std.Usize, (if block = 0#usize then ok 0#usize else base - 1#usize) = ok result ∧
        result.val = if (world.val * dims.worlds.val + future.val) * dims.implications.val + ordinal.val = 0
          then 0 else base.val - 1 := by
    by_cases zero : block = 0#usize
    · exact ⟨0#usize, by simp only [zero, ite_true], by simp_all⟩
    · obtain ⟨result, run, value⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := base) (y := 1#usize) (by scalar_tac))
      refine ⟨result, by simp only [zero, ite_false, run], ?_⟩
      have nonzero : block.val ≠ 0 := by scalar_tac
      simp only [←blockPosition, if_neg nonzero]
      simpa using value.1
  obtain ⟨p2, p2Run, p2Value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := base) (y := 2#usize) (by scalar_tac))
  obtain ⟨after, run2, fill2⟩ := fill1.update (by omega) p2 (by scalar_tac) (by rw [fill1.length]; omega)
    (.Or previous p1)
    (by simpa [target, edgeGate, decode, previousValue, basePosition, start, p1Value, Nat.add_assoc] using (cell ⟨2, by omega⟩).symm)
  obtain ⟨count, countRun, countValue⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := ordinal) (y := 1#usize) (by have := dims.implications.hBounds; scalar_tac))
  obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := node) (y := 1#usize) (by have := dims.nodes.hBounds; scalar_tac))
  refine ⟨after, count, next, ?_, by simpa using countValue, by simpa using nextValue, ?_⟩
  · have inside : node < dims.nodes := nodeIn
    simp only [dense.boundary.write_edge_pair_loop.body, inside, ite_true,
      Intuit.slice_index subject.query.formula.nodes node .Bottom nodeBound, raw, bind_tc_ok,
      productRun, pairRun, blocksRun, blockRun, offsetRun, baseRun, n0Run, run0,
      n1Run, p1Run, run1, previousRun, p2Run, run2, countRun, nextRun]
    rfl
  · simpa [target, start, Nat.add_assoc] using fill2

private theorem edge_pair {subject : frontier.FrontierQuery}
    (checked : Intuit.Frontier.Query.Valid subject) (claim : dense.universal.DenseClaim)
    (listed : List (Profile subject checked)) (storage : Slice formula.Node)
    (dims : dense.boundary.Dims) (shape : Shape subject checked listed dims)
    (room : dims.final_base.val + 8 ≤ storage.val.length)
    (bounded : dims.final_base.val + 8 ≤ Usize.max)
    (world future : Std.Usize) (worldBound : world.val < dims.worlds.val)
    (futureBound : future.val < dims.worlds.val) (reach : Bool)
    (reachEq : reach = Intuit.Frame.access subject.query.model.frame world.val future.val) :
    ∃ after, dense.boundary.write_edge_pair subject world future reach storage dims = ok after ∧
      Filled (circuit subject checked claim listed) storage after
        (dims.edge_base.val + (world.val * dims.worlds.val + future.val) * dims.implications.val * 3)
        (dims.edge_base.val + (world.val * dims.worlds.val + future.val + 1) * dims.implications.val * 3) := by
  let nodes := subject.query.formula.nodes
  let target := circuit subject checked claim listed
  let start := dims.edge_base.val + (world.val * dims.worlds.val + future.val) * dims.implications.val * 3
  let inv := fun state : Bool × Slice formula.Node × Std.Usize × Std.Usize =>
    state.1 = reach ∧ state.2.2.2.val ≤ nodes.val.length ∧ state.2.2.1.val ≤ state.2.2.2.val ∧
      state.2.2.1.val = (nodes.val.take state.2.2.2.val).countP Intuit.Dense.isImplication ∧
      state.2.2.1.val + (nodes.val.drop state.2.2.2.val).countP Intuit.Dense.isImplication =
        nodes.val.countP Intuit.Dense.isImplication ∧
      Filled target storage state.2.1 start
        (dims.edge_base.val + ((world.val * dims.worlds.val + future.val) * dims.implications.val + state.2.2.1.val) * 3)
  have total : nodes.val.countP Intuit.Dense.isImplication = dims.implications.val := implication_count shape
  simp only [dense.boundary.write_edge_pair, frontier.FrontierQuery.impl.query,
    query.Query.impl.formula, formula.Formula.impl.nodes, bind_tc_ok]
  unfold dense.boundary.write_edge_pair_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => nodes.val.length - state.2.2.2.val)
  · rintro ⟨currentReach, current, ordinal, node⟩ ⟨reachState, nodeBound, ordinalBound, scan, remaining, filled⟩
    change currentReach = reach at reachState
    subst currentReach
    change node.val ≤ nodes.val.length at nodeBound
    change ordinal.val ≤ node.val at ordinalBound
    change ordinal.val = (nodes.val.take node.val).countP Intuit.Dense.isImplication at scan
    change ordinal.val + (nodes.val.drop node.val).countP Intuit.Dense.isImplication =
      nodes.val.countP Intuit.Dense.isImplication at remaining
    change Filled target storage current start
      (dims.edge_base.val + ((world.val * dims.worlds.val + future.val) * dims.implications.val + ordinal.val) * 3) at filled
    change dense.boundary.write_edge_pair_loop.body world future dims nodes reach current ordinal node ⦃ _ ⦄
    by_cases more : node.val < nodes.val.length
    · have inside : node < dims.nodes := by change node.val < dims.nodes.val; rw [shape.nodes]; exact more
      have dropStep := Intuit.Dense.count_step nodes.val Intuit.Dense.isImplication .Bottom node.val more
      have prefixStep := prefix_step nodes node.val more
      cases raw : nodes.val.getD node.val .Bottom with
      | Imp left right =>
        have selected : ordinal.val < dims.implications.val := by
          simp only [raw, Intuit.Dense.isImplication, ite_true] at dropStep
          omega
        obtain ⟨after, count, next, run, countPosition, nextPosition, written⟩ :=
          edge_implication checked claim listed current dims shape (by rw [filled.length]; exact room)
            bounded node ordinal left right world future more raw scan selected worldBound futureBound reach reachEq
        rw [run]
        simp only [spec_ok]
        change (reach = reach ∧ next.val ≤ nodes.val.length ∧ count.val ≤ next.val ∧
          count.val = (nodes.val.take next.val).countP Intuit.Dense.isImplication ∧
          count.val + (nodes.val.drop next.val).countP Intuit.Dense.isImplication =
            nodes.val.countP Intuit.Dense.isImplication ∧
          Filled target storage after start
            (dims.edge_base.val + ((world.val * dims.worlds.val + future.val) * dims.implications.val + count.val) * 3)) ∧
          nodes.val.length - next.val < nodes.val.length - node.val
        simp only [raw, Intuit.Dense.isImplication, ite_true] at dropStep prefixStep
        refine ⟨⟨rfl, by omega, by omega, by rw [nextPosition, prefixStep, ←scan, countPosition], by rw [nextPosition]; omega, ?_⟩, by omega⟩
        have combined := filled.trans written (by dsimp [start]; omega) (by omega)
        convert combined using 1
        rw [countPosition]
        omega
      | _ =>
        obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := node) (y := 1#usize) (by have := Slice.length_ineq nodes; scalar_tac))
        have nextPosition : next.val = node.val + 1 := by simpa using nextValue
        simp only [dense.boundary.write_edge_pair_loop.body, inside, ite_true,
          Intuit.slice_index nodes node .Bottom more, raw, bind_tc_ok, nextRun]
        change (reach = reach ∧ next.val ≤ nodes.val.length ∧ ordinal.val ≤ next.val ∧
          ordinal.val = (nodes.val.take next.val).countP Intuit.Dense.isImplication ∧
          ordinal.val + (nodes.val.drop next.val).countP Intuit.Dense.isImplication =
            nodes.val.countP Intuit.Dense.isImplication ∧
          Filled target storage current start
            (dims.edge_base.val + ((world.val * dims.worlds.val + future.val) * dims.implications.val + ordinal.val) * 3)) ∧
          nodes.val.length - next.val < nodes.val.length - node.val
        simp only [raw, Intuit.Dense.isImplication, Bool.false_eq_true, ite_false, Nat.add_zero, Nat.zero_add] at dropStep prefixStep
        exact ⟨⟨rfl, by omega, by omega, by rw [nextPosition, prefixStep]; exact scan, by rw [nextPosition]; omega, filled⟩, by omega⟩
    · have outside : ¬node < dims.nodes := by change ¬node.val < dims.nodes.val; rw [shape.nodes]; exact more
      have last : node.val = nodes.val.length := by omega
      simp only [dense.boundary.write_edge_pair_loop.body, outside, ite_false, spec_ok]
      have done : ordinal.val = dims.implications.val := by
        simpa only [last, List.take_length, total] using scan
      simpa [target, start, done, Nat.add_mul, Nat.mul_assoc] using filled
  · exact ⟨rfl, by simp, by simp, by simp, by simp, by simpa [start] using Filled.empty target storage start⟩

private theorem edge_row {subject : frontier.FrontierQuery}
    (checked : Intuit.Frontier.Query.Valid subject) (claim : dense.universal.DenseClaim)
    (listed : List (Profile subject checked)) (storage : Slice formula.Node)
    (dims : dense.boundary.Dims) (shape : Shape subject checked listed dims)
    (room : dims.final_base.val + 8 ≤ storage.val.length)
    (bounded : dims.final_base.val + 8 ≤ Usize.max)
    (world : Std.Usize) (worldBound : world.val < dims.worlds.val) :
    ∃ after, dense.boundary.write_edge_row subject world storage dims = ok after ∧
      Filled (circuit subject checked claim listed) storage after
        (dims.edge_base.val + world.val * dims.worlds.val * dims.implications.val * 3)
        (dims.edge_base.val + (world.val + 1) * dims.worlds.val * dims.implications.val * 3) := by
  let target := circuit subject checked claim listed
  let start := dims.edge_base.val + world.val * dims.worlds.val * dims.implications.val * 3
  let inv := fun state : Slice formula.Node × Std.Usize =>
    state.2.val ≤ dims.worlds.val ∧ Filled target storage state.1 start
      (dims.edge_base.val + (world.val * dims.worlds.val + state.2.val) * dims.implications.val * 3)
  have modelWorlds : subject.query.model.frame.worlds.val = dims.worlds.val := by
    rw [checked.model]; exact shape.worlds.symm
  have modelValid : Intuit.Model.Valid subject.query.model := by
    rw [checked.model]; exact checked.observation.model
  simp only [dense.boundary.write_edge_row, frontier.FrontierQuery.impl.query,
    query.Query.impl.model, model.Model.impl.frame, bind_tc_ok]
  unfold dense.boundary.write_edge_row_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => dims.worlds.val - state.2.val)
  · rintro ⟨current, future⟩ ⟨futureBound, filled⟩
    change future.val ≤ dims.worlds.val at futureBound
    change Filled target storage current start
      (dims.edge_base.val + (world.val * dims.worlds.val + future.val) * dims.implications.val * 3) at filled
    simp only [dense.boundary.write_edge_row_loop.body]
    by_cases more : future.val < dims.worlds.val
    · have inside : future < dims.worlds := more
      simp only [inside, ite_true]
      have relatesRun := Intuit.relates subject.query.model.frame world future modelValid.1.1
        (by rw [modelWorlds]; exact worldBound) (by rw [modelWorlds]; exact more)
      rw [relatesRun]
      simp only [bind_tc_ok]
      obtain ⟨after, run, written⟩ := edge_pair checked claim listed current dims shape
        (by rw [filled.length]; exact room) bounded world future worldBound more
        (Intuit.Frame.access subject.query.model.frame world.val future.val) rfl
      rw [run]
      simp only [bind_tc_ok]
      obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := future) (y := 1#usize) (by have := dims.worlds.hBounds; scalar_tac))
      have nextPosition : next.val = future.val + 1 := by simpa using nextValue
      simp only [nextRun, bind_tc_ok, spec_ok]
      change (next.val ≤ dims.worlds.val ∧ Filled target storage after start
        (dims.edge_base.val + (world.val * dims.worlds.val + next.val) * dims.implications.val * 3)) ∧
        dims.worlds.val - next.val < dims.worlds.val - future.val
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      have combined := filled.trans written (by dsimp [start]; nlinarith) (by nlinarith)
      simpa only [nextPosition, Nat.add_assoc] using combined
    · have outside : ¬future < dims.worlds := more
      have last : future.val = dims.worlds.val := by omega
      simp only [outside, ite_false, spec_ok]
      simpa [target, start, last, Nat.add_mul, Nat.mul_assoc] using filled
  · exact ⟨by simp, by simpa [start] using Filled.empty target storage start⟩

theorem write_edges (subject : frontier.FrontierQuery)
    (checked : Intuit.Frontier.Query.Valid subject) (claim : dense.universal.DenseClaim)
    (listed : List (Profile subject checked)) (storage : Slice formula.Node)
    (dims : dense.boundary.Dims) (shape : Shape subject checked listed dims)
    (room : dims.final_base.val + 8 ≤ storage.val.length)
    (bounded : dims.final_base.val + 8 ≤ Usize.max) :
    ∃ after, dense.boundary.write_edges subject storage dims = ok after ∧
      Filled (circuit subject checked claim listed) storage after dims.edge_base.val dims.member_base.val := by
  let target := circuit subject checked claim listed
  let inv := fun state : Slice formula.Node × Std.Usize =>
    state.2.val ≤ dims.worlds.val ∧ Filled target storage state.1 dims.edge_base.val
      (dims.edge_base.val + state.2.val * dims.worlds.val * dims.implications.val * 3)
  have edgeEnd := edge_end shape
  unfold dense.boundary.write_edges dense.boundary.write_edges_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => dims.worlds.val - state.2.val)
  · rintro ⟨current, world⟩ ⟨worldBound, filled⟩
    change world.val ≤ dims.worlds.val at worldBound
    change Filled target storage current dims.edge_base.val
      (dims.edge_base.val + world.val * dims.worlds.val * dims.implications.val * 3) at filled
    simp only [dense.boundary.write_edges_loop.body]
    by_cases more : world.val < dims.worlds.val
    · have inside : world < dims.worlds := more
      simp only [inside, ite_true]
      obtain ⟨after, run, written⟩ := edge_row checked claim listed current dims shape
        (by rw [filled.length]; exact room) bounded world more
      rw [run]
      simp only [bind_tc_ok]
      obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := world) (y := 1#usize) (by have := dims.worlds.hBounds; scalar_tac))
      have nextPosition : next.val = world.val + 1 := by simpa using nextValue
      simp only [nextRun, bind_tc_ok, spec_ok]
      change (next.val ≤ dims.worlds.val ∧ Filled target storage after dims.edge_base.val
        (dims.edge_base.val + next.val * dims.worlds.val * dims.implications.val * 3)) ∧
        dims.worlds.val - next.val < dims.worlds.val - world.val
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      have combined := filled.trans written (by omega) (by nlinarith)
      simpa only [nextPosition] using combined
    · have outside : ¬world < dims.worlds := more
      have last : world.val = dims.worlds.val := by omega
      simp only [outside, ite_false, spec_ok]
      simpa only [last, edgeEnd] using filled
  · exact ⟨by simp, by simpa using Filled.empty target storage dims.edge_base.val⟩

end Minerva.Verification.Intuit.BoundaryFormula.Defects

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Defects.write_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Defects.write_final

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Defects.write_nonlocal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Defects.write_nonlocal

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Defects.write_edges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Defects.write_edges
