import Minerva.Verification.Intuit.BoundaryFormula.Buffer
import Minerva.Verification.Intuit.BoundaryFormula.Geometry
import Minerva.Verification.Intuit.BoundaryFormula.Counts
import Intuit.Dense.ProfileBits

/-! Supplied table positions write membership gates in their retained slot order. -/

namespace Minerva.Verification.Intuit.BoundaryFormula.Members

open Aeneas Aeneas.Std Result ControlFlow WP intuit
open MinervaOrder.Intuitionistic.Finite

theorem observed_atoms (subject : frontier.FrontierQuery) (world atoms : Std.Usize)
    (vocabulary : atoms = subject.query.model.atoms)
    (storage : subject.query.model.values.val.length =
      subject.query.model.frame.worlds.val * subject.query.model.atoms.val)
    (inside : world.val < subject.query.model.frame.worlds.val)
    (width : atoms.val < Usize.numBits) :
    ∃ observed, dense.boundary.observed_atoms subject world atoms = ok observed ∧
      observed.val < 2 ^ atoms.val ∧
      ∀ atom, atom < atoms.val →
        observed.val.testBit atom = Intuit.Model.value subject.query.model world.val atom := by
  let M := subject.query.model
  let inv := fun state : Std.Usize × Std.Usize =>
    state.2.val ≤ atoms.val ∧ state.1.val < 2 ^ state.2.val ∧
      ∀ atom, atom < state.2.val → state.1.val.testBit atom = Intuit.Model.value M world.val atom
  simp only [dense.boundary.observed_atoms, frontier.FrontierQuery.impl.query,
    query.Query.impl.model, bind_tc_ok, dense.boundary.observed_atoms_loop]
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => atoms.val - state.2.val)
  · rintro ⟨word, atom⟩ ⟨bounded, wordBound, earlier⟩
    dsimp at bounded wordBound earlier ⊢
    rw [dense.boundary.observed_atoms_loop.body]
    by_cases more : atom.val < atoms.val
    · have rawMore : atom < atoms := more
      simp only [rawMore, ite_true]
      have atomBound : atom.val < M.atoms.val := by rw [←vocabulary]; exact more
      rw [Intuit.atom_value M world atom storage inside atomBound]
      simp only [bind_tc_ok]
      obtain ⟨encoded, encodeRun, encodeValue⟩ := Intuit.Dense.Profile.set_bit
        word atom (Intuit.Model.value M world.val atom.val) (more.trans width)
      change (do
        let encoded ← dense.profile.set_bit word atom (Intuit.Model.value M world.val atom.val)
        let next ← atom + 1#usize
        ok (cont (encoded, next))) ⦃ _ ⦄
      obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := atom) (y := 1#usize) (by have := atoms.hBounds; scalar_tac))
      have nextPosition : next.val = atom.val + 1 := by simpa using nextValue
      simp only [encodeRun, nextRun, bind_tc_ok, spec_ok]
      change (next.val ≤ atoms.val ∧ encoded.val < 2 ^ next.val ∧
        (∀ queried, queried < next.val → encoded.val.testBit queried = Intuit.Model.value M world.val queried)) ∧
          atoms.val - next.val < atoms.val - atom.val
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [nextPosition, encodeValue]
        exact Intuit.Dense.Profile.writeBit_bound _ _ _ wordBound
      · intro queried processed
        rw [encodeValue]
        by_cases before : queried < atom.val
        · rw [Intuit.Dense.Profile.writeBit_before _ _ _ _ before]
          exact earlier queried before
        · have same : queried = atom.val := by omega
          subst queried
          exact Intuit.Dense.Profile.writeBit_at _ _ _ wordBound
    · have rawMore : ¬atom < atoms := more
      have last : atom.val = atoms.val := by omega
      simp only [rawMore, ite_false, spec_ok]
      exact ⟨last ▸ wordBound, last ▸ earlier⟩
  · simp [inv]

private theorem mask (atoms : Std.Usize) (width : atoms.val < Usize.numBits) :
    ∃ result,
      (do
        let bits ← lift (UScalar.cast .Usize core.num.Usize.BITS)
        if atoms < bits then do
          let power ← 1#usize <<< atoms
          power - 1#usize
        else ok core.num.Usize.MAX) = ok result ∧
      result.val = 2 ^ atoms.val - 1 := by
  obtain ⟨shifted, shiftRun, shiftValue⟩ := spec_imp_exists
    (Std.Usize.ShiftLeft_spec (1#usize) atoms (by simpa [Usize.numBits] using width))
  have powerBound : 2 ^ atoms.val < 2 ^ Usize.numBits := Nat.pow_lt_pow_right (by decide) width
  have powerValue : shifted.val = 2 ^ atoms.val := by
    have one : (1#usize).val = 1 := by scalar_tac
    simpa only [Nat.shiftLeft_eq, one, Nat.one_mul, Usize.size,
      Nat.mod_eq_of_lt powerBound] using shiftValue.1
  obtain ⟨result, subtractRun, subtractValue⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := shifted) (y := 1#usize) (by
      rw [powerValue]
      have := Nat.two_pow_pos atoms.val
      scalar_tac))
  refine ⟨result, ?_, ?_⟩
  · have bitsValue : (UScalar.cast .Usize core.num.Usize.BITS).val = Usize.numBits := by
      have castValue := UScalar.cast_inBounds_spec .Usize core.num.Usize.BITS (by
        cases System.Platform.numBits_eq <;> simp_all [core.num.Usize.BITS, UScalar.max, UScalarTy.numBits])
      simp only [lift, spec_ok] at castValue
      rw [castValue]
      simp [core.num.Usize.BITS, Usize.numBits]
    have rawWidth : atoms < UScalar.cast .Usize core.num.Usize.BITS := by
      change atoms.val < (UScalar.cast .Usize core.num.Usize.BITS).val
      rw [bitsValue]
      exact width
    simp only [lift, bind_tc_ok, rawWidth, ite_true, shiftRun, subtractRun]
  · have one : (1#usize).val = 1 := by scalar_tac
    simpa only [powerValue, one] using subtractValue.1

private theorem low_equal_iff (word observed atoms : Nat) (bounded : observed < 2 ^ atoms) :
    word % 2 ^ atoms = observed ↔
      ∀ atom, atom < atoms → word.testBit atom = observed.testBit atom := by
  constructor
  · intro equal atom inside
    have bits := congrArg (fun value : Nat => value.testBit atom) equal
    simpa only [Nat.testBit_mod_two_pow, decide_eq_true inside, Bool.true_and] using bits
  · intro same
    apply Nat.eq_of_testBit_eq
    intro atom
    by_cases inside : atom < atoms
    · simpa only [Nat.testBit_mod_two_pow, decide_eq_true inside, Bool.true_and] using same atom inside
    · have absent : observed.testBit atom = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le bounded (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : atoms ≤ atom)))
      simp only [Nat.testBit_mod_two_pow, decide_eq_false inside, Bool.false_and, absent]

private def baseAt (dims : dense.boundary.Dims) (world record : Nat) : Nat :=
  dims.member_base.val + (world * dims.records.val + record) * dims.member_slot.val

private def valueAt (dims : dense.boundary.Dims) (node world : Nat) : Nat :=
  2 + (node * dims.worlds.val + world) * dims.chain.val + dims.worlds.val * 4

private def ordinalAt (subject : frontier.FrontierQuery) (node : Nat) : Nat :=
  (subject.query.formula.nodes.val.take node).countP Intuit.Dense.isImplication

private theorem base_position {subject : frontier.FrontierQuery}
    {checked : Intuit.Frontier.Query.Valid subject} {listed : List (Profile subject checked)}
    {dims : dense.boundary.Dims} (shape : Shape subject checked listed dims)
    (world : Fin subject.observation.reachability.frame.worlds.val) (record : Fin listed.length) :
    baseAt dims world.val record.val = BoundaryCircuit.memberBase
      subject.observation.reachability.frame.worlds.val subject.query.formula.nodes.val.length
      (Code subject checked).impCount listed.length (finProdFinEquiv (world, record)) := by
  simp only [baseAt, shape.member, shape.worlds, shape.nodes, shape.implications,
    shape.records, shape.memberSlot, BoundaryCircuit.memberBase, finProdFinEquiv, Equiv.coe_fn_mk]
  ring

private theorem value_position_eq {subject : frontier.FrontierQuery}
    {checked : Intuit.Frontier.Query.Valid subject} {listed : List (Profile subject checked)}
    {dims : dense.boundary.Dims} (shape : Shape subject checked listed dims)
    (node : Fin subject.query.formula.nodes.val.length)
    (world : Fin subject.observation.reachability.frame.worlds.val) :
    valueAt dims node.val world.val = BoundaryCircuit.valuePos
      subject.observation.reachability.frame.worlds.val node world := by
  simp only [valueAt, shape.worlds, shape.chain, BoundaryCircuit.valuePos, BoundaryCircuit.reconBase]

theorem seed_cell {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile subject checked))
    (dims : dense.boundary.Dims) (shape : Shape subject checked listed dims)
    (world : Fin subject.observation.reachability.frame.worlds.val) (record : Fin listed.length)
    (word observed : Std.Usize)
    (selected : word.val = (StorageNumbering.signatureIndex (Code subject checked) (listed.get record)).val)
    (observedBound : observed.val < 2 ^ dims.atoms.val)
    (observedBits : ∀ atom, atom < dims.atoms.val →
      observed.val.testBit atom = Intuit.Model.value subject.query.model world.val atom) :
    (circuit subject checked claim listed).getD (baseAt dims world.val record.val) .bot =
      if word.val % 2 ^ dims.atoms.val = observed.val then .top else .bot := by
  have atGate := circuit_at checked claim listed
    (.inr (.inr (.inr (.inr (.inl (finProdFinEquiv (world, record), .inl (.inl 0)))))))
  rw [BoundaryCircuit.pos_member, BoundaryCircuit.memberPos, Nat.add_zero,
    ←base_position shape world record] at atGate
  rw [atGate]
  simp only [BoundaryCircuit.gate, BoundaryCircuit.memberGate, Equiv.symm_apply_apply]
  have atoms : dims.atoms.val = subject.observation.atoms.val := by
    rw [shape.atoms, (Intuit.Frontier.Check.subject subject checked).vocabulary]
  have atomBit (atom : Fin subject.observation.atoms.val) :
      word.val.testBit atom.val = (listed.get record).1 atom := by
    rw [selected]
    exact (StorageNumbering.signature_atom (Code subject checked)
      (StorageNumbering.signatureIndex (Code subject checked) (listed.get record)) atom).symm.trans
        (congrFun (congrArg Prod.fst (Equiv.symm_apply_apply
          (StorageNumbering.signatureIndex (Code subject checked)) (listed.get record))) atom)
  have same : (word.val % 2 ^ dims.atoms.val = observed.val) ↔
      (fun atom => (Intuit.Model.semantic (Intuit.Presentation.rawModel subject.observation)
        checked.observation.model).value atom world) = (listed.get record).1 := by
    rw [low_equal_iff _ _ _ observedBound]
    constructor
    · intro bits
      funext atom
      have exactBit := bits atom.val (by rw [atoms]; exact atom.isLt)
      rw [atomBit atom, observedBits atom.val (by rw [atoms]; exact atom.isLt)] at exactBit
      simpa only [Intuit.Model.semantic, ←checked.model] using exactBit.symm
    · intro equal atom inside
      let coordinate : Fin subject.observation.atoms.val := ⟨atom, by rw [←atoms]; exact inside⟩
      rw [atomBit coordinate, observedBits atom inside]
      simpa only [Intuit.Model.semantic, ←checked.model] using (congrFun equal coordinate).symm
  by_cases equal : word.val % 2 ^ dims.atoms.val = observed.val
  · simp only [equal, same.mp equal, ite_true]
  · have different : ¬(fun atom => (Intuit.Model.semantic (Intuit.Presentation.rawModel subject.observation)
        checked.observation.model).value atom world) = (listed.get record).1 :=
        fun h => equal (same.mpr h)
    simp only [equal, different, ite_false]

theorem literal_cell {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile subject checked))
    (dims : dense.boundary.Dims) (shape : Shape subject checked listed dims)
    (world : Fin subject.observation.reachability.frame.worlds.val) (record : Fin listed.length)
    (word : Std.Usize)
    (selected : word.val = (StorageNumbering.signatureIndex (Code subject checked) (listed.get record)).val)
    (node : Fin subject.query.formula.nodes.val.length) (left right : Std.Usize)
    (raw : subject.query.formula.nodes.val.getD node.val .Bottom = .Imp left right) :
    (circuit subject checked claim listed).getD
      (baseAt dims world.val record.val + 1 + ordinalAt subject node.val * 2) .bot =
        if word.val.testBit (dims.atoms.val + ordinalAt subject node.val) then
          .and (valueAt dims node.val world.val) (valueAt dims node.val world.val)
        else .imp (valueAt dims node.val world.val) 0 := by
  obtain ⟨reason, position, _, _, ordinal⟩ := raw_implication checked node left right raw
  have atGate := circuit_at checked claim listed
    (.inr (.inr (.inr (.inr (.inl (finProdFinEquiv (world, record),
      .inl (.inr ((Code subject checked).impEquiv reason, 0))))))))
  rw [BoundaryCircuit.pos_member, BoundaryCircuit.memberPos, ←base_position shape world record] at atGate
  have atPosition : baseAt dims world.val record.val +
      (1 + (((Code subject checked).impEquiv reason).val * 2 + (0 : Fin 2).val)) =
      baseAt dims world.val record.val + 1 + ordinalAt subject node.val * 2 := by
    rw [ordinal]
    simp only [ordinalAt, Fin.val_zero]
    omega
  rw [atPosition] at atGate
  rw [atGate]
  simp only [BoundaryCircuit.gate, BoundaryCircuit.memberGate, Equiv.symm_apply_apply,
    Fin.val_zero, ite_true, position]
  rw [←value_position_eq shape node world]
  have bit := Intuit.Dense.Ordinal.signature_implication_scan subject checked
    (StorageNumbering.signatureIndex (Code subject checked) (listed.get record)) reason
  rw [Equiv.symm_apply_apply, position] at bit
  rw [shape.atoms, ordinalAt, selected, ←bit]

theorem chain_cell {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile subject checked))
    (dims : dense.boundary.Dims) (shape : Shape subject checked listed dims)
    (world : Fin subject.observation.reachability.frame.worlds.val) (record : Fin listed.length)
    (ordinal : Fin (Code subject checked).impCount) :
    (circuit subject checked claim listed).getD
      (baseAt dims world.val record.val + 2 + ordinal.val * 2) .bot =
        .and (baseAt dims world.val record.val + ordinal.val * 2)
          (baseAt dims world.val record.val + 1 + ordinal.val * 2) := by
  have atGate := circuit_at checked claim listed
    (.inr (.inr (.inr (.inr (.inl (finProdFinEquiv (world, record), .inl (.inr (ordinal, 1))))))))
  rw [BoundaryCircuit.pos_member, BoundaryCircuit.memberPos, ←base_position shape world record] at atGate
  have atPosition : baseAt dims world.val record.val + (1 + (ordinal.val * 2 + (1 : Fin 2).val)) =
      baseAt dims world.val record.val + 2 + ordinal.val * 2 := by simp; omega
  rw [atPosition] at atGate
  rw [atGate]
  simp only [BoundaryCircuit.gate, BoundaryCircuit.memberGate, Fin.val_one,
    show (1 : Nat) ≠ 0 from by decide, ite_false, BoundaryCircuit.memberPos,
    Nat.add_zero, ←base_position shape world record]
  congr 1
  omega

theorem final_cell {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile subject checked))
    (dims : dense.boundary.Dims) (shape : Shape subject checked listed dims)
    (world : Fin subject.observation.reachability.frame.worlds.val) (record : Fin listed.length) :
    (circuit subject checked claim listed).getD
      (baseAt dims world.val record.val + dims.implications.val * 2 + 1) .bot =
        .or (if world.val * dims.records.val + record.val = 0 then 0 else
          baseAt dims world.val record.val - dims.member_slot.val + dims.implications.val * 2 + 1)
          (baseAt dims world.val record.val + dims.implications.val * 2) := by
  have atGate := circuit_at checked claim listed
    (.inr (.inr (.inr (.inr (.inl (finProdFinEquiv (world, record), .inr 0))))))
  rw [BoundaryCircuit.pos_member, BoundaryCircuit.memberPos, ←base_position shape world record] at atGate
  have atPosition : baseAt dims world.val record.val + (1 + (Code subject checked).impCount * 2) =
      baseAt dims world.val record.val + dims.implications.val * 2 + 1 := by rw [shape.implications]; omega
  rw [atPosition] at atGate
  rw [atGate]
  simp only [BoundaryCircuit.gate, BoundaryCircuit.memberGate]
  rw [←base_position shape world record]
  simp only [BoundaryCircuit.prevMember, finProdFinEquiv, Equiv.coe_fn_mk]
  rw [shape.implications, shape.records]
  have block : record.val + listed.length * world.val = world.val * listed.length + record.val := by ring
  rw [block]
  congr 1
  split
  · rfl
  · rename_i positive
    have nonzero : 1 ≤ world.val * listed.length + record.val := by omega
    have memberStep := Nat.mul_sub_right_distrib (world.val * listed.length + record.val)
      1 (BoundaryCircuit.memberSlotSize (Code subject checked).impCount)
    have afterSeed : BoundaryCircuit.memberSlotSize (Code subject checked).impCount ≤
        (world.val * listed.length + record.val) * BoundaryCircuit.memberSlotSize (Code subject checked).impCount :=
      Nat.le_mul_of_pos_left _ nonzero
    simp only [baseAt, shape.member, shape.worlds, shape.nodes, shape.implications,
      shape.records, shape.memberSlot]
    rw [memberStep]
    simp only [Nat.one_mul]
    omega

private theorem member_region {subject : frontier.FrontierQuery}
    {checked : Intuit.Frontier.Query.Valid subject} {listed : List (Profile subject checked)}
    {dims : dense.boundary.Dims} (shape : Shape subject checked listed dims) :
    dims.member_base.val + dims.worlds.val * dims.records.val * dims.member_slot.val = dims.final_base.val := by
  rw [shape.member, shape.final, shape.memberSlot]

private theorem block_bound {subject : frontier.FrontierQuery}
    {checked : Intuit.Frontier.Query.Valid subject} {listed : List (Profile subject checked)}
    {dims : dense.boundary.Dims} (shape : Shape subject checked listed dims)
    (world record : Nat) (worldBound : world < dims.worlds.val) (recordBound : record < dims.records.val) :
    baseAt dims world record + dims.member_slot.val ≤ dims.final_base.val := by
  have block : world * dims.records.val + record + 1 ≤ dims.worlds.val * dims.records.val := by
    have mul := Nat.mul_le_mul_right dims.records.val worldBound
    rw [Nat.succ_mul] at mul
    omega
  have scaled := Nat.mul_le_mul_right dims.member_slot.val block
  rw [Nat.add_mul, Nat.one_mul] at scaled
  have region := member_region shape
  unfold baseAt
  omega

private theorem ordinal_step (subject : frontier.FrontierQuery) (node : Nat)
    (inside : node < subject.query.formula.nodes.val.length) :
    ordinalAt subject (node + 1) = ordinalAt subject node +
      if Intuit.Dense.isImplication (subject.query.formula.nodes.val.getD node .Bottom) then 1 else 0 := by
  unfold ordinalAt
  rw [List.take_succ_eq_append_getElem inside, List.countP_append, List.countP_singleton,
    List.getD_eq_getElem (hn := inside)]

private theorem literal_gate (word coordinate value : Std.Usize)
    (width : coordinate.val < Usize.numBits) :
    ∃ node,
      (do
        let shifted ← word >>> coordinate
        let low ← lift (shifted &&& 1#usize)
        if low != 0#usize then ok (formula.Node.And value value)
        else ok (formula.Node.Imp value 0#usize)) = ok node ∧
      decode node = if word.val.testBit coordinate.val then .and value.val value.val else .imp value.val 0 := by
  obtain ⟨shifted, shiftRun, shiftValue⟩ := spec_imp_exists
    (Std.Usize.ShiftRight_spec word coordinate (by simpa [Usize.numBits] using width))
  have bitValue : (shifted &&& 1#usize != 0#usize) = word.val.testBit coordinate.val := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, Nat.testBit]
    simp [UScalar.val_and, shiftValue.1, Nat.and_comm]
  simp only [shiftRun, bind_tc_ok, lift, bitValue]
  cases bit : word.val.testBit coordinate.val
  · exact ⟨.Imp value 0#usize, rfl, by simp [decode]⟩
  · exact ⟨.And value value, rfl, rfl⟩

private theorem literals {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile subject checked))
    (dims : dense.boundary.Dims) (shape : Shape subject checked listed dims)
    (world record word base : Std.Usize) (storage : Slice formula.Node)
    (worldBound : world.val < dims.worlds.val) (recordBound : record.val < dims.records.val)
    (baseValue : base.val = baseAt dims world.val record.val)
    (selected : word.val = (StorageNumbering.signatureIndex (Code subject checked)
      (listed.get ⟨record.val, by rw [←shape.records]; exact recordBound⟩)).val)
    (width : Intuit.Dense.signatureBits subject < Usize.numBits)
    (room : dims.final_base.val + 8 ≤ storage.val.length)
    (bounded : dims.final_base.val + 8 ≤ Usize.max) :
    ∃ after,
      dense.boundary.write_member_block_loop world word storage dims.worlds dims.atoms dims.nodes
        dims.implications dims.slots dims.records dims.chain dims.nonlocal_base dims.edge_base
        dims.member_base dims.member_slot dims.final_base subject.query.formula.nodes base 0#usize 0#usize = ok after ∧
      Filled (circuit subject checked claim listed) storage after (base.val + 1)
        (base.val + 1 + dims.implications.val * 2) := by
  let gates := circuit subject checked claim listed
  have blockRoom := block_bound shape world.val record.val worldBound recordBound
  have memberSize : dims.member_slot.val = 2 + dims.implications.val * 2 := by
    rw [shape.memberSlot]
    simp only [BoundaryCircuit.memberSlotSize]
    omega
  have count : ordinalAt subject subject.query.formula.nodes.val.length = dims.implications.val := by
    simp only [ordinalAt, List.take_length]
    rw [shape.implications]
    exact (Intuit.Dense.formula_count subject.query.formula.nodes
      (Intuit.Frontier.Check.subject subject checked).nodes).symm
  let inv := fun state : Slice formula.Node × Std.Usize × Std.Usize =>
    state.2.2.val ≤ dims.nodes.val ∧ state.2.1.val = ordinalAt subject state.2.2.val ∧
      Filled gates storage state.1 (base.val + 1) (base.val + 1 + state.2.1.val * 2)
  unfold dense.boundary.write_member_block_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => dims.nodes.val - state.2.2.val)
  · rintro ⟨current, ordinal, node⟩ ⟨nodeBound, ordinalValue, filled⟩
    dsimp at nodeBound ordinalValue filled ⊢
    rw [dense.boundary.write_member_block_loop.body]
    by_cases more : node.val < dims.nodes.val
    · have rawMore : node < dims.nodes := more
      have nodeInside : node.val < subject.query.formula.nodes.val.length := by rw [←shape.nodes]; exact more
      simp only [rawMore, ite_true, Intuit.slice_index subject.query.formula.nodes node .Bottom nodeInside, bind_tc_ok]
      have step := ordinal_step subject node.val nodeInside
      have wholeCount : ordinal.val ≤ dims.implications.val := by
        rw [ordinalValue, ←count]
        exact (List.take_sublist_take_left (l := subject.query.formula.nodes.val)
          (by omega : node.val ≤ subject.query.formula.nodes.val.length)).countP_le
      let w : Fin subject.observation.reachability.frame.worlds.val := ⟨world.val, by rw [←shape.worlds]; exact worldBound⟩
      let r : Fin listed.length := ⟨record.val, by rw [←shape.records]; exact recordBound⟩
      let position : Fin subject.query.formula.nodes.val.length := ⟨node.val, nodeInside⟩
      obtain ⟨nextNode, nextRun, nextValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := node) (y := 1#usize) (by have := dims.nodes.hBounds; scalar_tac))
      have nextPosition : nextNode.val = node.val + 1 := by simpa using nextValue
      cases entry : subject.query.formula.nodes.val.getD node.val .Bottom with
      | Imp left right =>
        obtain ⟨reason, _, _, _, reasonOrdinal⟩ := raw_implication checked position left right entry
        have ordinalInside : ordinal.val < dims.implications.val := by
          rw [shape.implications, ordinalValue]
          change ordinalAt subject position.val < (Code subject checked).impCount
          rw [ordinalAt, ←reasonOrdinal]
          exact ((Code subject checked).impEquiv reason).isLt
        obtain ⟨seed, seedRun, seedValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := base) (y := 1#usize) (by omega))
        obtain ⟨offset, offsetRun, offsetValue⟩ := spec_imp_exists
          (Std.Usize.mul_spec (x := ordinal) (y := 2#usize) (by scalar_tac))
        obtain ⟨literal, literalRun, literalValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := seed) (y := offset) (by scalar_tac))
        obtain ⟨value, valueRun, valueValue⟩ := value_position dims shape.chain
          (by rw [←shape.nonlocal]; exact shape.reconstruction_le) bounded node world more worldBound
        have coordinateWidth : dims.atoms.val + ordinal.val < Usize.numBits := by
          have total := Intuit.Dense.signature_width subject checked
          change subject.observation.atoms.val + (Code subject checked).impCount =
            Intuit.Dense.signatureBits subject at total
          have vocabulary : dims.atoms.val = subject.observation.atoms.val := by
            rw [shape.atoms, (Intuit.Frontier.Check.subject subject checked).vocabulary]
          rw [shape.implications] at ordinalInside
          rw [vocabulary]
          omega
        obtain ⟨coordinate, coordinateRun, coordinateValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := dims.atoms) (y := ordinal)
            (Intuit.Dense.Access.coordinate_fits coordinateWidth))
        obtain ⟨literalNode, gateRun, gateValue⟩ := literal_gate word coordinate value
          (by rw [coordinateValue]; exact coordinateWidth)
        have literalPosition : literal.val = base.val + 1 + ordinal.val * 2 := by scalar_tac
        have literalCell := literal_cell checked claim listed dims shape w r word selected position left right entry
        have literalCorrect : decode literalNode = gates.getD (base.val + 1 + ordinal.val * 2) .bot := by
          rw [gateValue, coordinateValue, valueValue]
          simpa only [gates, w, r, position, baseValue, ordinalValue, valueAt] using literalCell.symm
        obtain ⟨written, writeRun, writtenFilled⟩ := filled.update (by omega) literal literalPosition
          (by rw [filled.length]; omega) literalNode literalCorrect
        obtain ⟨previous, previousRun, previousValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := base) (y := offset) (by scalar_tac))
        obtain ⟨chain, chainRun, chainValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := literal) (y := 1#usize) (by scalar_tac))
        have chainPosition : chain.val = base.val + 1 + ordinal.val * 2 + 1 := by scalar_tac
        have chainCell := chain_cell checked claim listed dims shape w r
          ⟨ordinal.val, by rw [←shape.implications]; exact ordinalInside⟩
        have chainCorrect : decode (.And previous literal) =
            gates.getD (base.val + 1 + ordinal.val * 2 + 1) .bot := by
          rw [decode, previousValue, offsetValue, literalPosition]
          simpa only [gates, w, r, baseValue, show (2#usize).val = 2 from by scalar_tac,
            show baseAt dims world.val record.val + 2 + ordinal.val * 2 =
              baseAt dims world.val record.val + 1 + ordinal.val * 2 + 1 from by omega] using chainCell.symm
        obtain ⟨after, chainWriteRun, afterFilled⟩ := writtenFilled.update (by omega) chain chainPosition
          (by rw [writtenFilled.length]; omega) (.And previous literal) chainCorrect
        obtain ⟨nextOrdinal, ordinalRun, nextOrdinalValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := ordinal) (y := 1#usize) (by have := dims.implications.hBounds; scalar_tac))
        have ordinalPosition : nextOrdinal.val = ordinal.val + 1 := by simpa using nextOrdinalValue
        simp only [seedRun, offsetRun, literalRun, valueRun, coordinateRun, bind_tc_ok]
        simp only [←bind_assoc_eq]
        have groupedGate := gateRun
        simp only [←bind_assoc_eq] at groupedGate
        rw [groupedGate]
        simp only [bind_tc_ok, writeRun, previousRun, chainRun, chainWriteRun, ordinalRun]
        change (do
          let next ← node + 1#usize
          ok (cont (after, nextOrdinal, next))) ⦃ _ ⦄
        simp only [nextRun, bind_tc_ok, spec_ok]
        change (nextNode.val ≤ dims.nodes.val ∧ nextOrdinal.val = ordinalAt subject nextNode.val ∧
          Filled gates storage after (base.val + 1) (base.val + 1 + nextOrdinal.val * 2)) ∧
            dims.nodes.val - nextNode.val < dims.nodes.val - node.val
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [nextPosition, ordinalPosition, ordinalValue]
          simpa only [entry, Intuit.Dense.isImplication, ite_true] using step.symm
        · convert afterFilled using 1
          omega
      | Atom atom | Bottom | Top | And left right | Or left right =>
        all_goals
          dsimp (config := { zeta := true }) only []
          simp only [nextRun, bind_tc_ok]
          change (nextNode.val ≤ dims.nodes.val ∧ ordinal.val = ordinalAt subject nextNode.val ∧
            Filled gates storage current (base.val + 1) (base.val + 1 + ordinal.val * 2)) ∧
              dims.nodes.val - nextNode.val < dims.nodes.val - node.val
          refine ⟨⟨by omega, ?_, filled⟩, by omega⟩
          rw [nextPosition, ordinalValue]
          simpa only [entry, Intuit.Dense.isImplication, Bool.false_eq_true, ite_false, Nat.add_zero] using step.symm
    · have rawMore : ¬node < dims.nodes := more
      have last : node.val = subject.query.formula.nodes.val.length := by rw [←shape.nodes]; omega
      simp only [rawMore, ite_false, spec_ok]
      have finished : ordinal.val = dims.implications.val := by rw [ordinalValue, last, count]
      simpa only [finished] using filled
  · refine ⟨by simp, ?_, Filled.empty ..⟩
    simp [ordinalAt]

private theorem previous (block base slot twice : Std.Usize)
    (lower : block.val ≠ 0 → slot.val ≤ base.val)
    (bounded : base.val + twice.val + 1 ≤ Usize.max) :
    ∃ result,
      (if block = 0#usize then ok 0#usize else do
        let prior ← base - slot
        let last ← prior + twice
        last + 1#usize) = ok result ∧
      result.val = if block.val = 0 then 0 else base.val - slot.val + twice.val + 1 := by
  by_cases zero : block.val = 0
  · have rawZero : block = 0#usize := by scalar_tac
    exact ⟨0#usize, by simp only [rawZero, ite_true], by simp [zero]⟩
  · have rawZero : block ≠ 0#usize := by scalar_tac
    obtain ⟨prior, priorRun, priorValue⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := base) (y := slot) (lower zero))
    obtain ⟨last, lastRun, lastValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := prior) (y := twice) (by scalar_tac))
    obtain ⟨result, resultRun, resultValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := last) (y := 1#usize) (by scalar_tac))
    exact ⟨result, by simp only [rawZero, ite_false, priorRun, lastRun, resultRun, bind_tc_ok],
      by simp only [zero, ite_false]; scalar_tac⟩

theorem block {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile subject checked))
    (dims : dense.boundary.Dims) (shape : Shape subject checked listed dims)
    (world record word observed : Std.Usize) (storage : Slice formula.Node)
    (worldBound : world.val < dims.worlds.val) (recordBound : record.val < dims.records.val)
    (selected : word.val = (StorageNumbering.signatureIndex (Code subject checked)
      (listed.get ⟨record.val, by rw [←shape.records]; exact recordBound⟩)).val)
    (observedBound : observed.val < 2 ^ dims.atoms.val)
    (observedBits : ∀ atom, atom < dims.atoms.val →
      observed.val.testBit atom = Intuit.Model.value subject.query.model world.val atom)
    (width : Intuit.Dense.signatureBits subject < Usize.numBits)
    (room : dims.final_base.val + 8 ≤ storage.val.length)
    (bounded : dims.final_base.val + 8 ≤ Usize.max) :
    ∃ after, dense.boundary.write_member_block subject world record word observed storage dims = ok after ∧
      Filled (circuit subject checked claim listed) storage after (baseAt dims world.val record.val)
        (baseAt dims world.val record.val + dims.member_slot.val) := by
  let gates := circuit subject checked claim listed
  have blockRoom := block_bound shape world.val record.val worldBound recordBound
  have memberSize : dims.member_slot.val = 2 + dims.implications.val * 2 := by
    rw [shape.memberSlot]
    simp only [BoundaryCircuit.memberSlotSize]
    omega
  have positive : 0 < dims.member_slot.val := by omega
  have indexRoom : world.val * dims.records.val + record.val ≤ dims.final_base.val := by
    have scaled := Nat.le_mul_of_pos_right (world.val * dims.records.val + record.val) positive
    unfold baseAt at blockRoom
    omega
  obtain ⟨product, productRun, productValue⟩ := spec_imp_exists
    (Std.Usize.mul_spec (x := world) (y := dims.records) (by omega))
  obtain ⟨blockIndex, blockRun, blockValue⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := product) (y := record) (by omega))
  obtain ⟨offset, offsetRun, offsetValue⟩ := spec_imp_exists
    (Std.Usize.mul_spec (x := blockIndex) (y := dims.member_slot) (by
      rw [blockValue, productValue]
      unfold baseAt at blockRoom
      omega))
  obtain ⟨base, baseRun, baseValue⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := dims.member_base) (y := offset) (by
      rw [offsetValue, blockValue, productValue]
      unfold baseAt at blockRoom
      omega))
  have basePosition : base.val = baseAt dims world.val record.val := by
    rw [baseValue, offsetValue, blockValue, productValue]
    rfl
  have atomWidth : dims.atoms.val < Usize.numBits := by
    have total := Intuit.Dense.signature_width subject checked
    have atoms : dims.atoms.val = subject.observation.atoms.val := by
      rw [shape.atoms, (Intuit.Frontier.Check.subject subject checked).vocabulary]
    rw [atoms]
    omega
  obtain ⟨maskWord, maskRun, maskValue⟩ := mask dims.atoms atomWidth
  simp only [lift, bind_tc_ok] at maskRun
  have lowValue : (word &&& maskWord).val = word.val % 2 ^ dims.atoms.val := by
    rw [UScalar.val_and, maskValue, Nat.and_two_pow_sub_one_eq_mod]
  let seedNode : formula.Node := if word &&& maskWord = observed then .Top else .Bottom
  let w : Fin subject.observation.reachability.frame.worlds.val := ⟨world.val, by rw [←shape.worlds]; exact worldBound⟩
  let r : Fin listed.length := ⟨record.val, by rw [←shape.records]; exact recordBound⟩
  have seedCell := seed_cell checked claim listed dims shape w r word observed selected observedBound observedBits
  have seedCorrect : decode seedNode = gates.getD base.val .bot := by
    rw [basePosition]
    dsimp only [gates]
    rw [seedCell]
    have equal : (word &&& maskWord = observed) ↔ word.val % 2 ^ dims.atoms.val = observed.val := by
      rw [←lowValue]
      scalar_tac
    dsimp only [seedNode]
    split
    · rename_i matching
      simp only [equal.mp matching, ite_true, decode]
    · rename_i differs
      simp only [show ¬word.val % 2 ^ dims.atoms.val = observed.val from fun h => differs (equal.mpr h),
        ite_false, decode]
  obtain ⟨seeded, seedRun, seededFilled⟩ := (Filled.empty gates storage base.val).update
    (by omega) base rfl (by rw [basePosition]; omega) seedNode seedCorrect
  obtain ⟨body, bodyRun, bodyFilled⟩ := literals checked claim listed dims shape world record word base seeded
    worldBound recordBound basePosition selected width (by rw [seededFilled.length]; exact room) bounded
  have accumulated := seededFilled.trans bodyFilled (by omega) (by omega)
  obtain ⟨twice, twiceRun, twiceValue⟩ := spec_imp_exists
    (Std.Usize.mul_spec (x := dims.implications) (y := 2#usize) (by scalar_tac))
  obtain ⟨last, lastRun, lastValue⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := base) (y := twice) (by scalar_tac))
  obtain ⟨prior, priorRun, priorValue⟩ := previous blockIndex base dims.member_slot twice
    (by
      intro nonzero
      have atLeast : 1 ≤ blockIndex.val := by omega
      have scaled := Nat.le_mul_of_pos_left dims.member_slot.val atLeast
      rw [baseValue, offsetValue]
      omega)
    (by scalar_tac)
  obtain ⟨final, finalRun, finalValue⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := last) (y := 1#usize) (by scalar_tac))
  have finalPosition : final.val = base.val + 1 + dims.implications.val * 2 := by scalar_tac
  have finalCell := final_cell checked claim listed dims shape w r
  have finalCorrect : decode (.Or prior last) = gates.getD (base.val + 1 + dims.implications.val * 2) .bot := by
    rw [decode, priorValue, lastValue, twiceValue, blockValue, productValue]
    simpa only [gates, w, r, basePosition, show (2#usize).val = 2 from by scalar_tac,
      show baseAt dims world.val record.val + dims.implications.val * 2 + 1 =
        baseAt dims world.val record.val + 1 + dims.implications.val * 2 from by omega] using finalCell.symm
  obtain ⟨after, writeRun, written⟩ := accumulated.update (by omega) final finalPosition
    (by rw [accumulated.length, basePosition]; omega) (.Or prior last) finalCorrect
  refine ⟨after, ?_, ?_⟩
  · have seedChoice : (if word &&& maskWord = observed then ok formula.Node.Top else ok formula.Node.Bottom) =
        ok seedNode := by dsimp only [seedNode]; split <;> simp_all
    simp only [dense.boundary.write_member_block, frontier.FrontierQuery.impl.query,
      query.Query.impl.formula, formula.Formula.impl.nodes, productRun, blockRun, offsetRun, baseRun,
      lift, bind_tc_ok, maskRun, seedChoice, seedRun, bodyRun, twiceRun, lastRun, priorRun, finalRun, writeRun]
  · convert written using 1
    · exact basePosition.symm
    · rw [basePosition, memberSize]
      omega

private def recordAt (table : Slice (Option dense.certificate.DenseExclusion)) (slot : Nat) : Nat :=
  (table.val.take slot).countP Option.isSome

private theorem record_prefix (table : Slice (Option dense.certificate.DenseExclusion))
    (slot : Nat) (inside : slot ≤ table.val.length) :
    ((List.range slot).filter fun i => (table.val.getD i none).isSome).length = recordAt table slot := by
  have mapped : (List.range slot).map (fun i => table.val.getD i none) = table.val.take slot := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_take, Nat.min_eq_left inside]
    · intro i leftBound rightBound
      simp only [List.length_map, List.length_range] at leftBound
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem (hn := by omega), List.getElem_take]
  have count := congrArg (List.countP Option.isSome) mapped
  rw [List.countP_map] at count
  simpa only [Function.comp_def, List.countP_eq_length_filter, recordAt] using count

theorem selected_slot {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (listed : List (Profile subject checked)) (table : Slice (Option dense.certificate.DenseExclusion))
    (source : profileIndices checked listed = presentIndices (some table))
    (slot : Nat) (inside : slot < table.val.length) (present : (table.val.getD slot none).isSome = true) :
    ∃ record : Fin listed.length, record.val = recordAt table slot ∧
      slot = (StorageNumbering.signatureIndex (Code subject checked) (listed.get record)).val := by
  let selected := fun i => (table.val.getD i none).isSome
  let before := (List.range slot).filter selected
  let later := (List.range (table.val.length - (slot + 1))).map fun i => slot + 1 + i
  have splitRange : List.range table.val.length = List.range slot ++ slot :: later := by
    have length : table.val.length = (slot + 1) + (table.val.length - (slot + 1)) := by omega
    rw [length, List.range_add, List.range_succ]
    simp only [List.append_assoc, List.singleton_append]
    rfl
  have splitPresent : presentIndices (some table) = before ++ slot :: later.filter selected := by
    simp only [presentIndices, recordValues]
    rw [splitRange, List.filter_append, List.filter_cons, present]
    rfl
  have rank := record_prefix table slot (by omega)
  change before.length = recordAt table slot at rank
  have sourceLength := congrArg List.length source
  simp only [profileIndices, List.length_map] at sourceLength
  have recordBound : recordAt table slot < listed.length := by
    rw [sourceLength, splitPresent, List.length_append, List.length_cons, ←rank]
    omega
  let record : Fin listed.length := ⟨recordAt table slot, recordBound⟩
  refine ⟨record, rfl, ?_⟩
  have actual : (presentIndices (some table)).getD record.val 0 = slot := by
    change (presentIndices (some table)).getD (recordAt table slot) 0 = slot
    rw [splitPresent, ←rank]
    simp only [List.getD, List.getElem?_append, Nat.lt_irrefl, ite_false, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  have encoded := congrArg (fun values : List Nat => values.getD record.val 0) source
  rw [actual] at encoded
  simp only [profileIndices] at encoded
  rw [List.getD_eq_getElem (hn := by simpa only [List.length_map] using record.isLt), List.getElem_map] at encoded
  simpa only [List.get_eq_getElem] using encoded.symm

private theorem record_step (table : Slice (Option dense.certificate.DenseExclusion))
    (slot : Nat) (inside : slot < table.val.length) :
    recordAt table (slot + 1) = recordAt table slot +
      if (table.val.getD slot none).isSome then 1 else 0 := by
  unfold recordAt
  rw [List.take_succ_eq_append_getElem inside, List.countP_append, List.countP_singleton,
    List.getD_eq_getElem (hn := inside)]

theorem row {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile subject checked))
    (table : Slice (Option dense.certificate.DenseExclusion)) (storage : Slice formula.Node)
    (dims : dense.boundary.Dims) (shape : Shape subject checked listed dims)
    (slots : dims.slots.val = table.val.length)
    (source : profileIndices checked listed = presentIndices (some table))
    (world : Std.Usize) (worldBound : world.val < dims.worlds.val)
    (width : Intuit.Dense.signatureBits subject < Usize.numBits)
    (room : dims.final_base.val + 8 ≤ storage.val.length)
    (bounded : dims.final_base.val + 8 ≤ Usize.max) :
    ∃ after, dense.boundary.write_member_row subject table world storage dims = ok after ∧
      Filled (circuit subject checked claim listed) storage after (baseAt dims world.val 0)
        (baseAt dims (world.val + 1) 0) := by
  have recordsCount : table.val.countP Option.isSome = dims.records.val := by
    have number := congrArg List.length source
    simp only [profileIndices, List.length_map] at number
    rw [Counts.present_count] at number
    change listed.length = table.val.countP Option.isSome at number
    rw [shape.records]
    exact number.symm
  have vocabulary : dims.atoms = subject.query.model.atoms :=
    shape.atoms.trans checked.query.subject.vocabulary
  have modelStorage : subject.query.model.values.val.length =
      subject.query.model.frame.worlds.val * subject.query.model.atoms.val := by
    rw [checked.model]
    exact checked.observation.model.2.1
  have modelWorld : world.val < subject.query.model.frame.worlds.val := by
    rw [checked.model]
    rw [shape.worlds] at worldBound
    exact worldBound
  have atomWidth : dims.atoms.val < Usize.numBits := by
    have total := Intuit.Dense.signature_width subject checked
    have atoms : dims.atoms.val = subject.observation.atoms.val := by
      rw [shape.atoms, (Intuit.Frontier.Check.subject subject checked).vocabulary]
    rw [atoms]
    omega
  obtain ⟨observed, observedRun, observedBound, observedBits⟩ :=
    observed_atoms subject world dims.atoms vocabulary modelStorage modelWorld atomWidth
  rw [dense.boundary.write_member_row, observedRun]
  simp only [bind_tc_ok, dense.boundary.write_member_row_loop]
  let gates := circuit subject checked claim listed
  let inv := fun state : Slice formula.Node × Std.Usize × Std.Usize =>
    state.2.2.val ≤ dims.slots.val ∧ state.2.1.val = recordAt table state.2.2.val ∧
      Filled gates storage state.1 (baseAt dims world.val 0) (baseAt dims world.val state.2.1.val)
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => dims.slots.val - state.2.2.val)
  · rintro ⟨current, record, slot⟩ ⟨slotBound, recordValue, filled⟩
    dsimp at slotBound recordValue filled ⊢
    rw [dense.boundary.write_member_row_loop.body]
    by_cases more : slot.val < dims.slots.val
    · have rawMore : slot < dims.slots := more
      have slotInside : slot.val < table.val.length := by rw [←slots]; exact more
      simp only [rawMore, ite_true, Intuit.slice_index table slot none slotInside, bind_tc_ok]
      have step := record_step table slot.val slotInside
      obtain ⟨nextSlot, nextRun, nextValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := slot) (y := 1#usize) (by have := dims.slots.hBounds; scalar_tac))
      have nextPosition : nextSlot.val = slot.val + 1 := by simpa using nextValue
      have currentCount : record.val ≤ dims.records.val := by
        rw [recordValue, ←recordsCount]
        exact (List.take_sublist slot.val table.val).countP_le
      by_cases present : (table.val.getD slot.val none).isSome = true
      · have rawPresent : core.option.Option.is_some (table.val.getD slot.val none) = true := by
          cases value : table.val.getD slot.val none <;> simp_all [core.option.Option.is_some]
        simp only [rawPresent, ite_true]
        obtain ⟨selectedRecord, selectedOrdinal, selectedWord⟩ := selected_slot checked listed table source slot.val slotInside present
        have recordInside : record.val < dims.records.val := by
          rw [shape.records, recordValue, ←selectedOrdinal]
          exact selectedRecord.isLt
        have selected : slot.val = (StorageNumbering.signatureIndex (Code subject checked)
            (listed.get ⟨record.val, by rw [←shape.records]; exact recordInside⟩)).val := by
          have same : (⟨record.val, by rw [←shape.records]; exact recordInside⟩ : Fin listed.length) =
              selectedRecord := by
            apply Fin.ext
            exact recordValue.trans selectedOrdinal.symm
          rw [same]
          exact selectedWord
        obtain ⟨after, blockRun, blockFilled⟩ := block checked claim listed dims shape world record slot observed current
          worldBound recordInside selected observedBound observedBits width
          (by rw [filled.length]; exact room) bounded
        obtain ⟨nextRecord, recordRun, nextRecordValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := record) (y := 1#usize) (by have := dims.records.hBounds; scalar_tac))
        have recordPosition : nextRecord.val = record.val + 1 := by simpa using nextRecordValue
        simp only [blockRun, bind_tc_ok, recordRun]
        change (do
          let next ← slot + 1#usize
          ok (cont (after, nextRecord, next))) ⦃ _ ⦄
        simp only [nextRun, bind_tc_ok, spec_ok]
        change (nextSlot.val ≤ dims.slots.val ∧ nextRecord.val = recordAt table nextSlot.val ∧
          Filled gates storage after (baseAt dims world.val 0) (baseAt dims world.val nextRecord.val)) ∧
            dims.slots.val - nextSlot.val < dims.slots.val - slot.val
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [nextPosition, recordPosition, recordValue]
          simpa only [present, ite_true] using step.symm
        · have ordered : baseAt dims world.val 0 ≤ baseAt dims world.val record.val := by
            have mul := Nat.mul_le_mul_right dims.member_slot.val (by omega : world.val * dims.records.val ≤
              world.val * dims.records.val + record.val)
            simp only [baseAt, Nat.add_zero]
            exact Nat.add_le_add_left mul _
          have combined := filled.trans blockFilled ordered (by omega)
          convert combined using 1
          rw [recordPosition]
          unfold baseAt
          ring
      · have rawPresent : ¬core.option.Option.is_some (table.val.getD slot.val none) = true := by
          cases value : table.val.getD slot.val none <;> simp_all [core.option.Option.is_some]
        simp only [rawPresent, Bool.false_eq_true, ite_false, bind_tc_ok]
        change (do
          let next ← slot + 1#usize
          ok (cont (current, record, next))) ⦃ _ ⦄
        simp only [nextRun, bind_tc_ok, spec_ok]
        change (nextSlot.val ≤ dims.slots.val ∧ record.val = recordAt table nextSlot.val ∧
          Filled gates storage current (baseAt dims world.val 0) (baseAt dims world.val record.val)) ∧
            dims.slots.val - nextSlot.val < dims.slots.val - slot.val
        refine ⟨⟨by omega, ?_, filled⟩, by omega⟩
        rw [nextPosition, recordValue]
        simpa only [present, Bool.false_eq_true, ite_false, Nat.add_zero] using step.symm
    · have rawMore : ¬slot < dims.slots := more
      have last : slot.val = table.val.length := by omega
      have count : record.val = dims.records.val := by
        rw [recordValue, last, recordAt, List.take_length, recordsCount]
      simp only [rawMore, ite_false, spec_ok]
      convert filled using 1
      rw [count]
      unfold baseAt
      ring
  · refine ⟨by simp, ?_, Filled.empty ..⟩
    simp [recordAt]

theorem write_members {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile subject checked))
    (table : Slice (Option dense.certificate.DenseExclusion)) (storage : Slice formula.Node)
    (dims : dense.boundary.Dims) (shape : Shape subject checked listed dims)
    (slots : dims.slots.val = table.val.length)
    (source : profileIndices checked listed = presentIndices (some table))
    (width : Intuit.Dense.signatureBits subject < Usize.numBits)
    (room : dims.final_base.val + 8 ≤ storage.val.length)
    (bounded : dims.final_base.val + 8 ≤ Usize.max) :
    ∃ after, dense.boundary.write_members subject table storage dims = ok after ∧
      Filled (circuit subject checked claim listed) storage after dims.member_base.val dims.final_base.val := by
  let gates := circuit subject checked claim listed
  let inv := fun state : Slice formula.Node × Std.Usize =>
    state.2.val ≤ dims.worlds.val ∧
      Filled gates storage state.1 dims.member_base.val (baseAt dims state.2.val 0)
  unfold dense.boundary.write_members dense.boundary.write_members_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => dims.worlds.val - state.2.val)
  · rintro ⟨current, world⟩ ⟨worldBound, filled⟩
    dsimp at worldBound filled ⊢
    rw [dense.boundary.write_members_loop.body]
    by_cases more : world.val < dims.worlds.val
    · have rawMore : world < dims.worlds := more
      simp only [rawMore, ite_true]
      obtain ⟨after, rowRun, rowFilled⟩ := row checked claim listed table current dims shape slots source
        world more width (by rw [filled.length]; exact room) bounded
      obtain ⟨nextWorld, nextRun, nextValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := world) (y := 1#usize) (by have := dims.worlds.hBounds; scalar_tac))
      have nextPosition : nextWorld.val = world.val + 1 := by simpa using nextValue
      simp only [rowRun, bind_tc_ok, nextRun, spec_ok]
      change (nextWorld.val ≤ dims.worlds.val ∧
        Filled gates storage after dims.member_base.val (baseAt dims nextWorld.val 0)) ∧
          dims.worlds.val - nextWorld.val < dims.worlds.val - world.val
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      have combined := filled.trans rowFilled (by unfold baseAt; omega) (by
        simp only [baseAt, Nat.add_zero]
        have mul := Nat.mul_le_mul_right dims.member_slot.val
          (Nat.mul_le_mul_right dims.records.val (by omega : world.val ≤ world.val + 1))
        exact Nat.add_le_add_left mul _)
      simpa only [nextPosition] using combined
    · have rawMore : ¬world < dims.worlds := more
      have last : world.val = dims.worlds.val := by omega
      simp only [rawMore, ite_false, spec_ok]
      have endPosition : baseAt dims world.val 0 = dims.final_base.val := by
        rw [last]
        simpa only [baseAt, Nat.add_zero] using member_region shape
      simpa only [endPosition] using filled
  · refine ⟨by simp, ?_⟩
    simpa only [baseAt, show (0#usize).val = 0 from by scalar_tac,
      Nat.zero_mul, Nat.zero_add, Nat.add_zero] using Filled.empty gates storage dims.member_base.val

end Minerva.Verification.Intuit.BoundaryFormula.Members

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Members.observed_atoms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Members.observed_atoms

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Members.seed_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Members.seed_cell

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Members.literal_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Members.literal_cell

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Members.chain_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Members.chain_cell

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Members.final_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Members.final_cell

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Members.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Members.block

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Members.selected_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Members.selected_slot

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Members.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Members.row

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.Members.write_members' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Members.write_members
